/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.InnerSize
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact Affine-to-Pure-XOR Equivalence and Transposition Duality over `𝔽₂`

Exact structural theory for unrestricted-depth fan-in-2 affine circuits over `ZMod 2`:
1. **Affine-to-pure-XOR equivalence** (`XorChain`, `xorChainComplexity`,
   `xorChainComplexity_le_multiarySize`, `xorChainComplexity_add_zeroRowPenalty_le_size`,
   `exists_affineCircuit_eq_xorChainComplexity`): `min multiarySize = xorChainComplexity M` and
   `min size = xorChainComplexity M + zeroRowPenalty M`.
2. **Exact transposition duality** (`xorChainComplexity_add_nonzeroRowCount_eq_transpose`):
   `xorChainComplexity M + nonzeroRowCount M = xorChainComplexity Mᵀ + nonzeroColCount M`.
3. **Composition, reindexing, and coordinate projection** (`xorChainComplexity_mul_le`,
   `xorChainComplexity_reindex`, `XorChain.exists_project_coord`).

## References
* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*][BurgisserClausenShokrollahi1997], Chapter 13
-/

public section
open Finset Matrix Cslib.Circuits
namespace Cslib.Circuits.Linear

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
private theorem wire_lastCases_last {n g : ℕ} {α : Type*} (a : α) (f : Wire n g → α) :
    Wire.lastCases a f (.gate (Fin.last g)) = a := by simp only [Wire.lastCases, Fin.lastCases_last]
private theorem wire_lastCases_castSucc {n g : ℕ} {α : Type*} (a : α) (f : Wire n g → α)
    (w : Wire n g) : Wire.lastCases a f w.castSucc = f w := by
  cases w with
  | input _ => rfl | gate _ => simp only [Wire.castSucc, Wire.lastCases, Fin.lastCases_castSucc]
private theorem sum_toList_map {α : Type} (S : Finset α) (f : α → ZMod 2) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private theorem card_multiaryGates_gate_of_lt {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (line : Line σ n g) (h : ¬ 2 ≤ σ.Arity line.op) :
    (p.gate line).multiaryGates.card = p.multiaryGates.card := by
  have heq : (p.gate line).multiaryGates = p.multiaryGates.map Fin.castSuccEmb := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Program.mem_multiaryGates, Program.lines_gate_last, Line.mapWires_op,
        Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false, exists_false,
        iff_false]
      exact h
    · simp only [Program.mem_multiaryGates, Program.lines_gate_castSucc, Line.mapWires_op,
        Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
  rw [heq, Finset.card_map]

private theorem card_multiaryGates_gate_of_le {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (line : Line σ n g) (h : 2 ≤ σ.Arity line.op) :
    (p.gate line).multiaryGates.card = p.multiaryGates.card + 1 := by
  have heq : (p.gate line).multiaryGates =
      insert (Fin.last g) (p.multiaryGates.map Fin.castSuccEmb) := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Program.mem_multiaryGates, Program.lines_gate_last, Line.mapWires_op,
        Finset.mem_insert, true_or, iff_true]
      exact h
    · simp only [Program.mem_multiaryGates, Program.lines_gate_castSucc, Line.mapWires_op,
        Finset.mem_insert, Fin.castSucc_ne_last, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, false_or]
  rw [heq, Finset.card_insert_of_notMem (by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false,
      exists_false, not_false_eq_true]), Finset.card_map]

/-- Inner product of a standard basis vector `Pi.single i 1` with `x` over `ZMod 2`. -/
theorem single_dotProduct_eq {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    Pi.single i (1 : ZMod 2) ⬝ᵥ x = x i := by rw [dotProduct_comm, dotProduct_single, mul_one]

/-! ### Section 1: Pure Binary XOR Chains over `ZMod 2` -/

/-- A straight-line sequence of `s` pure 2-input XOR gates on `n` binary inputs. -/
inductive XorChain (n : ℕ) : ℕ → Type
  /-- The empty chain with zero gates. -/
  | empty : XorChain n 0
  /-- Append one binary XOR gate combining earlier wires `lhs` and `rhs`. -/
  | xor {s : ℕ} (prev : XorChain n s) (lhs rhs : Wire n s) : XorChain n (s + 1)

namespace XorChain

/-- Linear coefficient vector in `Fin n → ZMod 2` computed at wire `w` of an `XorChain`. -/
def wireVec : ∀ {n s : ℕ}, XorChain n s → Wire n s → (Fin n → ZMod 2)
  | _, _, .empty, .input i => Pi.single i 1
  | _, _, .empty, .gate k => k.elim0
  | _, _, .xor prev lhs rhs, w =>
      Wire.lastCases (prev.wireVec lhs + prev.wireVec rhs) prev.wireVec w
/-- Evaluating an input wire returns the corresponding standard basis vector. -/
@[simp] theorem wireVec_input {n s : ℕ} (c : XorChain n s) (i : Fin n) :
    c.wireVec (.input i) = Pi.single i 1 := by
  induction c with | empty => rfl | xor _ _ _ ih => exact ih
/-- Evaluating the newly appended gate adds the vectors of its two operand wires. -/
@[simp] theorem wireVec_xor_last {n s : ℕ} (c : XorChain n s) (lhs rhs : Wire n s) :
    (c.xor lhs rhs).wireVec (.gate (Fin.last s)) = c.wireVec lhs + c.wireVec rhs :=
  wire_lastCases_last _ _
/-- Evaluating an earlier wire after appending a gate preserves its linear form. -/
@[simp] theorem wireVec_xor_castSucc {n s : ℕ} (c : XorChain n s) (lhs rhs : Wire n s)
    (w : Wire n s) : (c.xor lhs rhs).wireVec w.castSucc = c.wireVec w :=
  wire_lastCases_castSucc _ _ w
private def gateArg : ∀ {n s : ℕ}, XorChain n s → Bool → Fin s → Wire n s
  | _, _, .empty, _, k => k.elim0
  | _, _, .xor prev lhs rhs, side, k =>
      Fin.lastCases (cond side rhs lhs).castSucc (fun j => (prev.gateArg side j).castSucc) k
private theorem gateArg_lt {n s : ℕ} (c : XorChain n s) (side : Bool) (k j : Fin s)
    (h : c.gateArg side k = .gate j) : j < k := by
  induction c with
  | empty => exact k.elim0
  | @xor s prev lhs rhs ih =>
    refine Fin.lastCases (fun h => ?_) (fun k' h => ?_) k h
    · simp only [gateArg, Fin.lastCases_last] at h; cases harg : cond side rhs lhs with
      | input _ => rw [harg] at h; cases h
      | gate j' =>
        rw [harg] at h; simp only [Wire.castSucc, Wire.gate.injEq] at h
        exact h ▸ Fin.castSucc_lt_last j'
    · simp only [gateArg, Fin.lastCases_castSucc] at h; cases hp : prev.gateArg side k' with
      | input _ => rw [hp] at h; cases h
      | gate j' =>
        rw [hp] at h; simp only [Wire.castSucc, Wire.gate.injEq] at h
        exact h ▸ Fin.castSucc_lt_castSucc_iff.mpr (ih k' j' hp)
private theorem wireVec_gate {n s : ℕ} (c : XorChain n s) (k : Fin s) :
    c.wireVec (.gate k) = c.wireVec (c.gateArg false k) + c.wireVec (c.gateArg true k) := by
  induction c with
  | empty => exact k.elim0
  | @xor s prev lhs rhs ih =>
    refine Fin.lastCases (by simp only [wireVec_xor_last, gateArg, Fin.lastCases_last,
        Bool.cond_false, Bool.cond_true, wireVec_xor_castSucc])
      (fun k' => by
        simp only [gateArg, Fin.lastCases_castSucc]
        rw [show Wire.gate k'.castSucc = (Wire.gate k' : Wire n s).castSucc from rfl,
          wireVec_xor_castSucc, wireVec_xor_castSucc, wireVec_xor_castSucc]; exact ih k') k
/-- An `XorChain` realizes all nonzero rows of a binary matrix `M`. -/
@[expose] def ComputesRows {n m s : ℕ} (c : XorChain n s)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  ∀ i : Fin m, M i ≠ 0 → ∃ w : Wire n s, c.wireVec w = M i
private def toProgram : ∀ {n s : ℕ}, XorChain n s → Program (affineSignature (ZMod 2)) n s
  | _, _, .empty => .empty
  | _, _, .xor prev lhs rhs => prev.toProgram.gate ⟨⟨2, ![1, 1], 0⟩, ![lhs, rhs]⟩
private theorem toProgram_fanInAtMost {n s : ℕ} (c : XorChain n s) : c.toProgram.FanInAtMost 2 := by
  induction c with | empty => trivial | xor _ _ _ ih => exact ⟨ih, le_rfl⟩
private theorem toProgram_multiaryGates_card {n s : ℕ} (c : XorChain n s) :
    c.toProgram.multiaryGates.card = s := by
  induction c with
  | empty => rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; exact fun k => k.elim0
  | xor _ _ _ ih => rw [toProgram, card_multiaryGates_gate_of_le _ _ le_rfl, ih]
private theorem trace_toProgram {n s : ℕ} (c : XorChain n s) (x : Fin n → ZMod 2) (w : Wire n s) :
    c.toProgram.trace (affineInterpretation (ZMod 2)) x w = c.wireVec w ⬝ᵥ x := by
  induction c with
  | empty => cases w with
    | input i => rw [toProgram, Program.trace_input, wireVec, single_dotProduct_eq]
    | gate k => exact k.elim0
  | xor prev lhs rhs ih =>
    refine Wire.lastCases ?_ (fun w' => by
      rw [toProgram, Program.trace_gate_castSucc, wireVec_xor_castSucc]; exact ih w') w
    rw [toProgram, Program.trace_gate_last, wireVec_xor_last]
    simp only [affineInterpretation_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, add_zero, ih, add_dotProduct]
/-- Compose a second `XorChain` after a first one by wiring each input `j` to `feed j`. -/
def append {n k s₁ : ℕ} (c₁ : XorChain n s₁) (feed : Fin k → Wire n s₁) :
    ∀ {s₂ : ℕ}, XorChain k s₂ → XorChain n (s₁ + s₂)
  | _, .empty => c₁
  | _, .xor prev lhs rhs =>
      (c₁.append feed prev).xor (Program.appendedWire feed lhs) (Program.appendedWire feed rhs)
/-- Linear form computed at any appended wire of `c₁.append feed c₂`. -/
theorem wireVec_append {n k s₁ s₂ : ℕ} (c₁ : XorChain n s₁) (feed : Fin k → Wire n s₁)
    (c₂ : XorChain k s₂) (w : Wire k s₂) :
    (c₁.append feed c₂).wireVec (Program.appendedWire feed w) =
      ∑ j : Fin k, c₂.wireVec w j • c₁.wireVec (feed j) := by
  induction c₂ with
  | empty => cases w with
    | input j =>
      simp only [append, Program.appendedWire, show Wire.castAdd 0 (feed j) = feed j by
        cases feed j <;> rfl, wireVec]
      rw [Finset.sum_eq_single j (fun _ _ hb => by simp only [Pi.single_eq_of_ne hb, zero_smul])
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_smul]
    | gate g => exact g.elim0
  | @xor s₂ prev lhs rhs ih =>
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · rw [show Program.appendedWire feed (.gate (Fin.last s₂) : Wire k (s₂ + 1)) =
            .gate (Fin.last (s₁ + s₂)) by
          simp only [Program.appendedWire, Wire.gate.injEq, Fin.ext_iff, Fin.val_natAdd,
            Fin.val_last], append, wireVec_xor_last, ih lhs, ih rhs, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [wireVec_xor_last, Pi.add_apply, add_smul]
    · rw [show Program.appendedWire feed (w'.castSucc : Wire k (s₂ + 1)) =
            (Program.appendedWire feed w').castSucc by
          cases w' with
          | input i => simp only [Wire.castSucc, Program.appendedWire]; cases feed i <;> rfl
          | gate g => simp only [Wire.castSucc, Program.appendedWire, Wire.gate.injEq, Fin.ext_iff,
              Fin.val_castSucc, Fin.val_natAdd],
        append, wireVec_xor_castSucc, wireVec_xor_castSucc]; exact ih w'
/-- Prefix of an `XorChain` retaining only its first `t ≤ s` gates. -/
def take : ∀ {n s : ℕ}, XorChain n s → (t : ℕ) → t ≤ s → XorChain n t
  | _, 0, .empty, t, ht => (Nat.le_zero.mp ht).symm ▸ .empty
  | _, s + 1, .xor prev lhs rhs, t, ht =>
      if hEq : t = s + 1 then hEq ▸ prev.xor lhs rhs else prev.take t (by omega)
/-- Evaluating any gate `k : Fin t` on a prefix `c.take t ht` matches gate `k` in `c`. -/
theorem wireVec_take_gate {n s t : ℕ} (c : XorChain n s) (ht : t ≤ s) (k : Fin t) :
    (c.take t ht).wireVec (.gate k) = c.wireVec (.gate ⟨k.val, lt_of_lt_of_le k.isLt ht⟩) := by
  induction c with
  | empty => have ht0 : t = 0 := Nat.le_zero.mp ht; subst ht0; exact k.elim0
  | @xor s prev lhs rhs ih =>
    by_cases hEq : t = s + 1
    · subst hEq; rw [show (prev.xor lhs rhs).take (s + 1) ht = prev.xor lhs rhs by
        rw [take]; simp only [↓reduceDIte]]
    · have hle : t ≤ s := by omega
      rw [show (prev.xor lhs rhs).take t ht = prev.take t hle by
        rw [take]; simp only [hEq, ↓reduceDIte], ih hle,
        show Wire.gate (⟨k.val, lt_of_lt_of_le k.isLt ht⟩ : Fin (s + 1)) =
          (Wire.gate ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ : Wire n s).castSucc from
            congrArg Wire.gate (Fin.ext rfl), wireVec_xor_castSucc]

private def NovelProj {n s : ℕ} (iStar : Fin (n + 1)) (c : XorChain (n + 1) s) (k : Fin s) : Prop :=
  let π := fun v : Fin (n + 1) → ZMod 2 => fun j : Fin n => v (iStar.succAbove j)
  let vk := π (c.wireVec (.gate k))
  vk ≠ 0 ∧ (∀ j : Fin n, vk ≠ Pi.single j 1) ∧ ∀ k' : Fin s, k' < k → vk ≠ π (c.wireVec (.gate k'))

private theorem exists_project_coord_empty {n : ℕ} (iStar : Fin (n + 1)) :
    let π := fun v : Fin (n + 1) → ZMod 2 => fun j : Fin n => v (iStar.succAbove j)
    ∃ rep : Wire (n + 1) 0 → Option (Wire n 0),
      (∀ w, rep w = none ↔ π ((XorChain.empty : XorChain (n + 1) 0).wireVec w) = 0) ∧
      (∀ w u, rep w = some u → (XorChain.empty : XorChain n 0).wireVec u =
        π ((XorChain.empty : XorChain (n + 1) 0).wireVec w)) := by
  classical
  intro π
  let rep : Wire (n + 1) 0 → Option (Wire n 0)
    | .input i => if h : i = iStar then none else
        some (.input (Classical.choose (Fin.exists_succAbove_eq h)))
    | .gate k => k.elim0
  have hπ_in (i) (h : i ≠ iStar) :
      π (Pi.single i 1) = Pi.single (Classical.choose (Fin.exists_succAbove_eq h)) 1 := by
    funext j
    simp only [π, Pi.single_apply]
    have hj₀ := Classical.choose_spec (Fin.exists_succAbove_eq h)
    simp only [show (iStar.succAbove j = i ↔ j = Classical.choose (Fin.exists_succAbove_eq h))
      from ⟨fun h' => Fin.succAbove_right_inj.mp (h'.trans hj₀.symm), fun h' => h' ▸ hj₀⟩]
  refine ⟨rep, ?_, ?_⟩
  · intro w
    cases w with
    | gate k => exact k.elim0
    | input i =>
      dsimp only [rep]
      rw [wireVec_input]
      by_cases h : i = iStar
      · subst h
        simp only [↓reduceDIte, true_iff]
        exact funext fun j => Pi.single_eq_of_ne (Fin.succAbove_ne i j) 1
      · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, hπ_in i h]
        intro h0
        have h1 := congrFun h0 (Classical.choose (Fin.exists_succAbove_eq h))
        simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h1
  · intro w u hu
    cases w with
    | gate k => exact k.elim0
    | input i =>
      dsimp only [rep] at hu
      by_cases h : i = iStar
      · simp only [h, ↓reduceDIte, reduceCtorEq] at hu
      · simp only [h, ↓reduceDIte, Option.some.injEq] at hu
        subst hu
        rw [wireVec_input, wireVec_input, hπ_in i h]

private theorem novelProj_image_subset_xor {n g : ℕ} (iStar : Fin (n + 1))
    (prev : XorChain (n + 1) g) (lhs rhs : Wire (n + 1) g) :
    letI := Classical.decPred (NovelProj iStar prev)
    letI := Classical.decPred (NovelProj iStar (prev.xor lhs rhs))
    (Finset.univ.filter (NovelProj iStar prev)).image Fin.castSucc ⊆
      Finset.univ.filter (NovelProj iStar (prev.xor lhs rhs)) := by
  classical
  intro k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  have ht := (Finset.mem_filter.mp hj).2
  have hgate : (prev.xor lhs rhs).wireVec (.gate j.castSucc) = prev.wireVec (.gate j) :=
    wireVec_xor_castSucc prev lhs rhs (.gate j)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgate ▸ ht.1, hgate ▸ ht.2.1, fun k' hk' => ?_⟩
  refine Fin.lastCases (fun h => absurd h (not_lt_of_ge (Fin.le_last _))) (fun j' h => ?_) k' hk'
  rw [hgate, show Wire.gate j'.castSucc = (Wire.gate j' : Wire (n + 1) g).castSucc from rfl,
    wireVec_xor_castSucc]
  exact ht.2.2 j' (Fin.castSucc_lt_castSucc_iff.mp h)

/-- **Coordinate projection with deduplication:** dropping coordinate `iStar` from an
`XorChain (n + 1) s` yields an `XorChain n s'` computing every nonzero projected wire vector,
with `s'` bounded by the count of gates producing a genuinely new nonzero non-unit projection. -/
theorem exists_project_coord {n s : ℕ} (c : XorChain (n + 1) s) (iStar : Fin (n + 1)) :
    ∃ (s' : ℕ) (c' : XorChain n s'),
      s' ≤ (Finset.univ.filter fun k : Fin s =>
        let π := fun v : Fin (n + 1) → ZMod 2 => fun j : Fin n => v (iStar.succAbove j)
        let vk := π (c.wireVec (.gate k))
        vk ≠ 0 ∧ (∀ j : Fin n, vk ≠ Pi.single j 1) ∧
          ∀ k' : Fin s, k' < k → vk ≠ π (c.wireVec (.gate k'))).card ∧
      ∀ w : Wire (n + 1) s,
        let π := fun v : Fin (n + 1) → ZMod 2 => fun j : Fin n => v (iStar.succAbove j)
        π (c.wireVec w) ≠ 0 → ∃ u : Wire n s', c'.wireVec u = π (c.wireVec w) := by
  classical
  let π (v : Fin (n + 1) → ZMod 2) : Fin n → ZMod 2 := fun j => v (iStar.succAbove j)
  suffices h : ∃ (s' : ℕ) (c' : XorChain n s') (rep : Wire (n + 1) s → Option (Wire n s')),
      s' ≤ (Finset.univ.filter (NovelProj iStar c)).card ∧
      (∀ w, rep w = none ↔ π (c.wireVec w) = 0) ∧
      (∀ w u, rep w = some u → c'.wireVec u = π (c.wireVec w)) by
    obtain ⟨s', c', rep, hs', hnone, hsome⟩ := h
    refine ⟨s', c', hs'.trans_eq (congrArg Finset.card (by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, NovelProj])), fun w hw => ?_⟩
    cases hr : rep w with
    | none => exact absurd ((hnone w).mp hr) hw
    | some u => exact ⟨u, hsome w u hr⟩
  induction c with
  | empty =>
    obtain ⟨rep, hnone, hsome⟩ := exists_project_coord_empty iStar
    exact ⟨0, .empty, rep, Nat.zero_le _, hnone, hsome⟩
  | @xor g prev lhs rhs ih =>
    obtain ⟨s', c', rep, hs', hnone, hsome⟩ := ih
    let v := π ((prev.xor lhs rhs).wireVec (.gate (Fin.last g)))
    have hv_sum : v = π (prev.wireVec lhs) + π (prev.wireVec rhs) :=
      funext fun _ => by simp only [v, π, wireVec_xor_last, Pi.add_apply]
    let prevSet := Finset.univ.filter (NovelProj iStar prev)
    let curSet := Finset.univ.filter (NovelProj iStar (prev.xor lhs rhs))
    have hsub : prevSet.image Fin.castSucc ⊆ curSet :=
      novelProj_image_subset_xor iStar prev lhs rhs
    by_cases hreuse : ∃ opt : Option (Wire n s'),
        (opt = none ↔ v = 0) ∧ ∀ u, opt = some u → c'.wireVec u = v
    · obtain ⟨opt, ho1, ho2⟩ := hreuse
      exact ⟨s', c', Wire.lastCases opt rep,
        hs'.trans ((Finset.card_image_of_injective _ (Fin.castSucc_injective g)).symm.trans_le
          (Finset.card_le_card hsub)),
        fun w => Wire.lastCases (by simp only [wire_lastCases_last]; exact ho1) (fun w' => by
          simp only [wire_lastCases_castSucc, wireVec_xor_castSucc]
          exact hnone w') w,
        fun w u hu => Wire.lastCases (fun h => ho2 u (by simpa only [wire_lastCases_last] using h))
          (fun w' h => by
            simp only [wire_lastCases_castSucc] at h
            rw [wireVec_xor_castSucc]
            exact hsome w' u h) w hu⟩
    · have hv0 : v ≠ 0 := fun h => hreuse ⟨none, iff_of_true rfl h, fun _ h' => by cases h'⟩
      have hex (u : Wire n s') : c'.wireVec u ≠ v := fun hu => hreuse ⟨some u,
        iff_of_false (by simp only [reduceCtorEq, not_false_eq_true]) hv0,
        fun _ h => Option.some.inj h ▸ hu⟩
      have hnot_rep (u : Wire (n + 1) g) (h : v = π (prev.wireVec u)) : False := by
        cases hr : rep u with
        | none => exact hv0 (h.trans ((hnone u).mp hr))
        | some w => exact hex w ((hsome u w hr).trans h.symm)
      cases hl : rep lhs with
      | none => exact absurd (by rw [hv_sum, (hnone lhs).mp hl, zero_add]) (hnot_rep rhs)
      | some u₀ =>
        cases hr : rep rhs with
        | none => exact absurd (by rw [hv_sum, (hnone rhs).mp hr, add_zero]) (hnot_rep lhs)
        | some u₁ =>
          have hcard : prevSet.card + 1 ≤ curSet.card := by
            have h1 := Finset.card_le_card (Finset.insert_subset (Finset.mem_filter.mpr
              ⟨mem_univ _, hv0, fun j h => hex (.input j) ((wireVec_input c' j).trans h.symm),
                fun k' hk' => Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun j _ h =>
                  hnot_rep (.gate j) (h.trans (congrArg π
                    (wireVec_xor_castSucc prev lhs rhs (.gate j))))) k' hk'⟩) hsub)
            rw [Finset.card_insert_of_notMem (fun hm => by
                obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hm
                exact Fin.castSucc_ne_last _ hEq),
              Finset.card_image_of_injective _ (Fin.castSucc_injective g)] at h1
            exact h1
          exact ⟨s' + 1, c'.xor u₀ u₁,
            Wire.lastCases (some (.gate (Fin.last s'))) (fun w' => (rep w').map Wire.castSucc),
            (Nat.add_le_add_right hs' 1).trans hcard,
            fun w => Wire.lastCases
              (by simp only [wire_lastCases_last, reduceCtorEq, false_iff]; exact hv0)
              (fun w' => by
                simp only [wire_lastCases_castSucc, wireVec_xor_castSucc, Option.map_eq_none_iff]
                exact hnone w') w,
            fun w u hu => Wire.lastCases (fun h => by
                simp only [wire_lastCases_last, Option.some.injEq] at h
                subst h
                rw [wireVec_xor_last, hsome lhs u₀ hl, hsome rhs u₁ hr]
                exact hv_sum.symm)
              (fun w' h => by
                simp only [wire_lastCases_castSucc, Option.map_eq_some_iff] at h
                obtain ⟨u', hu', rfl⟩ := h
                rw [wireVec_xor_castSucc, wireVec_xor_castSucc]
                exact hsome w' u' hu') w hu⟩

end XorChain

/-! ### Section 2: Complexity Measures and Exact Affine-to-Pure-XOR Equivalence -/

/-- Minimum length of a pure 2-input XOR chain realizing all nonzero rows of `M`. -/
noncomputable def xorChainComplexity {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  sInf {s : ℕ | ∃ c : XorChain n s, c.ComputesRows M}
open scoped Classical in
/-- Additive zero-row gate penalty: `1` if `M` has an all-zero row, `0` otherwise. -/
noncomputable def zeroRowPenalty {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  if ∃ i : Fin m, M i = 0 then 1 else 0

open scoped Classical in
/-- Number of nonzero rows of `M`. -/
@[expose] noncomputable def nonzeroRowCount {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => M i ≠ 0).card

open scoped Classical in
/-- Number of nonzero columns of `M`. -/
@[expose] noncomputable def nonzeroColCount {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => (fun i : Fin m => M i j) ≠ 0).card
/-- Upper bound on `xorChainComplexity` from any witness `XorChain`. -/
theorem xorChainComplexity_le_of_computesRows {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {c : XorChain n s} (hc : c.ComputesRows M) : xorChainComplexity M ≤ s := Nat.sInf_le ⟨c, hc⟩
/-- A matrix whose rows are all nonzero has `nonzeroRowCount M = m`. -/
theorem nonzeroRowCount_eq_of_forall_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : ∀ i : Fin m, M i ≠ 0) : nonzeroRowCount M = m := by
  classical simp only [nonzeroRowCount, Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ,
    Fintype.card_fin]
/-- A matrix whose columns are all nonzero has `nonzeroColCount M = n`. -/
theorem nonzeroColCount_eq_of_forall_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : ∀ j : Fin n, (fun i : Fin m => M i j) ≠ 0) : nonzeroColCount M = n := by
  classical simp only [nonzeroColCount, Finset.filter_true_of_mem fun j _ => h j, Finset.card_univ,
    Fintype.card_fin]
/-- Transposing a matrix exchanges nonzero rows and nonzero columns. -/
@[simp] theorem nonzeroRowCount_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    nonzeroRowCount Mᵀ = nonzeroColCount M := by
  classical exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
/-- Transposing a matrix exchanges nonzero columns and nonzero rows. -/
@[simp] theorem nonzeroColCount_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    nonzeroColCount Mᵀ = nonzeroRowCount M := by
  rw [← nonzeroRowCount_transpose, Matrix.transpose_transpose]
/-- The zero matrix has zero nonzero rows. -/
@[simp] theorem nonzeroRowCount_zero {m n : ℕ} :
    nonzeroRowCount (0 : Matrix (Fin m) (Fin n) (ZMod 2)) = 0 := by
  classical
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ => not_not.mpr rfl)
/-- The zero matrix has zero nonzero columns. -/
@[simp] theorem nonzeroColCount_zero {m n : ℕ} :
    nonzeroColCount (0 : Matrix (Fin m) (Fin n) (ZMod 2)) = 0 := by
  rw [← nonzeroRowCount_transpose, Matrix.transpose_zero, nonzeroRowCount_zero]
/-- The number of nonzero rows of an `m × n` matrix is at most `m`. -/
theorem nonzeroRowCount_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    nonzeroRowCount M ≤ m := by
  classical
  simpa only [nonzeroRowCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) (p := fun i => M i ≠ 0)
/-- The number of nonzero columns of an `m × n` matrix is at most `n`. -/
theorem nonzeroColCount_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    nonzeroColCount M ≤ n := by
  rw [← nonzeroRowCount_transpose]
  exact nonzeroRowCount_le Mᵀ
/-- A matrix with no zero rows has `zeroRowPenalty = 0`. -/
theorem zeroRowPenalty_eq_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : ∀ i : Fin m, M i ≠ 0) : zeroRowPenalty M = 0 := by
  classical simp only [zeroRowPenalty, show ¬ ∃ i : Fin m, M i = 0 from fun ⟨i, hi⟩ => h i hi,
    ↓reduceIte]
/-- A matrix with at least one zero row has `zeroRowPenalty = 1`. -/
theorem zeroRowPenalty_eq_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : ∃ i : Fin m, M i = 0) : zeroRowPenalty M = 1 := by
  classical simp only [zeroRowPenalty, h, ↓reduceIte]

private def affineWireVec {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (w : Wire n g) : Fin n → ZMod 2 :=
  fun j => p.trace (affineInterpretation (ZMod 2)) (Pi.single j 1) w -
    p.trace (affineInterpretation (ZMod 2)) 0 w
private theorem affineWireVec_input {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (i : Fin n) : affineWireVec p (.input i) = Pi.single i 1 := funext fun _ => by
  simp only [affineWireVec, Program.trace_input, Pi.zero_apply, sub_zero, Pi.single_apply, eq_comm]
private theorem affineWireVec_gate_castSucc {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (line : Line (affineSignature (ZMod 2)) n g) (w : Wire n g) :
    affineWireVec (p.gate line) w.castSucc = affineWireVec p w :=
  funext fun _ => by simp only [affineWireVec, Program.trace_gate_castSucc]
private theorem affineWireVec_gate_last {n g : ℕ} (p : Program (affineSignature (ZMod 2)) n g)
    (line : Line (affineSignature (ZMod 2)) n g) :
    affineWireVec (p.gate line) (.gate (Fin.last g)) =
      ∑ a, line.op.2.1 a • affineWireVec p (line.wires a) := funext fun _ => by
  simp only [affineWireVec, Program.trace_gate_last, affineInterpretation, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => (mul_sub _ _ _).symm

private theorem affine_gate_eq_xor_of_not_repr {n g : ℕ}
    (p : Program (affineSignature (ZMod 2)) n g)
    (line : Line (affineSignature (ZMod 2)) n g)
    (hline_fan : (affineSignature (ZMod 2)).Arity line.op ≤ 2)
    (hv0 : affineWireVec (p.gate line) (.gate (Fin.last g)) ≠ 0)
    (hnot_smul : ∀ (c : ZMod 2) (u : Wire n g),
      affineWireVec (p.gate line) (.gate (Fin.last g)) ≠ c • affineWireVec p u) :
    2 ≤ (affineSignature (ZMod 2)).Arity line.op ∧
      ∃ w₀ w₁ : Wire n g,
        affineWireVec (p.gate line) (.gate (Fin.last g)) =
          affineWireVec p w₀ + affineWireVec p w₁ := by
  rcases line with ⟨⟨k, a, b⟩, ws⟩
  change k ≤ 2 at hline_fan
  have hk2 : k = 2 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (by simp only [affineWireVec_gate_last, Finset.univ_eq_empty, Finset.sum_empty])
        hv0
    · exact absurd (by simp only [affineWireVec_gate_last, Fin.sum_univ_one])
        (hnot_smul (a 0) (ws 0))
    · rfl
  subst hk2
  have hv2 : affineWireVec (p.gate ⟨⟨2, a, b⟩, ws⟩) (.gate (Fin.last g)) =
      a 0 • affineWireVec p (ws 0) + a 1 • affineWireVec p (ws 1) := by
    simp only [affineWireVec_gate_last, Fin.sum_univ_two]
  have ha0 : a 0 = 1 := (zmod2_cases (a 0)).resolve_left fun h0 =>
    hnot_smul (a 1) (ws 1) (by rwa [h0, zero_smul, zero_add] at hv2)
  have ha1 : a 1 = 1 := (zmod2_cases (a 1)).resolve_left fun h0 =>
    hnot_smul (a 0) (ws 0) (by rwa [h0, zero_smul, add_zero] at hv2)
  rw [ha0, ha1, one_smul, one_smul] at hv2
  exact ⟨le_rfl, ws 0, ws 1, hv2⟩

private theorem exists_xorChain_of_affineProgram {n g : ℕ}
    (p : Program (affineSignature (ZMod 2)) n g) (hfan : p.FanInAtMost 2) :
    ∃ (s : ℕ) (ch : XorChain n s) (rep : Wire n g → Option (Wire n s)),
      s ≤ p.multiaryGates.card ∧
      s + (if ∃ k : Fin g, affineWireVec p (.gate k) = 0 then 1 else 0) ≤ g ∧
      (∀ w, rep w = none ↔ affineWireVec p w = 0) ∧
      (∀ w u, rep w = some u → ch.wireVec u = affineWireVec p w) := by
  classical
  induction p with
  | empty =>
    refine ⟨0, .empty, fun | .input i => some (.input i) | .gate k => k.elim0, Nat.zero_le _,
      by simp only [IsEmpty.exists_iff, ↓reduceIte, add_zero, le_rfl],
      fun | .input i => by
            simp only [reduceCtorEq, false_iff, affineWireVec_input]
            intro h
            have h1 := congrFun h i
            simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h1
          | .gate k => k.elim0,
      fun | .input i, _, hu => by
            cases hu
            rw [XorChain.wireVec_input, affineWireVec_input]
          | .gate k, _, _ => k.elim0⟩
  | @gate g p line ih =>
    rcases hfan with ⟨hp_fan, hline_fan⟩
    obtain ⟨s, ch, rep, hmult, hsize, hnone, hsome⟩ := ih hp_fan
    let v := affineWireVec (p.gate line) (.gate (Fin.last g))
    have hmult_le : p.multiaryGates.card ≤ (p.gate line).multiaryGates.card := by
      by_cases h2 : 2 ≤ (affineSignature (ZMod 2)).Arity line.op
      · rw [card_multiaryGates_gate_of_le p line h2]
        exact Nat.le_succ _
      · rw [card_multiaryGates_gate_of_lt p line h2]
    have hgate_le : p.multiaryGates.card ≤ g :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin g)
    have hzero_iff (hv0 : v ≠ 0) :
        (∃ k : Fin (g + 1), affineWireVec (p.gate line) (.gate k) = 0) ↔
        (∃ k : Fin g, affineWireVec p (.gate k) = 0) :=
      ⟨fun ⟨k, hk⟩ => Fin.lastCases (fun h => absurd h hv0) (fun j hj => ⟨j, by
          rwa [show Wire.gate j.castSucc = (Wire.gate j : Wire n g).castSucc from rfl,
            affineWireVec_gate_castSucc] at hj⟩) k hk,
       fun ⟨k, hk⟩ => ⟨k.castSucc, by
          rw [show Wire.gate k.castSucc = (Wire.gate k : Wire n g).castSucc from rfl,
            affineWireVec_gate_castSucc]
          exact hk⟩⟩
    by_cases hreuse : ∃ opt : Option (Wire n s),
        (opt = none ↔ v = 0) ∧ ∀ u, opt = some u → ch.wireVec u = v
    · obtain ⟨opt, ho1, ho2⟩ := hreuse
      refine ⟨s, ch, Wire.lastCases opt rep, hmult.trans hmult_le, ?_,
        fun w => Wire.lastCases (by simp only [wire_lastCases_last]; exact ho1) (fun w' => by
          simp only [wire_lastCases_castSucc, affineWireVec_gate_castSucc]
          exact hnone w') w,
        fun w u hu => Wire.lastCases (fun h => ho2 u (by simpa only [wire_lastCases_last] using h))
          (fun w' h => by
            simp only [wire_lastCases_castSucc] at h
            rw [affineWireVec_gate_castSucc]
            exact hsome w' u h) w hu⟩
      by_cases hv0 : v = 0
      · split_ifs <;> omega
      · simp only [hzero_iff hv0]
        omega
    · have hv0 : v ≠ 0 := fun h => hreuse ⟨none, iff_of_true rfl h, fun _ h' => by cases h'⟩
      have hex (u : Wire n s) : ch.wireVec u ≠ v := fun hu => hreuse ⟨some u,
        iff_of_false (by simp only [reduceCtorEq, not_false_eq_true]) hv0,
        fun _ h => Option.some.inj h ▸ hu⟩
      have hnot_smul (c : ZMod 2) (u : Wire n g) (h : v = c • affineWireVec p u) : False := by
        rcases zmod2_cases c with rfl | rfl
        · exact hv0 (by rwa [zero_smul] at h)
        · rw [one_smul] at h
          cases hr : rep u with
          | none => exact hv0 (h.trans ((hnone u).mp hr))
          | some w => exact hex w ((hsome u w hr).trans h.symm)
      obtain ⟨h2, w₀, w₁, hv2⟩ := affine_gate_eq_xor_of_not_repr p line hline_fan hv0 hnot_smul
      cases hrep0 : rep w₀ with
      | none => exact False.elim (hnot_smul 1 w₁
          (by dsimp only [v]; rw [hv2, (hnone w₀).mp hrep0, zero_add, one_smul]))
      | some u₀ =>
        cases hrep1 : rep w₁ with
        | none => exact False.elim (hnot_smul 1 w₀
            (by dsimp only [v]; rw [hv2, (hnone w₁).mp hrep1, add_zero, one_smul]))
        | some u₁ =>
          exact ⟨s + 1, ch.xor u₀ u₁,
            Wire.lastCases (some (.gate (Fin.last s))) (fun w' => (rep w').map Wire.castSucc),
            by rw [card_multiaryGates_gate_of_le p _ h2]; omega,
            by simp only [hzero_iff hv0]; omega,
            fun w => Wire.lastCases
              (by simp only [wire_lastCases_last, reduceCtorEq, false_iff]; exact hv0)
              (fun w' => by
                simp only [wire_lastCases_castSucc, affineWireVec_gate_castSucc,
                  Option.map_eq_none_iff]
                exact hnone w') w,
            fun w u hu => Wire.lastCases (fun h => by
                simp only [wire_lastCases_last, Option.some.injEq] at h
                subst h
                rw [XorChain.wireVec_xor_last, hsome w₀ u₀ hrep0, hsome w₁ u₁ hrep1]
                exact hv2.symm)
              (fun w' h => by
                simp only [wire_lastCases_castSucc, Option.map_eq_some_iff] at h
                obtain ⟨u', hu', rfl⟩ := h
                rw [XorChain.wireVec_xor_castSucc, affineWireVec_gate_castSucc]
                exact hsome w' u' hu') w hu⟩
private theorem exists_foldAdd_program {m g : ℕ} (p : Program (affineSignature (ZMod 2)) m g)
    (hfan : p.FanInAtMost 2) (z : Wire m g)
    (hz : ∀ y, p.trace (affineInterpretation (ZMod 2)) y z = 0) (ws : List (Wire m g)) :
    ∃ (d : ℕ) (p' : Program (affineSignature (ZMod 2)) m (g + d)) (out : Wire m (g + d)),
      p'.FanInAtMost 2 ∧ p'.multiaryGates.card = p.multiaryGates.card + (ws.length - 1) ∧
      (∀ y (u : Wire m g), p'.trace (affineInterpretation (ZMod 2)) y (u.castAdd d) =
        p.trace (affineInterpretation (ZMod 2)) y u) ∧
      (∀ y, p'.trace (affineInterpretation (ZMod 2)) y out =
        (ws.map (p.trace (affineInterpretation (ZMod 2)) y)).sum) := by
  induction ws with
  | nil => exact ⟨0, p, z, hfan, by simp only [List.length_nil, Nat.zero_sub, add_zero],
      fun _ u => by cases u <;> rfl, fun y => by simpa only [List.map_nil, List.sum_nil] using hz y⟩
  | cons w ws ih => cases ws with
    | nil => exact ⟨0, p, w, hfan, by simp only [List.length_singleton, Nat.sub_self, add_zero],
        fun _ u => by cases u <;> rfl,
        fun _ => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]⟩
    | cons _ _ =>
      obtain ⟨d, p', acc, hfan', hmult', hpres', hout'⟩ := ih
      let line : Line (affineSignature (ZMod 2)) m (g + d) := ⟨⟨2, ![1, 1], 0⟩, ![w.castAdd d, acc]⟩
      refine ⟨d + 1, p'.gate line, .gate (Fin.last (g + d)), ⟨hfan', le_rfl⟩,
        by rw [card_multiaryGates_gate_of_le p' line le_rfl, hmult']
           simp only [List.length_cons]; omega,
        fun y u => by rw [show u.castAdd (d + 1) = (u.castAdd d).castSucc by cases u <;> rfl,
          Program.trace_gate_castSucc, hpres'],
        fun y => by rw [Program.trace_gate_last]; simp only [line, affineInterpretation_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_zero, hpres',
          hout', List.map_cons, List.sum_cons]⟩
private theorem affineWireVec_outputs_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {c : Circuit (affineSignature (ZMod 2)) n m}
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) (i : Fin m) :
    affineWireVec c.program (c.outputs i) = M i := funext fun j => by
  have h1 := congrFun (hcomp (Pi.single j 1)) i; have h0 := congrFun (hcomp 0) i
  simp only [Circuit.eval, Function.comp_apply, Matrix.mulVec_single_one, Matrix.mulVec_zero,
    Pi.zero_apply, Matrix.col_apply] at h1 h0; simp only [affineWireVec, h1, h0, sub_zero]
private theorem computesRows_of_rep {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {c : Circuit (affineSignature (ZMod 2)) n m}
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) {ch : XorChain n s}
    {rep : Wire n c.size → Option (Wire n s)}
    (hnone : ∀ w, rep w = none ↔ affineWireVec c.program w = 0)
    (hsome : ∀ w u, rep w = some u → ch.wireVec u = affineWireVec c.program w) :
    ch.ComputesRows M := fun i hi => by
  have hrow := affineWireVec_outputs_eq hcomp i
  cases hrep : rep (c.outputs i) with
  | none => exact absurd (hrow.symm.trans ((hnone (c.outputs i)).mp hrep)) hi
  | some u => exact ⟨u, (hsome (c.outputs i) u hrep).trans hrow⟩

/-- Every matrix admits an optimal `XorChain` of exact length `xorChainComplexity M`. -/
theorem exists_xorChain_eq_xorChainComplexity {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ c : XorChain n (xorChainComplexity M), c.ComputesRows M := by
  classical
  have hprog : ∀ I : Finset (Fin m),
      ∃ (g : ℕ) (p : Program (affineSignature (ZMod 2)) n g) (z : Wire n g),
        p.FanInAtMost 2 ∧ (∀ x, p.trace (affineInterpretation (ZMod 2)) x z = 0) ∧
        ∀ i ∈ I, ∃ w, ∀ x, p.trace (affineInterpretation (ZMod 2)) x w = (M *ᵥ x) i := by
    intro I; induction I using Finset.induction_on with
    | empty =>
      let zl : Line (affineSignature (ZMod 2)) n 0 := ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩
      exact ⟨1, Program.empty.gate zl, .gate (Fin.last 0), ⟨trivial, Nat.zero_le 2⟩,
        fun _ => by simp only [Program.trace_gate_last, zl, affineInterpretation,
          Fin.sum_univ_zero, add_zero], fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert i I _ ih =>
      obtain ⟨g, p, z, hfan, hz, hrows⟩ := ih
      let S := Finset.univ.filter fun j : Fin n => M i j ≠ 0
      obtain ⟨d, p', out, hfan', _, hpres', hout'⟩ :=
        exists_foldAdd_program p hfan z hz (S.toList.map Wire.input)
      refine ⟨g + d, p', z.castAdd d, hfan', fun x => (hpres' x z).trans (hz x), fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjI
      · exact ⟨out, fun x => by
          rw [hout', List.map_map, show S.toList.map (p.trace (affineInterpretation (ZMod 2)) x ∘
              Wire.input) = S.toList.map x from List.map_congr_left fun a _ =>
              Program.trace_input p _ x a, sum_toList_map, Matrix.mulVec, dotProduct,
            Finset.sum_filter]
          exact Finset.sum_congr rfl fun a _ => by rcases zmod2_cases (M j a) with h | h <;>
            simp only [h, ne_eq, not_true_eq_false, one_ne_zero, not_false_eq_true, ↓reduceIte,
              zero_mul, one_mul]⟩
      · obtain ⟨w, hw⟩ := hrows j hjI; exact ⟨w.castAdd d, fun x => (hpres' x w).trans (hw x)⟩
  obtain ⟨_, p, _, hfan, _, hrows⟩ := hprog Finset.univ
  let circ : Circuit (affineSignature (ZMod 2)) n m :=
    ⟨p, fun i => Classical.choose (hrows i (Finset.mem_univ i))⟩
  obtain ⟨s, ch, _, _, _, hnone, hsome⟩ := exists_xorChain_of_affineProgram circ.program hfan
  exact Nat.sInf_mem (⟨s, ch, computesRows_of_rep (c := circ) (M := M) (fun x => funext fun i =>
    Classical.choose_spec (hrows i (Finset.mem_univ i)) x) hnone hsome⟩ :
    ({s : ℕ | ∃ c : XorChain n s, c.ComputesRows M}).Nonempty)
/-- **Affine-to-pure-XOR lower bound (multiary size):** `xorChainComplexity M ≤ c.multiarySize`. -/
theorem xorChainComplexity_le_multiarySize {m n : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    {c : Circuit (affineSignature (ZMod 2)) n m} (hfan : c.FanInAtMost 2)
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) :
    xorChainComplexity M ≤ c.multiarySize := by
  obtain ⟨_, _, _, hmult, _, hnone, hsome⟩ := exists_xorChain_of_affineProgram c.program hfan
  exact (xorChainComplexity_le_of_computesRows (computesRows_of_rep hcomp hnone hsome)).trans hmult
/-- **Affine-to-pure-XOR lower bound (total size):**
`xorChainComplexity M + zeroRowPenalty M ≤ c.size`. -/
theorem xorChainComplexity_add_zeroRowPenalty_le_size {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {c : Circuit (affineSignature (ZMod 2)) n m}
    (hfan : c.FanInAtMost 2)
    (hcomp : c.Computes (affineInterpretation (ZMod 2)) fun x => M *ᵥ x) :
    xorChainComplexity M + zeroRowPenalty M ≤ c.size := by
  classical
  obtain ⟨s, _, _, _, hsize, hnone, hsome⟩ := exists_xorChain_of_affineProgram c.program hfan
  have hle := xorChainComplexity_le_of_computesRows (computesRows_of_rep hcomp hnone hsome)
  by_cases hz : ∃ i : Fin m, M i = 0
  · obtain ⟨i, hi⟩ := hz; have hpen := zeroRowPenalty_eq_one ⟨i, hi⟩
    have hgate : ∃ k : Fin c.size, affineWireVec c.program (.gate k) = 0 := by
      have hrow := affineWireVec_outputs_eq hcomp i; cases hout : c.outputs i with
      | input j =>
        have h := congrFun ((hout ▸ hrow).trans hi) j
        simp only [affineWireVec_input, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h
      | gate k => exact ⟨k, (hout ▸ hrow).trans hi⟩
    simp only [hgate, ↓reduceIte] at hsize; omega
  · rw [zeroRowPenalty_eq_zero fun i hi => hz ⟨i, hi⟩]; omega
/-- **Matching optimal affine circuit construction:** every binary matrix `M` is computed by a
fan-in-2 affine circuit with `multiarySize = xorChainComplexity M` and
`size = xorChainComplexity M + zeroRowPenalty M`. -/
theorem exists_affineCircuit_eq_xorChainComplexity {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ c : Circuit (affineSignature (ZMod 2)) n m,
      c.FanInAtMost 2 ∧ c.Computes (affineInterpretation (ZMod 2)) (fun x => M *ᵥ x) ∧
      c.multiarySize = xorChainComplexity M ∧ c.size = xorChainComplexity M + zeroRowPenalty M := by
  classical
  obtain ⟨ch, hch⟩ := exists_xorChain_eq_xorChainComplexity M; let s := xorChainComplexity M
  by_cases hz : ∃ i : Fin m, M i = 0
  · let zl : Line (affineSignature (ZMod 2)) n s := ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩
    refine ⟨⟨ch.toProgram.gate zl, fun i =>
      if h : M i = 0 then .gate (Fin.last s) else (Classical.choose (hch i h)).castSucc⟩,
      ⟨ch.toProgram_fanInAtMost, Nat.zero_le 2⟩, fun x => funext fun i => ?_, by
        simp only [Circuit.multiarySize]
        rw [card_multiaryGates_gate_of_lt ch.toProgram zl (Nat.not_le.mpr Nat.zero_lt_two),
          ch.toProgram_multiaryGates_card], by simp only [zeroRowPenalty_eq_one hz]⟩
    simp only [Circuit.eval, Function.comp_apply, Matrix.mulVec]; by_cases h0 : M i = 0
    · simp only [h0, ↓reduceDIte, zero_dotProduct]; dsimp only [s]; rw [Program.trace_gate_last]
      simp only [zl, affineInterpretation, Fin.sum_univ_zero, add_zero]
    · simp only [h0, ↓reduceDIte, Program.trace_gate_castSucc, XorChain.trace_toProgram,
        Classical.choose_spec (hch i h0)]
  · refine ⟨⟨ch.toProgram, fun i => Classical.choose (hch i fun h0 => hz ⟨i, h0⟩)⟩,
      ch.toProgram_fanInAtMost, fun x => funext fun i => by
        simp only [Circuit.eval, Function.comp_apply, XorChain.trace_toProgram,
          Classical.choose_spec (hch i fun h0 => hz ⟨i, h0⟩), Matrix.mulVec],
      ch.toProgram_multiaryGates_card,
      by simp only [zeroRowPenalty_eq_zero (fun i h0 => hz ⟨i, h0⟩), add_zero]⟩

/-! ### Section 3: Invariance, Composition, and Exact Transposition Duality -/
private def XorChain.mapInputWire {n₁ n₂ s : ℕ} (e : Fin n₁ ≃ Fin n₂) : Wire n₁ s → Wire n₂ s
  | .input i => .input (e i) | .gate k => .gate k
private def XorChain.mapInputs {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    ∀ {s : ℕ}, XorChain n₁ s → XorChain n₂ s
  | _, .empty => .empty
  | _, .xor prev lhs rhs => (prev.mapInputs e).xor (mapInputWire e lhs) (mapInputWire e rhs)
private theorem XorChain.wireVec_mapInputs {n₁ n₂ s : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (c : XorChain n₁ s) (w : Wire n₁ s) (j : Fin n₂) :
    (c.mapInputs e).wireVec (XorChain.mapInputWire e w) j = c.wireVec w (e.symm j) := by
  induction c with
  | empty => cases w with
    | input i => simp only [mapInputs, mapInputWire, wireVec, Pi.single_apply,
        show (j = e i ↔ e.symm j = i) from ⟨fun h => by rw [h, Equiv.symm_apply_apply],
          fun h => by rw [← h, Equiv.apply_symm_apply]⟩]
    | gate k => exact k.elim0
  | xor prev lhs rhs ih =>
    refine Wire.lastCases (by rw [mapInputs, mapInputWire, wireVec_xor_last, wireVec_xor_last,
        Pi.add_apply, Pi.add_apply, ih lhs, ih rhs])
      (fun w' => by rw [show mapInputWire e w'.castSucc = (mapInputWire e w').castSucc by
        cases w' <;> rfl, mapInputs, wireVec_xor_castSucc, wireVec_xor_castSucc]; exact ih w') w
/-- Row and column permutations preserve `xorChainComplexity`. -/
theorem xorChainComplexity_reindex {m₁ m₂ n₁ n₂ : ℕ}
    (M : Matrix (Fin m₁) (Fin n₁) (ZMod 2)) (eRow : Fin m₁ ≃ Fin m₂) (eCol : Fin n₁ ≃ Fin n₂) :
    xorChainComplexity (Matrix.reindex eRow eCol M) = xorChainComplexity M := by
  have hle {a₁ a₂ b₁ b₂ : ℕ} (A : Matrix (Fin a₁) (Fin b₁) (ZMod 2)) (r : Fin a₁ ≃ Fin a₂)
      (q : Fin b₁ ≃ Fin b₂) : xorChainComplexity (Matrix.reindex r q A) ≤ xorChainComplexity A := by
    obtain ⟨ch, hch⟩ := exists_xorChain_eq_xorChainComplexity A
    refine xorChainComplexity_le_of_computesRows (c := ch.mapInputs q) fun i₂ hi₂ => ?_
    obtain ⟨w, hw⟩ := hch (r.symm i₂) fun h0 => hi₂ (funext fun j₂ => by
      simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Pi.zero_apply] using
        congrFun h0 (q.symm j₂))
    exact ⟨XorChain.mapInputWire q w, funext fun j₂ => by rw [XorChain.wireVec_mapInputs, hw]; rfl⟩
  refine le_antisymm (hle M eRow eCol) ?_
  have hback := hle (Matrix.reindex eRow eCol M) eRow.symm eCol.symm
  rwa [show Matrix.reindex eRow.symm eCol.symm (Matrix.reindex eRow eCol M) = M by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]] at hback
/-- Subadditivity under matrix multiplication when `B` has no zero rows. -/
theorem xorChainComplexity_mul_le {m k n : ℕ} {A : Matrix (Fin m) (Fin k) (ZMod 2)}
    {B : Matrix (Fin k) (Fin n) (ZMod 2)} (hB : ∀ j : Fin k, B j ≠ 0) :
    xorChainComplexity (A * B) ≤ xorChainComplexity A + xorChainComplexity B := by
  classical
  obtain ⟨chB, hchB⟩ := exists_xorChain_eq_xorChainComplexity B
  obtain ⟨chA, hchA⟩ := exists_xorChain_eq_xorChainComplexity A
  let feed : Fin k → Wire n (xorChainComplexity B) := fun j => Classical.choose (hchB j (hB j))
  refine (xorChainComplexity_le_of_computesRows (c := chB.append feed chA) fun i hi => ?_).trans_eq
    (Nat.add_comm _ _)
  obtain ⟨w, hw⟩ := hchA i fun h0 => hi (funext fun j => by
    simp only [Matrix.mul_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun t _ => by rw [congrFun h0 t, Pi.zero_apply, zero_mul])
  refine ⟨Program.appendedWire feed w, ?_⟩; rw [XorChain.wireVec_append]; funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [Classical.choose_spec (hchB t (hB t))]
private def zeroGateProg : ∀ {n s : ℕ}, XorChain n s → Fin s →
    Program (affineSignature (ZMod 2)) n s
  | _, _, .empty, k => k.elim0
  | _, _ + 1, .xor prev lhs rhs, k =>
      Fin.lastCases (prev.toProgram.gate ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩)
        (fun k' => (zeroGateProg prev k').gate ⟨⟨2, ![1, 1], 0⟩, ![lhs, rhs]⟩) k
private theorem zeroGateProg_spec {n g : ℕ} (c : XorChain n g) (j : Fin g)
    (hgg : ∀ side t, c.gateArg side t ≠ .gate j) :
    (zeroGateProg c j).FanInAtMost 2 ∧ (zeroGateProg c j).multiaryGates.card + 1 = g ∧
    ∀ (x : Fin n → ZMod 2) (w : Wire n g),
      (zeroGateProg c j).trace (affineInterpretation (ZMod 2)) x w =
        if w = .gate j then 0 else c.wireVec w ⬝ᵥ x := by
  induction c with
  | empty => exact j.elim0
  | @xor g prev lhs rhs ih =>
    refine Fin.lastCases (fun _ => ⟨?_, ?_, ?_⟩) (fun j' hgg => ?_) j hgg
    · simp only [zeroGateProg, Fin.lastCases_last]
      exact ⟨prev.toProgram_fanInAtMost, Nat.zero_le 2⟩
    · simp only [zeroGateProg, Fin.lastCases_last]
      rw [card_multiaryGates_gate_of_lt _ _ (Nat.not_le.mpr Nat.zero_lt_two),
        prev.toProgram_multiaryGates_card]
    · intro x w
      refine Wire.lastCases ?_ (fun w' => ?_) w
      · simp only [zeroGateProg, Fin.lastCases_last, Program.trace_gate_last, affineInterpretation,
          Fin.sum_univ_zero, add_zero, ↓reduceIte]
      · have hne : w'.castSucc ≠ Wire.gate (Fin.last g) := by
          cases w' <;> simp only [Wire.castSucc, ne_eq, reduceCtorEq, Wire.gate.injEq,
            Fin.castSucc_ne_last, not_false_eq_true]
        simp only [zeroGateProg, Fin.lastCases_last, Program.trace_gate_castSucc,
          XorChain.trace_toProgram, XorChain.wireVec_xor_castSucc, hne, ↓reduceIte]
    · have hl_ne : lhs ≠ .gate j' := fun h => hgg false (Fin.last g) (by
        simp only [XorChain.gateArg, Fin.lastCases_last, Bool.cond_false, h]
        rfl)
      have hr_ne : rhs ≠ .gate j' := fun h => hgg true (Fin.last g) (by
        simp only [XorChain.gateArg, Fin.lastCases_last, Bool.cond_true, h]
        rfl)
      obtain ⟨hf, hm, htr⟩ := ih j' fun side t h => hgg side t.castSucc (by
        simp only [XorChain.gateArg, Fin.lastCases_castSucc, h]
        rfl)
      refine ⟨?_, ?_, ?_⟩
      · simp only [zeroGateProg, Fin.lastCases_castSucc]
        exact ⟨hf, le_rfl⟩
      · simp only [zeroGateProg, Fin.lastCases_castSucc]
        rw [card_multiaryGates_gate_of_le _ _ le_rfl]
        omega
      · intro x w
        refine Wire.lastCases ?_ (fun w' => ?_) w
        · have hne : (Wire.gate (Fin.last g) : Wire n (g + 1)) ≠ Wire.gate j'.castSucc := by
            simp only [ne_eq, Wire.gate.injEq, (Fin.castSucc_ne_last j').symm, not_false_eq_true]
          simp only [zeroGateProg, Fin.lastCases_castSucc, Program.trace_gate_last,
            affineInterpretation_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, one_mul, add_zero, htr x lhs, htr x rhs, hl_ne, hr_ne, hne,
            ↓reduceIte, XorChain.wireVec_xor_last, add_dotProduct]
        · have hiff : (w'.castSucc = Wire.gate j'.castSucc) ↔ (w' = Wire.gate j') := by
            cases w' <;> simp only [Wire.castSucc, reduceCtorEq, Wire.gate.injEq, Fin.castSucc_inj]
          simp only [zeroGateProg, Fin.lastCases_castSucc, Program.trace_gate_castSucc,
            XorChain.wireVec_xor_castSucc, htr x w', hiff]

private theorem not_minimal_of_unused {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (ch : XorChain n s) (hs : s = xorChainComplexity M)
    (ω : {i : Fin m // M i ≠ 0} → Wire n s) (hω : ∀ i, ch.wireVec (ω i) = M i.val)
    (k : Fin s) (ho : ∀ i, ω i ≠ .gate k)
    (hg : ∀ (side : Bool) (t : Fin s), ch.gateArg side t ≠ .gate k) : False := by
  classical
  obtain ⟨hfan, hmult, htr⟩ := zeroGateProg_spec ch k hg
  let circ : Circuit (affineSignature (ZMod 2)) n m :=
    ⟨zeroGateProg ch k, fun i => if h : M i = 0 then .gate k else ω ⟨i, h⟩⟩
  have hle := xorChainComplexity_le_multiarySize (M := M) (c := circ) hfan
    fun x => funext fun i => by
      simp only [Circuit.eval, Function.comp_apply, circ, Matrix.mulVec]
      by_cases h0 : M i = 0
      · simp only [h0, ↓reduceDIte, htr x (.gate k), ↓reduceIte, zero_dotProduct]
      · simp only [h0, ↓reduceDIte, htr x (ω ⟨i, h0⟩), ho ⟨i, h0⟩, ↓reduceIte, hω ⟨i, h0⟩]
  change xorChainComplexity M ≤ (zeroGateProg ch k).multiaryGates.card at hle
  omega

open scoped Classical in
private theorem exists_transpose_program {m n s : ℕ} {M : Matrix (Fin m) (Fin n) (ZMod 2)}
    (ch : XorChain n s) (ω : {i : Fin m // M i ≠ 0} → Wire n s) :
    let outSet (v : Wire n s) : Finset {i : Fin m // M i ≠ 0} :=
      Finset.univ.filter fun i => ω i = v
    let argSet (v : Wire n s) : Finset (Bool × Fin s) :=
      Finset.univ.filter fun p : Bool × Fin s => ch.gateArg p.1 p.2 = v
    ∃ (g : ℕ) (p : Program (affineSignature (ZMod 2)) m g) (rep : Wire n s → Wire m g),
      p.FanInAtMost 2 ∧
      p.multiaryGates.card = ∑ v : Wire n s, ((outSet v).card + (argSet v).card - 1) ∧
      ∀ (y : Fin m → ZMod 2) (v : Wire n s),
        p.trace (affineInterpretation (ZMod 2)) y (rep v) =
          (∑ i ∈ outSet v, y i.val) +
          ∑ e ∈ argSet v, p.trace (affineInterpretation (ZMod 2)) y (rep (.gate e.2)) := by
  intro outSet argSet
  let deg (v : Wire n s) : ℕ := (outSet v).card + (argSet v).card
  suffices hbuild : ∀ r ≤ n + s, ∃ (g : ℕ) (p : Program (affineSignature (ZMod 2)) m g)
      (z : Wire m g) (rep : Wire n s → Wire m g), p.FanInAtMost 2 ∧
      (∀ y, p.trace (affineInterpretation (ZMod 2)) y z = 0) ∧
      p.multiaryGates.card = ∑ v ∈ univ.filter (fun v : Wire n s => n + s - r ≤ v.toNat),
        (deg v - 1) ∧
      ∀ (y : Fin m → ZMod 2) (v : Wire n s), n + s - r ≤ v.toNat →
        p.trace (affineInterpretation (ZMod 2)) y (rep v) =
          (∑ i ∈ outSet v, y i.val) +
          ∑ e ∈ argSet v, p.trace (affineInterpretation (ZMod 2)) y (rep (.gate e.2)) by
    obtain ⟨g, p, _, rep, hfan, _, hmult, hspec⟩ := hbuild (n + s) le_rfl
    have huniv :
        (Finset.univ.filter fun v : Wire n s => n + s - (n + s) ≤ v.toNat) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, Nat.sub_self, Nat.zero_le, and_self]
    rw [huniv] at hmult
    exact ⟨g, p, rep, hfan, hmult, fun y v => hspec y v (by omega)⟩
  intro r
  induction r with
  | zero =>
    intro _
    let zl : Line (affineSignature (ZMod 2)) m 0 := ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩
    refine ⟨1, Program.empty.gate zl, .gate (Fin.last 0), fun _ => .gate (Fin.last 0),
      ⟨trivial, Nat.zero_le 2⟩, fun _ => by
        simp only [Program.trace_gate_last, zl, affineInterpretation, Fin.sum_univ_zero, add_zero],
      ?_, fun _ v hv => absurd hv (not_le_of_gt v.toNat_lt)⟩
    rw [filter_eq_empty_iff.mpr fun v _ h => not_le_of_gt v.toNat_lt h, sum_empty,
      card_multiaryGates_gate_of_lt Program.empty zl (Nat.not_le.mpr Nat.zero_lt_two),
      card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun k => k.elim0
  | succ r ih =>
    intro hr
    obtain ⟨g, p, z, rep, hfan, hz, hmult, hspec⟩ := ih (Nat.le_of_succ_le hr)
    let idx := n + s - (r + 1)
    have hidx : idx < n + s := by omega
    let v₀ := Wire.ofNat idx hidx
    have hv₀ : v₀.toNat = idx := Wire.toNat_ofNat idx hidx
    have hsucc : n + s - r = idx + 1 := by omega
    let ws : List (Wire m g) := (outSet v₀).toList.map (fun i => Wire.input i.val) ++
        (argSet v₀).toList.map fun e => rep (.gate e.2)
    obtain ⟨d, p', out, hfan', hmult', hpres', hout'⟩ := exists_foldAdd_program p hfan z hz ws
    let rep' : Wire n s → Wire m (g + d) := fun v => if v = v₀ then out else (rep v).castAdd d
    have hchild_ne (v : Wire n s) (e : Bool × Fin s) (hv : idx ≤ v.toNat) (he : e ∈ argSet v) :
        Wire.gate e.2 ≠ v₀ := fun hEq => by
      have hgt : idx < (Wire.gate e.2 : Wire n s).toNat := by
        cases v with
        | input _ =>
          simp only [Wire.toNat_gate]
          simp only [Wire.toNat_input] at hv
          omega
        | gate k =>
          have hlt := ch.gateArg_lt e.1 e.2 k (Finset.mem_filter.mp he).2
          simp only [Wire.toNat_gate] at hv ⊢
          omega
      rw [hEq, hv₀] at hgt
      omega
    refine ⟨g + d, p', z.castAdd d, rep', hfan', fun y => (hpres' y z).trans (hz y), ?_, ?_⟩
    · have hfilt_eq : (Finset.univ.filter fun v : Wire n s => idx ≤ v.toNat) =
          insert v₀ (Finset.univ.filter fun v : Wire n s => n + s - r ≤ v.toNat) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsucc]
        refine ⟨fun hle => if heq : v.toNat = idx then
            Or.inl (Wire.toNat_injective (heq.trans hv₀.symm)) else Or.inr (by omega),
          fun h => by rcases h with rfl | hgt <;> [rw [hv₀]; omega]⟩
      rw [hfilt_eq, Finset.sum_insert (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv₀, hsucc]; omega),
        hmult', hmult, show ws.length = deg v₀ by
          simp only [ws, List.length_append, List.length_map, Finset.length_toList, deg], add_comm]
    · intro y v hv
      by_cases hvEq : v = v₀
      · subst hvEq
        simp only [rep', ↓reduceIte, hout', ws, List.map_append, List.sum_append]
        congr 1
        · rw [List.map_map, show (outSet v₀).toList.map
              (p.trace (affineInterpretation (ZMod 2)) y ∘ fun i => Wire.input i.val) =
              (outSet v₀).toList.map (fun i => y i.val) from
              List.map_congr_left fun i _ => Program.trace_input p _ y i.val, sum_toList_map]
        · rw [List.map_map, show (argSet v₀).toList.map
              (p.trace (affineInterpretation (ZMod 2)) y ∘ fun e => rep (.gate e.2)) =
              (argSet v₀).toList.map
                (fun e => p'.trace (affineInterpretation (ZMod 2)) y (rep' (.gate e.2))) from
              List.map_congr_left fun e he => by
                simp only [Function.comp_apply, rep',
                  hchild_ne v₀ e hv (Finset.mem_toList.mp he), ↓reduceIte, hpres'], sum_toList_map]
      · have hgt : n + s - r ≤ v.toNat := by
          have hne : v.toNat ≠ idx := fun h => hvEq (Wire.toNat_injective (h.trans hv₀.symm))
          omega
        simp only [rep', hvEq, ↓reduceIte, hpres', hspec y v hgt]
        congr 1
        exact Finset.sum_congr rfl fun e he => by
          simp only [hchild_ne v e hv he, ↓reduceIte, hpres']

open scoped Classical in
private theorem computes_transpose_of_reverse_trace {m n s g : ℕ}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} (ch : XorChain n s)
    (ω : {i : Fin m // M i ≠ 0} → Wire n s) (hω : ∀ i, ch.wireVec (ω i) = M i.val)
    (p : Program (affineSignature (ZMod 2)) m g) (rep : Wire n s → Wire m g)
    (hspec : ∀ (y : Fin m → ZMod 2) (v : Wire n s),
      p.trace (affineInterpretation (ZMod 2)) y (rep v) =
        (∑ i ∈ Finset.univ.filter fun i => ω i = v, y i.val) +
        ∑ e ∈ Finset.univ.filter fun e : Bool × Fin s => ch.gateArg e.1 e.2 = v,
          p.trace (affineInterpretation (ZMod 2)) y (rep (.gate e.2))) :
    ({ program := p, outputs := fun j => rep (.input j) } :
      Circuit (affineSignature (ZMod 2)) m n).Computes
      (affineInterpretation (ZMod 2)) (fun y => Mᵀ *ᵥ y) := by
  have hfib {α : Type} [Fintype α] (f : α → Wire n s) (a : α → ZMod 2) (b : Wire n s → ZMod 2) :
      (∑ v : Wire n s, (∑ x ∈ univ.filter (fun x => f x = v), a x) * b v) = ∑ x, a x * b (f x) := by
    simp_rw [sum_mul, sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  intro y
  funext j₀
  let x : Fin n → ZMod 2 := Pi.single j₀ 1
  let z (v : Wire n s) : ZMod 2 := ch.wireVec v ⬝ᵥ x
  let q (v : Wire n s) : ZMod 2 := p.trace (affineInterpretation (ZMod 2)) y (rep v)
  have hsum1 : ∑ v : Wire n s, q v * z v =
      (∑ j : Fin n, q (.input j) * x j) + ∑ t : Fin s, q (.gate t) * z (.gate t) := by
    have huniv : (Finset.univ : Finset (Wire n s)) =
        Finset.univ.image Wire.input ∪ Finset.univ.image Wire.gate := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      cases v with
      | input a => exact Or.inl ⟨a, rfl⟩
      | gate b => exact Or.inr ⟨b, rfl⟩
    rw [huniv, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hb⟩ := Finset.mem_image.mp h2
        cases hb),
      Finset.sum_image (fun _ _ _ _ h => Wire.input.inj h),
      Finset.sum_image (fun _ _ _ _ h => Wire.gate.inj h)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      simp only [z, XorChain.wireVec_input, single_dotProduct_eq]
  have hsum2 : ∑ v : Wire n s, q v * z v =
      (∑ i : Fin m, y i * (M *ᵥ x) i) + ∑ t : Fin s, q (.gate t) * z (.gate t) := by
    calc ∑ v : Wire n s, q v * z v
        = (∑ v, (∑ i ∈ Finset.univ.filter fun i => ω i = v, y i.val) * z v) +
          (∑ v, (∑ e ∈ Finset.univ.filter fun e : Bool × Fin s => ch.gateArg e.1 e.2 = v,
            q (.gate e.2)) * z v) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by
            rw [show q v = _ from hspec y v, add_mul]
            rfl
      _ = (∑ i : Fin m, y i * (M *ᵥ x) i) +
          ∑ e : Bool × Fin s, q (.gate e.2) * z (ch.gateArg e.1 e.2) := by
          congr 1
          · rw [hfib ω (fun i => y i.val) z,
              show (∑ i : {i : Fin m // M i ≠ 0}, y i.val * z (ω i)) =
                ∑ i : {i : Fin m // M i ≠ 0}, y i.val * (M *ᵥ x) i.val from
                Finset.sum_congr rfl fun i _ => by simp only [z, hω i, Matrix.mulVec],
              ← Finset.sum_subtype (Finset.univ.filter fun i : Fin m => M i ≠ 0)
                (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
                (fun i => y i * (M *ᵥ x) i), Finset.sum_filter]
            exact Finset.sum_congr rfl fun i _ => by
              by_cases hi : M i = 0
              · simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte, Matrix.mulVec,
                  zero_dotProduct, mul_zero]
              · simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
          · exact hfib (fun e : Bool × Fin s => ch.gateArg e.1 e.2) (fun e => q (.gate e.2)) z
      _ = (∑ i : Fin m, y i * (M *ᵥ x) i) + ∑ t : Fin s, q (.gate t) * z (.gate t) := by
          congr 1
          rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by
            rw [add_comm, ← mul_add]
            simp only [z, ch.wireVec_gate t, add_dotProduct]
  have hcancel := add_right_cancel (hsum1.symm.trans hsum2)
  have hlhs : (∑ j : Fin n, q (.input j) * x j) = q (.input j₀) := by
    rw [show (∑ j : Fin n, q (.input j) * x j) = (fun j => q (.input j)) ⬝ᵥ Pi.single j₀ 1
      from rfl, dotProduct_single, mul_one]
  have hrhs : (∑ i : Fin m, y i * (M *ᵥ x) i) = (Mᵀ *ᵥ y) j₀ := by
    rw [show M *ᵥ x = M.col j₀ from Matrix.mulVec_single_one M j₀]
    simp only [Matrix.col_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hlhs, hrhs] at hcancel
  exact hcancel

open scoped Classical in
private theorem xorChainComplexity_transpose_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    xorChainComplexity Mᵀ + nonzeroColCount M ≤ xorChainComplexity M + nonzeroRowCount M := by
  obtain ⟨ch, hch⟩ := exists_xorChain_eq_xorChainComplexity M
  let s := xorChainComplexity M
  let ω : {i : Fin m // M i ≠ 0} → Wire n s := fun i => Classical.choose (hch i.val i.property)
  have hω : ∀ i, ch.wireVec (ω i) = M i.val := fun i => Classical.choose_spec (hch i.val i.property)
  let outSet (v : Wire n s) : Finset {i : Fin m // M i ≠ 0} := Finset.univ.filter fun i => ω i = v
  let argSet (v : Wire n s) : Finset (Bool × Fin s) :=
    Finset.univ.filter fun p : Bool × Fin s => ch.gateArg p.1 p.2 = v
  let deg (v : Wire n s) : ℕ := (outSet v).card + (argSet v).card
  obtain ⟨g, p, rep, hfan, hmult, hspec⟩ := exists_transpose_program ch ω
  let cT : Circuit (affineSignature (ZMod 2)) m n := ⟨p, fun j => rep (.input j)⟩
  have hcompT : cT.Computes (affineInterpretation (ZMod 2)) fun y => Mᵀ *ᵥ y :=
    computes_transpose_of_reverse_trace ch ω hω p rep hspec
  have hleT : xorChainComplexity Mᵀ ≤ p.multiaryGates.card :=
    xorChainComplexity_le_multiarySize (c := cT) hfan hcompT
  have hfibCard {α : Type} [Fintype α] (f : α → Wire n s) :
      (∑ v : Wire n s, (univ.filter fun a => f a = v).card) = Fintype.card α := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, smul_eq_mul, mul_one]
  have hsplit : (∑ v : Wire n s, (deg v - 1)) +
      (Finset.univ.filter fun v : Wire n s => 1 ≤ deg v).card = ∑ v : Wire n s, deg v := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
  have hsum_deg : ∑ v : Wire n s, deg v = nonzeroRowCount M + 2 * s := by
    simp only [deg, Finset.sum_add_distrib, outSet, argSet, hfibCard ω,
      hfibCard fun e : Bool × Fin s => ch.gateArg e.1 e.2, Fintype.card_subtype, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    rfl
  let G : Finset (Wire n s) := Finset.univ.image Wire.gate
  let I : Finset (Wire n s) :=
    (Finset.univ.filter fun j : Fin n => (fun i : Fin m => M i j) ≠ 0).image Wire.input
  have hG : G ⊆ Finset.univ.filter (fun v : Wire n s => 1 ≤ deg v) := fun v hv => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by_contra fun hlt => ?_⟩
    have h0 : deg (.gate k) = 0 := by omega
    exact not_minimal_of_unused ch rfl ω hω k
      (fun i hEq => by
        have hpos : 0 < (outSet (.gate k)).card := Finset.card_pos.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq⟩⟩
        dsimp only [deg] at h0
        omega)
      (fun side t hEq => by
        have hpos : 0 < (argSet (.gate k)).card := Finset.card_pos.mpr
          ⟨(side, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩⟩
        dsimp only [deg] at h0
        omega)
  have hI : I ⊆ Finset.univ.filter (fun v : Wire n s => 1 ≤ deg v) := fun v hv => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by_contra fun hlt => (Finset.mem_filter.mp hj).2 (funext fun i => ?_)⟩
    have h0 : deg (.input j) = 0 := by omega
    have hev := congrFun (hcompT (Pi.single i 1)) j
    simp only [Circuit.eval, Function.comp_apply, cT, Matrix.mulVec_single_one,
      Matrix.col_apply] at hev
    change Mᵀ j i = 0
    rw [← hev, hspec (Pi.single i 1) (.input j),
      Finset.card_eq_zero.mp (by dsimp only [deg] at h0; omega : (outSet (.input j)).card = 0),
      Finset.card_eq_zero.mp (by dsimp only [deg] at h0; omega : (argSet (.input j)).card = 0),
      Finset.sum_empty, Finset.sum_empty, add_zero]
  have hGI_card : s + nonzeroColCount M = (G ∪ I).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hb⟩ := Finset.mem_image.mp h2
        cases hb),
      Finset.card_image_of_injective _ (fun _ _ h => Wire.gate.inj h), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ (fun _ _ h => Wire.input.inj h)]
    rfl
  have hpos_ge : s + nonzeroColCount M ≤ (Finset.univ.filter fun v : Wire n s => 1 ≤ deg v).card :=
    hGI_card.trans_le (Finset.card_le_card (Finset.union_subset hG hI))
  omega

/-- **Exact transposition duality over `ZMod 2`:** for every `m × n` binary matrix `M`,
`xorChainComplexity M + nonzeroRowCount M = xorChainComplexity Mᵀ + nonzeroColCount M`. -/
theorem xorChainComplexity_add_nonzeroRowCount_eq_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    xorChainComplexity M + nonzeroRowCount M = xorChainComplexity Mᵀ + nonzeroColCount M := by
  have h1 := xorChainComplexity_transpose_le M; have h2 := xorChainComplexity_transpose_le Mᵀ
  rw [Matrix.transpose_transpose, nonzeroRowCount_transpose, nonzeroColCount_transpose] at h2
  omega
end Cslib.Circuits.Linear
