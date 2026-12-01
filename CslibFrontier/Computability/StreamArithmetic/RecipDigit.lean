/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.RecipProc
import CslibFrontier.Computability.StreamArithmetic.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The digits of a reciprocal

A windowed average, which reads its operands only near the place that is asked, and the digits of
a reciprocal from the stream `(α + β * e) / 2`.

## Main definitions

* `Cslib.StreamArithmetic.diffProc`: a digit from the residues at two places.
* `Cslib.StreamArithmetic.halfProc`: the windowed average.
* `Cslib.StreamArithmetic.recipProc`: the digits of a reciprocal.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

/-! ### Residues of prefixes -/

/-- The residue of a prefix from that of the shifted prefix. -/
@[expose] def unshift (K w : ℕ) : ℕ := (w + 6 + (12288 - 6 * (2 ^ min (K + 1) 11 % 2048))) % 2048

theorem unshift_cast (x : ℕ → Dig) (K : ℕ) : (unshift K (shiftPrefix x (K + 1) % 2048) : ℤ) =
    intPrefix (fun j => (x j).val) K % 2048 := by
  have h := shiftPrefix_cast x K
  have hp : ((2 : ℤ) ^ (K + 1)) % 2048 = ((2 ^ min (K + 1) 11 % 2048 : ℕ) : ℤ) := by
    push_cast
    rcases Nat.lt_or_ge (K + 1) 11 with hK | hK
    · rw [min_eq_left hK.le]
    · rw [min_eq_right hK]
      obtain ⟨n, hn⟩ : ∃ n, K + 1 = 11 + n := ⟨K + 1 - 11, by omega⟩
      rw [hn, pow_add]
      omega
  have hle : 6 * (2 ^ min (K + 1) 11 % 2048) ≤ 12288 := by omega
  rw [unshift]
  push_cast [Nat.cast_sub hle]
  push_cast at hp h
  rw [h]
  generalize (2 : ℤ) ^ (K + 1) = p at *
  generalize intPrefix (fun j => (x j).val) K = q at *
  rw [← hp]
  omega

section Budget

variable {α : Type} {enc : α ↪ List Bool} {S K w : α → ℕ}

theorem budget_unshift (hK : ComputableInSpace K enc encNat S)
    (hw : ComputableInSpace w enc encNat S) :
    ComputableInSpace (fun x => unshift (K x) (w x)) enc encNat S := by
  have hm := budget_natMin (budget_natAdd hK (budget_const 1)) (budget_const 11)
  have hp := budget_twoPow hm (.of_le_linear 0 11 fun x => by simp)
  exact budget_natMod (budget_natAdd (budget_natAdd hw (budget_const 6))
    (budget_natSub (budget_const 12288) (budget_natMul (budget_const 6)
      (budget_natMod hp (budget_const 2048))))) (budget_const 2048)

end Budget

/-! ### A digit from two residues -/

section Diff

variable {Par Q : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool} {encB : Dig ↪ List Bool}

/-- **The digit at a place** from the residues modulo `16` there and at the preceding place. The
place is a function of the parameters, and `pred` goes to the preceding place. -/
noncomputable def diffProc (place : Par → ℕ) (pred : Par → Par)
    (hplace : ComputableInSpace place encP encNat fun x => (encP x).length)
    (hpred : ComputableInSpace pred encP encP fun x => (encP x).length)
    (p p' : Proc encP encQ encB encNat) (noop : Q) : Proc encP encQ encB encB :=
  p.seq ((p'.comap (encP' := encPair encP encNat) (fun x => pred x.1)
    (budget_comp_linear hpred (fst _ _))).map
    (fun ((p, current), previous) =>
      toDig (decodeDiffResidue 4 (current % 16 : ℕ) (previous % 16 : ℕ) (place p))) (by
      have ht := budget_comp_linear hplace (fst (encPair encP encNat) encNat).fst'
      have hr := budget_prod
        (budget_finMod (w := 16) (by norm_num) (fst (encPair encP encNat) encNat).snd')
        (budget_finMod (w := 16) (by norm_num) (snd (encPair encP encNat) encNat))
      refine (budget_ite (budget_natIsZero ht)
        (budget_finite (encC := encB) (fun q : Fin 16 × Fin 16 =>
          toDig (decodeDiffResidue 4 (q.1.val : ℕ) (q.2.val : ℕ) 0)) hr)
        (budget_finite (encC := encB) (fun q : Fin 16 × Fin 16 =>
          toDig (decodeDiffResidue 4 (q.1.val : ℕ) (q.2.val : ℕ) 1)) hr)).of_enc_eq fun x => ?_
      obtain ⟨⟨t, r⟩, r'⟩ := x
      dsimp only
      rcases place t with _ | t <;> simp [decodeDiffResidue])) noop

theorem run_diffProc {place : Par → ℕ} {pred : Par → Par}
    {hplace : ComputableInSpace place encP encNat fun x => (encP x).length}
    {hpred : ComputableInSpace pred encP encP fun x => (encP x).length}
    {p p' : Proc encP encQ encB encNat} {noop : Q} {σ : Type}
    {oracle : Q → σ → Dig × σ} {s : σ} (hn : (oracle noop s).2 = s) {N : ℕ → ℤ} {z : ℝ}
    (hz : |z| ≤ 1) (hN : IsScaledApprox z N) (x : Par) {r r' : ℕ}
    (hp : (p.script x).run oracle s = (r, s)) (hr : (r : ℤ) = N (place x) % 16)
    (hp' : (p'.script (pred x)).run oracle s = (r', s)) (hr' : (r' : ℤ) = N (place x - 1) % 16) :
    ((diffProc place pred hplace hpred p p' noop).script x).run oracle s =
      (toDig (diffDigit N (place x)), s) := by
  rw [diffProc, Proc.script_seq, Proc.run_seqScript _ _ hp hn, Proc.script_map,
    Script.run_bind, Script.run_ret, Proc.script_comap, hp']
  refine Prod.ext (congrArg toDig ?_) rfl
  rw [← decodeDiffResidue_eq_diffDigit (q := 4) le_rfl hz hN (place x)]
  push_cast
  rw [hr, hr']
  simp

/-- The frame of a digit is a residue frame, the step between residues, or a residue frame
with the first residue retained. -/
theorem saves_diffProc_cases {place : Par → ℕ} {pred : Par → Par}
    {hplace : ComputableInSpace place encP encNat fun x => (encP x).length}
    {hpred : ComputableInSpace pred encP encP fun x => (encP x).length}
    {p p' : Proc encP encQ encB encNat} {noop q : Q} {x : Par}
    {z : (diffProc place pred hplace hpred p p' noop).Z}
    (h : (diffProc place pred hplace hpred p p' noop).Saves x z q) :
    (∃ z', p.Saves x z' q ∧ ((diffProc place pred hplace hpred p p' noop).enc z).length =
      (p.enc z').length + 1) ∨
    ∃ r, p.Res x r ∧
      ((q = noop ∧ ((diffProc place pred hplace hpred p p' noop).enc z).length =
        2 * (encNat r).length + 2) ∨
      ∃ z', p'.Saves (pred x) z' q ∧ ((diffProc place pred hplace hpred p p' noop).enc z).length =
        2 * (encNat r).length + (p'.enc z').length + 3) := by
  unfold diffProc at h ⊢
  exact Proc.saves_seq h

/-- A frame that is saved for a digit is one for a residue, with the first residue if it is for the
second one. -/
theorem saves_diffProc {place : Par → ℕ} {pred : Par → Par}
    {hplace : ComputableInSpace place encP encNat fun x => (encP x).length}
    {hpred : ComputableInSpace pred encP encP fun x => (encP x).length}
    {p p' : Proc encP encQ encB encNat} {noop q : Q} {x : Par}
    {z : (diffProc place pred hplace hpred p p' noop).Z}
    (h : (diffProc place pred hplace hpred p p' noop).Saves x z q) (hq : q ≠ noop) :
    (∃ z', p.Saves x z' q ∧ ((diffProc place pred hplace hpred p p' noop).enc z).length =
      (p.enc z').length + 1) ∨
    ∃ r z', p.Res x r ∧ p'.Saves (pred x) z' q ∧
      ((diffProc place pred hplace hpred p p' noop).enc z).length =
        2 * (encNat r).length + (p'.enc z').length + 3 := by
  rcases saves_diffProc_cases h with h | ⟨r, hr, hmid | ⟨z', hz, hlen⟩⟩
  · exact .inl h
  · exact (hq hmid.1).elim
  · exact .inr ⟨r, z', hr, hz, hlen⟩

end Diff

/-! ### The windowed average -/

section Half

variable {encQ : Option (Fin 2 × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : Fin 2 × ℕ => some q) (encPair (encFinite (Fin 2)) encNat) encQ
    fun q => (encPair (encFinite (Fin 2)) encNat q).length)

theorem some_space : ComputableInSpace (fun j : ℕ => some j) encNat (encOption encNat)
    fun j => (encNat j).length :=
  budget_optionSome (budget_id (.refl _))

include hQ in
theorem askOf_space (i : Fin 2) : ComputableInSpace
    (fun x : ℕ × Option ℕ => x.2.map fun j => (i, j)) (encPair encNat (encOption encNat)) encQ
      fun x => (encPair encNat (encOption encNat) x).length := by
  have h := optionElimSnd (encP := encNat) (encA := encNat) (encE := encQ)
    (f := fun _ => none) (g := fun q : ℕ × ℕ => some (i, q.2)) (budget_const none)
    (budget_comp_linear hQ (budget_prod (budget_const (encB := encFinite (Fin 2)) i) (snd _ _)))
  refine h.of_enc_eq fun x => ?_
  obtain ⟨a, _ | j⟩ := x <;> rfl

/-- The residue of the prefix of an operand, through four places more. -/
noncomputable def operandRes (i : Fin 2) : Proc encNat encQ encB encNat :=
  ((scanProc encB some_space).mapAsk (fun x => x.2.map fun j => (i, j)) (askOf_space hQ i)).comap
    (fun s => s + 4) (budget_natAdd (budget_id (.refl _)) (budget_const 4))

/-- The residue of the average. -/
noncomputable def halfRes : Proc encNat encQ encB encNat :=
  (operandRes encB hQ 0).seq (((operandRes encB hQ 1).comap (encP' := encPair encNat encNat)
    (fun x => x.1) (fst _ _)).map
    (fun ((place, first), second) =>
      (unshift (place + 4) first + unshift (place + 4) second) % 512 / 32)
    (by
      have hs := budget_natAdd (fst (encPair encNat encNat) encNat).fst' (budget_const 4)
      exact budget_natDiv (budget_natMod (budget_natAdd
        (budget_unshift hs (fst _ _).snd') (budget_unshift hs (snd _ _))) (budget_const 512))
        (budget_const 32))) none

/-- **The procedure of a windowed average.** -/
noncomputable def halfProc : Proc encNat encQ encB encB :=
  diffProc (fun t => t) (fun t => t - 1) (budget_id (.refl _))
    (budget_natSub (budget_id (.refl _)) (budget_const 1)) (halfRes encB hQ) (halfRes encB hQ) none

variable {σ : Type} {oracle : Option (Fin 2 × ℕ) → σ → Dig × σ} {s : σ} {x : Fin 2 → ℕ → Dig}
  (hx : ∀ i j, oracle (some (i, j)) s = (x i j, s)) (hn : (oracle none s).2 = s)
include hx hn

theorem run_operandRes (i : Fin 2) (t : ℕ) : ((operandRes encB hQ i).script t).run oracle s =
    (shiftPrefix (x i) (t + 4 + 1) % 2048, s) := by
  have h := run_scanProc (oracle := fun q s' => oracle (q.map fun j => (i, j)) s') (s := s)
    (x := x i) encB some_space (fun j => hx i j) hn (t + 4)
  rw [← h]
  exact Proc.run_mapAsk (fun q : Option ℕ => q.map fun j => (i, j)) _ (fun q s => rfl) s

theorem run_halfRes (t : ℕ) : ∃ r : ℕ, ((halfRes encB hQ).script t).run oracle s = (r, s) ∧
    (r : ℤ) = pairAvgApprox (fun j => (x 0 j).val) (fun j => (x 1 j).val) t % 16 := by
  refine ⟨(unshift (t + 4) (shiftPrefix (x 0) (t + 4 + 1) % 2048) +
    unshift (t + 4) (shiftPrefix (x 1) (t + 4 + 1) % 2048)) % 512 / 32, ?_, ?_⟩
  · rw [halfRes, Proc.script_seq, Proc.run_seqScript _ _ (run_operandRes encB hQ hx hn 0 t) hn,
      Proc.script_map, Script.run_bind,
        Script.run_ret, Proc.script_comap, run_operandRes encB hQ hx hn 1 t]
  · have h₀ := unshift_cast (x 0) (t + 4)
    have h₁ := unshift_cast (x 1) (t + 4)
    rw [pairAvgApprox]
    push_cast
    rw [h₀, h₁]
    omega

/-- **The windowed average** has the digits of the average. -/
theorem run_halfProc (t : ℕ) (hv : |((streamVal fun j => (x 0 j).val) +
      streamVal fun j => (x 1 j).val) / 2| ≤ 1) :
    ((halfProc encB hQ).script t).run oracle s = (toDig (diffDigit
      (pairAvgApprox (fun j => (x 0 j).val) fun j => (x 1 j).val) t), s) := by
  obtain ⟨r, hr, hr'⟩ := run_halfRes encB hQ hx hn t
  obtain ⟨r₁, hr₁, hr₁'⟩ := run_halfRes encB hQ hx hn (t - 1)
  exact run_diffProc hn hv (pairAvgApprox_isScaledApprox (isSignedStream_val _)
    (isSignedStream_val _)) t hr hr' hr₁ hr₁'

omit hx hn in
/-- The frames of a windowed average are short, and the places that it asks are near its place. -/
theorem length_halfProc_le {t : ℕ} {z : (halfProc encB hQ).Z} {i : Fin 2} {j : ℕ}
    (h : (halfProc encB hQ).Saves t z (some (i, j))) :
    ((halfProc encB hQ).enc z).length ≤ 200 ∧ j ≤ t + 4 ∧ t ≤ j + 7 := by
  have hop {i' : Fin 2} {t : ℕ} {z : (operandRes encB hQ i').Z}
      (h : (operandRes encB hQ i').Saves t z (some (i, j))) :
      ((operandRes encB hQ i').enc z).length ≤ 80 ∧ j ≤ t + 4 ∧ t ≤ j + 6 := by
    obtain ⟨q, hq, hq'⟩ : ∃ q, (scanProc encB some_space).Saves (t + 4) z q ∧
      some (i, j) = q.map fun j => (i', j) := h
    rcases q with _ | q
    · simp at hq'
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨-, rfl⟩ := hq'
      obtain ⟨h₁, h₂, h₃⟩ := length_scanProc_le encB some_space hq
      exact ⟨h₁, h₂, by omega⟩
  have hres {t : ℕ} {z : (halfRes encB hQ).Z}
      (h : (halfRes encB hQ).Saves t z (some (i, j))) :
      ((halfRes encB hQ).enc z).length ≤ 140 ∧ j ≤ t + 4 ∧ t ≤ j + 6 := by
    have henc₁ : ∀ z : (operandRes encB hQ 0).Z, (encSum (operandRes encB hQ 0).enc (encPair encNat
        (encOption (operandRes encB hQ 1).enc)) (Sum.inl z)).length =
          ((operandRes encB hQ 0).enc z).length + 1 := fun z => by
      rw [encSum_inl, List.length_cons]
    have henc₂ : ∀ (r : ℕ) (z : (operandRes encB hQ 1).Z), (encSum (operandRes encB hQ 0).enc
        (encPair encNat (encOption (operandRes encB hQ 1).enc)) (Sum.inr (r, some z))).length =
          2 * (encNat r).length + ((operandRes encB hQ 1).enc z).length + 3 := fun r z => by
      rw [encSum_inr, List.length_cons, length_encPair, encOption_some, List.length_cons]
      dsimp only
      omega
    rcases z with z | ⟨r, o⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hop (i' := 0) (z := z) h
      exact ⟨(henc₁ z).le.trans (by omega), h₂, h₃⟩
    · obtain ⟨hr, ⟨-, h⟩ | ⟨z, hz, h⟩⟩ := h
      · exact absurd h (by simp)
      · obtain rfl : o = some z := hz
        obtain ⟨h₁, h₂, h₃⟩ := hop (i' := 1) (z := z) h
        have hr' : r < 2048 := res_scanProc encB some_space (K := t + 4) hr
        have hl : (encNat r).length ≤ 11 := by
          rw [length_encNat_eq_size]
          exact Nat.size_le.2 (by simpa using hr')
        exact ⟨(henc₂ r z).le.trans (by omega), h₂, h₃⟩
  rcases saves_diffProc h (by simp) with ⟨z', h, hz⟩ | ⟨r, z', hr, h, hz⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hres h
    exact ⟨hz.le.trans (by omega), h₂, by omega⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hres h
    have hl : (encNat r).length ≤ 4 := by
      obtain ⟨r₀, -, r₁, -, rfl⟩ := hr
      rw [length_encNat_eq_size]
      refine Nat.size_le.2 ?_
      dsimp only
      omega
    exact ⟨hz.le.trans (by omega), by omega, by omega⟩

end Half

/-! ### The reciprocal -/

section Recip

variable {encQ : Option (Bool × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : Bool × ℕ => some q) (encPair encBool encNat) encQ
    fun q => (encPair encBool encNat q).length)

include hQ in
theorem askBit_space (b : Bool) : ComputableInSpace
    (fun x : ℕ × Option ℕ => x.2.map fun j => (b, j)) (encPair encNat (encOption encNat)) encQ
      fun x => (encPair encNat (encOption encNat) x).length := by
  have h := optionElimSnd (encP := encNat) (encA := encNat) (encE := encQ)
    (f := fun _ => none) (g := fun q : ℕ × ℕ => some (b, q.2)) (budget_const none)
    (budget_comp_linear hQ (budget_prod (budget_const (encB := encBool) b) (snd _ _)))
  refine h.of_enc_eq fun x => ?_
  obtain ⟨a, _ | j⟩ := x <;> rfl

/-- The residue of the approximation of the reciprocal at the place `s`. The requests of a digit of
the stream `(α + β * e) / 2` of the place `s` carry the bit `b`. -/
noncomputable def recipRes (b : Bool) : Proc encNat encQ encB encNat :=
  (((scanProc encB some_space).mapAsk (fun x => x.2.map fun j => (b, j)) (askBit_space hQ b)).comap
    (fun s => s + 8) (budget_natAdd (budget_id (.refl _)) (budget_const 8))).map
    (fun x => unshift (x.1 + 8) x.2 / 128)
    (budget_natDiv (budget_unshift (budget_natAdd (fst _ _) (budget_const 8)) (snd _ _))
      (budget_const 128))

/-- **The procedure of a digit of a reciprocal.** The requests carry a bit, which says whether the
stream `(α + β * e) / 2` is that of the place of the digit or of the preceding one. -/
noncomputable def recipProc : Proc encNat encQ encB encB :=
  diffProc (fun t => t) (fun t => t - 1) (budget_id (.refl _))
    (budget_natSub (budget_id (.refl _)) (budget_const 1)) (recipRes encB hQ false)
    (recipRes encB hQ true) none

variable {σ : Type} {oracle : Option (Bool × ℕ) → σ → Dig × σ} {s : σ} {x : ℕ → Dig}

theorem run_recipRes {b : Bool} {t : ℕ} {y : ℕ → Dig}
    (hy : ∀ j, oracle (some (b, j)) s = (y j, s)) (hn : (oracle none s).2 = s)
    (hyx : (fun j => (y j).val) = recipHalfStream (fun j => (x j).val) t)
    (hmem : (streamVal fun j => (x j).val) ∈ Set.Icc (1 / 4 : ℝ) 1) :
    ∃ r : ℕ, ((recipRes encB hQ b).script t).run oracle s = (r, s) ∧
      (r : ℤ) = recip64Approx (fun j => (x j).val) t % 16 := by
  refine ⟨unshift (t + 8) (shiftPrefix y (t + 8 + 1) % 2048) / 128, ?_, ?_⟩
  · have h := run_scanProc (oracle := fun q s' => oracle (q.map fun j => (b, j)) s') (s := s)
      (x := y) encB some_space hy hn (t + 8)
    rw [recipRes, Proc.script_map, Script.run_bind, Script.run_ret, Proc.script_comap]
    have h' : (((scanProc encB some_space).mapAsk (fun x : ℕ × Option ℕ => x.2.map fun j => (b, j))
        (askBit_space hQ b)).script (t + 8)).run oracle s =
          (shiftPrefix y (t + 8 + 1) % 2048, s) := by
      rw [← h]
      exact Proc.run_mapAsk (fun q : Option ℕ => q.map fun j => (b, j)) _ (fun q s => rfl) s
    rw [h']
  · rw [recip64Approx_emod_sixteen (isSignedStream_val x) hmem t, ← hyx]
    push_cast
    rw [unshift_cast]

/-- **The digits of a reciprocal**: those of a stream with the value `1 / (64 * x)`. -/
theorem run_recipProc {y y' : ℕ → Dig} (hy : ∀ j, oracle (some (false, j)) s = (y j, s))
    (hy' : ∀ j, oracle (some (true, j)) s = (y' j, s)) (hn : (oracle none s).2 = s) (t : ℕ)
    (hyx : (fun j => (y j).val) = recipHalfStream (fun j => (x j).val) t)
    (hyx' : (fun j => (y' j).val) = recipHalfStream (fun j => (x j).val) (t - 1))
    (hmem : (streamVal fun j => (x j).val) ∈ Set.Icc (1 / 4 : ℝ) 1) :
    ((recipProc encB hQ).script t).run oracle s =
      (toDig (recip64Stream (fun j => (x j).val) t), s) := by
  obtain ⟨r, hr, hr'⟩ := run_recipRes encB hQ hy hn hyx hmem
  obtain ⟨r₁, hr₁, hr₁'⟩ := run_recipRes encB hQ hy' hn hyx' hmem
  refine run_diffProc hn ?_ (recip64Approx_isScaledApprox (isSignedStream_val x) hmem) t hr hr' hr₁
    hr₁'
  obtain ⟨hlo, hhi⟩ := hmem
  rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
  linarith

/-- The frames of a reciprocal are short, and the places that it asks are near its place. -/
theorem length_recipProc_le {t : ℕ} {z : (recipProc encB hQ).Z} {b : Bool} {j : ℕ}
    (h : (recipProc encB hQ).Saves t z (some (b, j))) :
    ((recipProc encB hQ).enc z).length ≤ 120 ∧ j ≤ t + 8 ∧ t ≤ j + 3 := by
  have hres {b' : Bool} {t : ℕ} {z : (recipRes encB hQ b').Z}
      (h : (recipRes encB hQ b').Saves t z (some (b, j))) :
      ((recipRes encB hQ b').enc z).length ≤ 80 ∧ j ≤ t + 8 ∧ t ≤ j + 2 := by
    obtain ⟨q, hq, hq'⟩ : ∃ q, (scanProc encB some_space).Saves (t + 8) z q ∧
      some (b, j) = q.map fun j => (b', j) := h
    rcases q with _ | q
    · simp at hq'
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨-, rfl⟩ := hq'
      obtain ⟨h₁, h₂, h₃⟩ := length_scanProc_le encB some_space hq
      exact ⟨h₁, h₂, by omega⟩
  rcases saves_diffProc h (by simp) with ⟨z', h, hz⟩ | ⟨r, z', hr, h, hz⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hres h
    exact ⟨hz.le.trans (by omega), h₂, by omega⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hres h
    have hl : (encNat r).length ≤ 4 := by
      obtain ⟨w, -, rfl⟩ := hr
      rw [length_encNat_eq_size]
      refine Nat.size_le.2 ?_
      have : unshift (t + 8) w < 2048 := Nat.mod_lt _ (by norm_num)
      dsimp only
      omega
    exact ⟨hz.le.trans (by omega), by omega, by omega⟩

end Recip

end Cslib.StreamArithmetic
