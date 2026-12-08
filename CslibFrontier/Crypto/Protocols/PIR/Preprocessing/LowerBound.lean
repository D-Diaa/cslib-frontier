/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Convex.Jensen

/-!
# The Corrigan-Gibbs–Kogan Lower Bound for Preprocessing PIR

For a client-preprocessing single-server PIR scheme
(`Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme`, following [ZhouParkZhengShi2024]) on databases
`x : ι → Bool` with `n = |ι|`, whose client keeps a hint of `S = log₂ |H|` bits and whose server
probes at most `T` database positions non-adaptively per online query, single-query privacy forces
`S * (T + 1) + T ≥ ∑ i, (1 - h₂(δᵢ))`, where `δᵢ` is the single-query error probability at index
`i` and `h₂(e) = Real.binEntropy e / Real.log 2` is the binary entropy in bits
[CorriganGibbsKogan2020] (see also [BeimelIshaiMalkin2000] for earlier preprocessing lower bounds).
For perfectly correct schemes this gives `n ≤ S * (T + 1) + T`, so `S * T = Ω(n)`.

The proof is elementary and has no slack. Let `X` be a uniform database and `H` the hint. For a
uniformly random ordering `σ` of `ι`, the chain rule gives
`∑ i, (1 - H(Xᵢ | H, X_{<σ i})) ≤ n - H(X | H) ≤ S` for every `σ`. If the query for index `i`
probes a set `P ∌ i`, then with probability `1 / (|P| + 1) ≥ 1 / (T + 1)` over `σ` every probed
position precedes `i`; on that event, conditioning reduces entropy and Fano's inequality bounds
`H(Xᵢ | H, X_{<σ i})` by `h₂` of the decoding error. Averaging, applying Jensen's inequality to
`h₂`, and using single-query privacy to bound `∑ i, Pr[i ∈ probes] = E_sim |probes| ≤ T` yields the
bound.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Preprocessing.NonAdaptiveProbing`: a bound `T` on the database
  positions probed by the server per query.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.singleQueryErrorProb`: the error probability of a
  single online query on a uniformly random database.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.IsSingleQueryPrivateWith`: the first query message is
  distributed as a fixed simulator, for every database and index.

## Main results

* `Cslib.Crypto.Protocols.PIR.Preprocessing.singleQueryErrorProb_eq_zero_of_isCorrect`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.isSingleQueryPrivateWith_of_isPerfectlyPrivateWith`:
  perfect correctness and adaptive privacy specialize to the single-query notions.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound_avg`:
  `∑ i, (1 - h₂(δᵢ)) ≤ log₂ |H| * (T + 1) + T`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound`:
  `n * (1 - h₂(δ)) ≤ log₂ |H| * (T + 1) + T` for errors at most `δ ≤ 1 / 2`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound_perfect_logb`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound_perfect`:
  `n ≤ S * (T + 1) + T` for perfectly correct schemes (real `logb 2 |H|` and integer
  `Nat.clog 2 |H|`).
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_ST_lowerBound`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_max_lowerBound`:
  `n ≤ 3 * S * T` (for `1 ≤ S`, `1 ≤ T`) and `n + 1 ≤ (max S T + 1) ^ 2`.

## References

* [H. Corrigan-Gibbs and D. Kogan, *Private Information Retrieval with Sublinear Online
  Time*][CorriganGibbsKogan2020].
* [A. Beimel, Y. Ishai, and T. Malkin, *Reducing the Servers Computation in Private Information
  Retrieval: PIR with Preprocessing*][BeimelIshaiMalkin2000].
* [M. Zhou, A. Park, W. Zheng, and E. Shi, *Piano: Extremely Simple, Single-Server PIR with
  Sublinear Server Computation*][ZhouParkZhengShi2024].
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing

open Finset Cslib Cslib.Probability.PMF

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restriction of a database to the coordinates in `s`, padded with `false`. -/
private def restrictTo (s : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun j => if j ∈ s then x j else false

/-- The coordinates strictly before `i` in the ordering `σ`. -/
private def before (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Finset ι :=
  univ.filter fun j => σ j < σ i

/-- The conditional entropy of the bit `x i` given the restriction of `x` to `s`, under `μ`. -/
private noncomputable def condBit (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) : ℝ :=
  conditionalEntropy (μ.map fun x => (restrictTo s x, x i))

omit [Fintype ι] in
private theorem restrictTo_restrictTo {s t : Finset ι} (hst : s ⊆ t) (x : ι → Bool) :
    restrictTo s (restrictTo t x) = restrictTo s x := by
  funext j
  by_cases hj : j ∈ s
  · simp [restrictTo, hj, hst hj]
  · simp [restrictTo, hj]

private theorem entropy_restrictTo_insert_le (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) :
    entropy (μ.map (restrictTo (insert i s))) ≤
      entropy (μ.map (restrictTo s)) + condBit μ s i := by
  have hmap : μ.map (restrictTo (insert i s)) =
      (μ.map fun x => (restrictTo s x, x i)).map (fun p => Function.update p.1 i p.2) := by
    rw [PMF.map_comp]
    congr 1
    funext x j
    by_cases hji : j = i
    · subst hji
      simp [restrictTo]
    · simp [restrictTo, Function.update, hji]
  have h1 := entropy_map_le (μ.map fun x => (restrictTo s x, x i))
    (fun p => Function.update p.1 i p.2)
  have h2 : entropy (μ.map fun x => (restrictTo s x, x i)) =
      entropy (μ.map (restrictTo s)) + condBit μ s i := by
    simp only [condBit, conditionalEntropy, PMF.map_comp, Function.comp_def]
    ring
  rw [hmap]
  linarith

/-- Chain-rule subadditivity along the ordering `σ`: `H(X) ≤ ∑ i, H(Xᵢ | X_{before σ i})`. -/
private theorem entropy_le_sum_condBit (μ : PMF (ι → Bool)) (σ : ι ≃ Fin (Fintype.card ι)) :
    entropy μ ≤ ∑ i, condBit μ (before σ i) i := by
  have key : ∀ k ≤ Fintype.card ι,
      entropy (μ.map (restrictTo (univ.filter fun j => (σ j : ℕ) < k))) ≤
        ∑ i ∈ univ.filter (fun j => (σ j : ℕ) < k), condBit μ (before σ i) i := by
    intro k
    induction k with
    | zero =>
      intro _
      have hconst : restrictTo (univ.filter fun j => (σ j : ℕ) < 0) =
          Function.const (ι → Bool) (fun _ => false) := by
        funext x j
        simp [restrictTo]
      rw [hconst, PMF.map_const]
      simp
    | succ k ih =>
      intro hk
      set s := univ.filter fun j => (σ j : ℕ) < k
      set i := σ.symm ⟨k, hk⟩
      have hσi : (σ i : ℕ) = k := by simp [i]
      have hbefore : before σ i = s := by
        ext j
        simp [before, s, Fin.lt_def, hσi]
      have hfilter : univ.filter (fun j => (σ j : ℕ) < k + 1) = insert i s := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, s]
        constructor
        · intro hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact Or.inr hj
          · exact Or.inl (σ.injective (Fin.ext (hj.trans hσi.symm)))
        · rintro (rfl | hj) <;> omega
      rw [hfilter, sum_insert (by simp [s, hσi]), hbefore]
      linarith [entropy_restrictTo_insert_le μ s i, ih (by omega)]
  have h := key _ le_rfl
  have hfull : univ.filter (fun j => (σ j : ℕ) < Fintype.card ι) = univ := by
    ext j
    simp
  have hid : restrictTo (univ : Finset ι) = id := by
    funext x j
    simp [restrictTo]
  rwa [hfull, hid, PMF.map_id] at h

omit [Fintype ι] in
private theorem swap_mem_of_mem {S : Finset ι} {i j k : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hk : k ∈ S) : Equiv.swap i j k ∈ S := by
  rcases eq_or_ne k i with rfl | hki
  · simpa using hj
  rcases eq_or_ne k j with rfl | hkj
  · simpa using hi
  · rwa [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Among the orderings of `ι`, at least a `1 / (|P| + 1)` fraction place every element of `P`
before `i ∉ P`. -/
private theorem card_le_mul_card_good (P : Finset ι) (i : ι) (hi : i ∉ P) :
    Fintype.card (ι ≃ Fin (Fintype.card ι)) ≤
      (P.card + 1) * (univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => P ⊆ before σ i).card := by
  set S := insert i P
  have hiS : i ∈ S := mem_insert_self i P
  have hSne : ∀ σ : ι ≃ Fin (Fintype.card ι), (S.image σ).Nonempty := fun _ => by simp [S]
  let f : (ι ≃ Fin (Fintype.card ι)) → ι := fun σ => σ.symm ((S.image σ).max' (hSne σ))
  have hfS : ∀ σ, f σ ∈ S := fun σ => by
    obtain ⟨k, hk, hkm⟩ := mem_image.mp ((S.image σ).max'_mem (hSne σ))
    simpa only [f, ← hkm, Equiv.symm_apply_apply] using hk
  have hfswap : ∀ σ : ι ≃ Fin (Fintype.card ι), ∀ j ∈ S,
      f ((Equiv.swap i j).trans σ) = Equiv.swap i j (f σ) := by
    intro σ j hj
    have himg : S.image ((Equiv.swap i j).trans σ) = S.image σ := by
      ext m
      simp only [mem_image, Equiv.trans_apply]
      exact ⟨fun ⟨k, hk, hm⟩ => ⟨Equiv.swap i j k, swap_mem_of_mem hiS hj hk, hm⟩,
        fun ⟨k, hk, hm⟩ => ⟨Equiv.swap i j k, swap_mem_of_mem hiS hj hk, by simpa using hm⟩⟩
    have hmax : (S.image ((Equiv.swap i j).trans σ)).max' (hSne _) =
        (S.image σ).max' (hSne σ) := by simp only [himg]
    simp only [f, hmax, Equiv.symm_trans_apply, Equiv.symm_swap]
  have hfiber : ∀ j ∈ S, (univ.filter fun σ => f σ = j).card =
      (univ.filter fun σ => f σ = i).card := fun j hj =>
    Finset.card_nbij' (fun σ => (Equiv.swap i j).trans σ) (fun σ => (Equiv.swap i j).trans σ)
      (fun σ hσ => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        rw [hfswap σ j hj, hσ, Equiv.swap_apply_right])
      (fun σ hσ => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        rw [hfswap σ j hj, hσ, Equiv.swap_apply_left])
      (fun σ _ => by
        ext k
        simp)
      (fun σ _ => by
        ext k
        simp)
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (ι ≃ Fin (Fintype.card ι))))
    (t := S) (f := f) (fun σ _ => hfS σ)
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, card_insert_of_notMem hi] at hsum
  rw [← card_univ, hsum]
  refine Nat.mul_le_mul_left _ (card_le_card fun σ hσ => ?_)
  simp only [mem_filter, mem_univ, true_and] at hσ ⊢
  intro k hk
  simp only [before, mem_filter, mem_univ, true_and]
  have hle : σ k ≤ σ (f σ) := by
    simpa only [f, Equiv.apply_symm_apply] using
      (S.image σ).le_max' _ (mem_image_of_mem σ (mem_insert_of_mem hk))
  rw [hσ] at hle
  exact lt_of_le_of_ne hle fun h => hi (σ.injective h ▸ hk)

/-- Binary entropy in bits. -/
private noncomputable def h2 (e : ℝ) : ℝ := Real.binEntropy e / Real.log 2

private theorem h2_nonneg {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : 0 ≤ h2 e :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg one_le_two)

private theorem h2_le_one (e : ℝ) : h2 e ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).2 Real.binEntropy_le_log_two

/-- The probability under `μ` that the decoder `φ.1` misreads the bit `x i`. -/
private noncomputable def errProb (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : ℝ :=
  (μ.toOuterMeasure {x | φ.1 x ≠ x i}).toReal

omit [Fintype ι] [DecidableEq ι] in
private theorem errProb_nonneg (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : 0 ≤ errProb μ φ i :=
  ENNReal.toReal_nonneg

omit [Fintype ι] [DecidableEq ι] in
private theorem errProb_le_one (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : errProb μ φ i ≤ 1 := by
  simpa [errProb] using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one μ _)

private theorem condBit_le_one (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) :
    condBit μ s i ≤ 1 :=
  conditionalEntropy_bool_le_one _

/-- Conditioning on more coordinates and Fano's inequality: if every coordinate probed by the
decoder `φ.1` lies in `B`, then `H(Xᵢ | X_B) ≤ h₂(Pr[φ.1 X ≠ Xᵢ])`. -/
private theorem condBit_le_h2 (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) {B : Finset ι} (hPB : φ.2 ⊆ B)
    (hdep : ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    condBit μ B i ≤ h2 (errProb μ φ i) := by
  have h1 : condBit μ B i ≤ condBit μ φ.2 i := by
    have := conditionalEntropy_map_fst_ge (μ.map fun x => (restrictTo B x, x i))
      (restrictTo φ.2)
    rw [PMF.map_comp] at this
    simpa only [condBit, Function.comp_def, restrictTo_restrictTo hPB] using this
  have h2' := conditionalEntropy_map_le_binEntropy_add_mul_logb μ (fun x => x i)
    (restrictTo φ.2) φ.1
  have hset : {ω | φ.1 (restrictTo φ.2 ω) ≠ ω i} = {x | φ.1 x ≠ x i} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hdep (restrictTo φ.2 ω) ω (fun j hj => by simp [restrictTo, hj])]
  rw [hset] at h2'
  have hlog : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by norm_num
  rw [hlog, mul_zero, add_zero] at h2'
  exact h1.trans h2'

/-- The per-hint core inequality: averaging over a uniformly random ordering `σ` of `ι`, the
information `1 - H(Xᵢ | X_{before σ i})` is at least `1 / (T + 1)` times the decoding advantage
`1 - h₂(err)` of a decoder probing at most `T` coordinates other than `i`. -/
private theorem perHint_bound (μ : PMF (ι → Bool)) (ν : PMF (((ι → Bool) → Bool) × Finset ι))
    (T : ℕ) (i : ι)
    (hν : ∀ φ ∈ ν.support, φ.2.card ≤ T ∧
      ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    ∑ φ, (ν φ).toReal * ((1 - h2 (errProb μ φ i)) - if i ∈ φ.2 then 1 else 0) ≤
      ((T : ℝ) + 1) * ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit μ (before σ i) i)) /
        Fintype.card (ι ≃ Fin (Fintype.card ι))) := by
  set N := Fintype.card (ι ≃ Fin (Fintype.card ι)) with hN_def
  set Sc := ∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit μ (before σ i) i)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩
  have hS0 : 0 ≤ Sc := sum_nonneg fun σ _ => sub_nonneg.mpr (condBit_le_one _ _ _)
  have hR0 : 0 ≤ ((T : ℝ) + 1) * (Sc / N) := by positivity
  calc _ ≤ ∑ φ, (ν φ).toReal * (((T : ℝ) + 1) * (Sc / N)) := by
        refine sum_le_sum fun φ _ => ?_
        by_cases hφ : ν φ = 0
        · simp [hφ]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        obtain ⟨hcard, hdep⟩ := hν φ ((PMF.mem_support_iff _ _).mpr hφ)
        set e := errProb μ φ i
        have hh0 : 0 ≤ h2 e := h2_nonneg (errProb_nonneg _ _ _) (errProb_le_one _ _ _)
        have hh1 : h2 e ≤ 1 := h2_le_one e
        by_cases hiφ : i ∈ φ.2
        · simp only [hiφ, ite_true]
          linarith
        · simp only [hiφ, ite_false, sub_zero]
          set G := univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => φ.2 ⊆ before σ i
          have hsumG : (G.card : ℝ) * (1 - h2 e) ≤ Sc :=
            calc (G.card : ℝ) * (1 - h2 e) = ∑ _σ ∈ G, (1 - h2 e) := by
                  rw [sum_const, nsmul_eq_mul]
              _ ≤ ∑ σ ∈ G, (1 - condBit μ (before σ i) i) := sum_le_sum fun σ hσ => by
                  linarith [condBit_le_h2 μ φ i (mem_filter.mp hσ).2 hdep]
              _ ≤ Sc := sum_le_sum_of_subset_of_nonneg (subset_univ _)
                  (fun σ _ _ => sub_nonneg.mpr (condBit_le_one _ _ _))
          have hgood' : (N : ℝ) ≤ ((T : ℝ) + 1) * G.card := by
            exact_mod_cast (card_le_mul_card_good φ.2 i hiφ).trans
              (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard 1))
          rw [mul_div_assoc', le_div_iff₀ hN]
          nlinarith [mul_le_mul_of_nonneg_left hgood' (show 0 ≤ 1 - h2 e by linarith),
            mul_le_mul_of_nonneg_left hsumG (show (0 : ℝ) ≤ (T : ℝ) + 1 by positivity)]
    _ = ((T : ℝ) + 1) * (Sc / N) := by rw [← sum_mul, sum_toReal, one_mul]

end Core

/-- Jensen's inequality for the binary entropy (in bits). -/
private theorem sum_mul_h2_le {α : Type} [Fintype α] (w e : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (he : ∀ a, 0 ≤ e a ∧ e a ≤ 1) :
    ∑ a, w a * h2 (e a) ≤ h2 (∑ a, w a * e a) := by
  have h := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := univ)
    (fun a _ => hw0 a) hw1 (fun a _ => Set.mem_Icc.mpr (he a))
  simp only [smul_eq_mul] at h
  simp only [h2, mul_div_assoc']
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

/-- A **non-adaptive `T`-probe** structure on a client-preprocessing PIR scheme: each online query
`q` determines a set `probes q` of at most `T` database positions, and the server's answer to `q`
depends only on the database bits at those positions. -/
structure NonAdaptiveProbing {ι H R Q A : Type} (scheme : Scheme ι H R Q A) (T : ℕ) where
  /-- The database positions read by the server on query `q`. -/
  probes : Q → Finset ι
  /-- Every query probes at most `T` positions. -/
  card_probes_le : ∀ q, (probes q).card ≤ T
  /-- The answer to `q` depends only on the database bits at `probes q`. -/
  answer_depends_on_probes : ∀ (x x' : ι → Bool) (q : Q), (∀ i ∈ probes q, x i = x' i) →
    scheme.answer x q = scheme.answer x' q

variable {ι H R Q A : Type}

/-- The **single-query error probability** at index `i`: for a uniformly random database
`X ← U(ι → Bool)`, hint `h ← preprocess X` and query `(r, q) ← query h i`, the probability that
`reconstruct r (answer X q) ≠ X i`. -/
@[expose] noncomputable def singleQueryErrorProb [Fintype ι] [DecidableEq ι]
    (scheme : Scheme ι H R Q A) (i : ι) : ℝ :=
  (((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).bind fun h =>
      (ProbComp.eval (scheme.query h i)).map fun (r, q) =>
        decide (scheme.reconstruct r (scheme.answer x q) ≠ x i)) true).toReal

/-- **Single-query privacy** with simulator `sim`: for every database `x` and index `i`, the first
online query message (after `preprocess x`) is distributed exactly as `sim`. -/
@[expose] def IsSingleQueryPrivateWith (scheme : Scheme ι H R Q A) (sim : ProbComp Q) : Prop :=
  ∀ (x : ι → Bool) (i : ι),
    ProbComp.eval (do
      let h ← scheme.preprocess x
      let (_, q) ← scheme.query h i
      pure q) = ProbComp.eval sim

/-- A perfectly correct scheme has zero single-query error at every index. -/
theorem singleQueryErrorProb_eq_zero_of_isCorrect [Fintype ι] [DecidableEq ι]
    {scheme : Scheme ι H R Q A} (hc : scheme.IsCorrect) (i : ι) :
    singleQueryErrorProb scheme i = 0 := by
  rw [singleQueryErrorProb, ENNReal.toReal_eq_zero_iff]
  left
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  supp_cases hmem with ⟨x, h, hh, ⟨r, q⟩, hrq, herr⟩
  obtain ⟨h', hh'⟩ := (ProbComp.eval
    (scheme.refresh h i r (scheme.reconstruct r (scheme.answer x q)))).support_nonempty
  have hrun := (Scheme.isCorrect_iff scheme).mp hc x [i]
    [scheme.reconstruct r (scheme.answer x q)] (by
      simp only [Scheme.runQueries, Scheme.runQueriesFrom, Scheme.step, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
      exact ⟨h, hh, _, ⟨_, ⟨(r, q), hrq, h', hh', rfl⟩, _, rfl, rfl⟩, rfl⟩)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrun
  simp [hrun] at herr

/-- Adaptive perfect privacy implies single-query privacy. -/
theorem isSingleQueryPrivateWith_of_isPerfectlyPrivateWith {scheme : Scheme ι H R Q A}
    {sim : ProbComp Q} (hpriv : scheme.IsPerfectlyPrivateWith sim) :
    IsSingleQueryPrivateWith scheme sim := by
  intro x i
  let adv : AdaptiveServer ι Q A (Option Q) :=
    ⟨fun st => pure (st, i), fun _ q => pure (some q, scheme.answer x q)⟩
  have hv := hpriv (Option Q) adv x 1 none
  apply map_injective (Option.some_injective Q)
  convert hv using 1
  · simp only [Scheme.realAdaptiveView, Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep, adv,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_bind, PMF.bind_const, PMF.map, Function.comp_def]
  · simp [idealAdaptiveView, idealAdaptiveStep, adv]

section Assembly

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- The joint law of the hint and a uniformly random database. -/
private noncomputable def hintJoint (scheme : Scheme ι H R Q A) : PMF (H × (ι → Bool)) :=
  ((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).map (x, ·)).map Prod.swap

/-- The finite law of the decoder and probe set used by the online query at index `i`. -/
private noncomputable def probeKernel (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) (h : H) :
    PMF (((ι → Bool) → Bool) × Finset ι) :=
  (ProbComp.eval (scheme.query h i)).map fun (r, q) =>
    (fun x => scheme.reconstruct r (scheme.answer x q), probing.probes q)

omit [Fintype ι] [DecidableEq ι] [Fintype H] in
private theorem probeKernel_support (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) (h : H) :
    ∀ φ ∈ (probeKernel scheme probing i h).support, φ.2.card ≤ T ∧
      ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x' := by
  intro φ hφ
  supp_cases hφ [probeKernel] with ⟨⟨r, q⟩, -, rfl⟩
  refine ⟨probing.card_probes_le q, fun x x' hxx' => ?_⟩
  simp only
  rw [probing.answer_depends_on_probes x x' q hxx']

/-- Disintegration of the hint/database joint law. -/
private theorem sum_hintJoint (scheme : Scheme ι H R Q A) (G : H → (ι → Bool) → ℝ) :
    ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ x, (conditionalSnd (hintJoint scheme) h x).toReal * G h x =
      ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
        ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * G h x := by
  have hJ : ∀ h x, (((hintJoint scheme).map Prod.fst) h).toReal *
      (conditionalSnd (hintJoint scheme) h x).toReal =
        (uniformOfFintype (ι → Bool) x).toReal *
          (ProbComp.eval (scheme.preprocess x) h).toReal := by
    intro h x
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd, ← ENNReal.toReal_mul]
    congr 1
    rw [hintJoint, show (Prod.swap : (ι → Bool) × H → H × (ι → Bool)) =
      ⇑(Equiv.prodComm (ι → Bool) H) from rfl, map_equiv_apply]
    exact bind_map_prodMk_apply _ _ (x, h)
  calc _ = ∑ h, ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
        ((ProbComp.eval (scheme.preprocess x) h).toReal * G h x) := by
        refine sum_congr rfl fun h _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, hJ, mul_assoc]
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

/-- The single-query error probability as an average of per-hint decoding errors. -/
private theorem singleQueryErrorProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) :
    singleQueryErrorProb scheme i =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          errProb (conditionalSnd (hintJoint scheme) h) φ i := by
  classical
  have hmap : ∀ x h, ((ProbComp.eval (scheme.query h i)).map fun (r, q) =>
      decide (scheme.reconstruct r (scheme.answer x q) ≠ x i)) =
      (probeKernel scheme probing i h).map (fun φ => decide (φ.1 x ≠ x i)) := by
    intro x h
    rw [probeKernel, PMF.map_comp]
    rfl
  have hind : ∀ x h,
      (((probeKernel scheme probing i h).map (fun φ => decide (φ.1 x ≠ x i))) true).toReal =
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          (if φ.1 x ≠ x i then (1 : ℝ) else 0) := by
    intro x h
    rw [map_apply_toReal]
    refine sum_congr rfl fun φ _ => ?_
    by_cases hφ : φ.1 x = x i <;> simp [hφ]
  rw [singleQueryErrorProb]
  simp only [hmap]
  rw [bind_apply_toReal]
  simp only [bind_apply_toReal, hind]
  rw [← sum_hintJoint]
  refine sum_congr rfl fun h _ => ?_
  congr 1
  simp only [errProb, toOuterMeasure_toReal_eq_sum_ite, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => sum_congr rfl fun x _ => ?_
  by_cases hx : φ.1 x = x i <;> simp [hx, mul_comm]

/-- The probability that the simulated query probes `i`, as an average over hints. -/
private theorem simProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (i : ι) :
    ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal * (if i ∈ s then (1 : ℝ) else 0) =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal * (if i ∈ φ.2 then (1 : ℝ) else 0) := by
  have hlaw : ∀ x, (ProbComp.eval sim).map probing.probes =
      (ProbComp.eval (scheme.preprocess x)).bind fun h =>
        (probeKernel scheme probing i h).map Prod.snd := by
    intro x
    rw [← hpriv x i, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun h => ?_)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, probeKernel,
      PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  set F : H → ℝ := fun h =>
    ∑ φ, (probeKernel scheme probing i h φ).toReal * (if i ∈ φ.2 then (1 : ℝ) else 0)
  set L := ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
    (if i ∈ s then (1 : ℝ) else 0) with hL
  have hx : ∀ x, L = ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * F h := fun x => by
    rw [hL, hlaw x, sum_bind_mul]
    exact sum_congr rfl fun h _ => congrArg _ (sum_map_mul _ _ _)
  calc L = ∑ x, (uniformOfFintype (ι → Bool) x).toReal * L := by
        rw [← sum_mul, sum_toReal, one_mul]
    _ = ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
          ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * F h :=
        sum_congr rfl fun x _ => by rw [← hx x]
    _ = ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
          ∑ x, (conditionalSnd (hintJoint scheme) h x).toReal * F h :=
        (sum_hintJoint scheme fun h _ => F h).symm
    _ = ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal * F h := by
        simp only [← sum_mul, sum_toReal, one_mul]

omit [Fintype H] in
/-- The expected number of probes of the simulated query is at most `T`. -/
private theorem sum_simProb_le (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q) :
    ∑ i, ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
      (if i ∈ s then (1 : ℝ) else 0) ≤ T := by
  rw [sum_comm]
  calc _ = ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal * (s.card : ℝ) :=
        sum_congr rfl fun s _ => by
          rw [← mul_sum]
          simp
    _ ≤ ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal * T := by
        refine sum_le_sum fun s _ => ?_
        by_cases hs : ((ProbComp.eval sim).map probing.probes) s = 0
        · simp [hs]
        obtain ⟨q, -, rfl⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hs)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast probing.card_probes_le q)
          ENNReal.toReal_nonneg
    _ = T := by rw [← sum_mul, sum_toReal, one_mul]

/-- The hint leaves at least `n - log₂ |H|` bits of entropy in the database. -/
private theorem card_sub_logb_le (scheme : Scheme ι H R Q A) :
    (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card H) ≤
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        entropy (conditionalSnd (hintJoint scheme) h) := by
  rw [← conditionalEntropy_eq_sum, conditionalEntropy]
  have h1 := entropy_map_le (hintJoint scheme) Prod.snd
  have h2 : (hintJoint scheme).map Prod.snd = uniformOfFintype (ι → Bool) := by
    rw [hintJoint, PMF.map_comp]
    exact map_fst_bind_pair _ _
  have h3 : entropy (uniformOfFintype (ι → Bool)) = Fintype.card ι := by
    rw [entropy_uniform]
    simp [Real.logb_pow]
  have h4 := entropy_le_log_card ((hintJoint scheme).map Prod.fst)
  rw [h2, h3] at h1
  linarith

/-- Per-index decoding advantage minus probing probability, reduced to a hint average via Jensen. -/
private theorem index_advantage_sub_probe_le (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (i : ι) :
    (1 - h2 (singleQueryErrorProb scheme i)) -
        ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
          (if i ∈ s then (1 : ℝ) else 0) ≤
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          ((1 - h2 (errProb (conditionalSnd (hintJoint scheme) h) φ i)) -
            if i ∈ φ.2 then 1 else 0) := by
  set p := (hintJoint scheme).map Prod.fst
  set μ := conditionalSnd (hintJoint scheme)
  set K := probeKernel scheme probing i
  have hjensen : ∑ h, (p h).toReal * ∑ φ, (K h φ).toReal * h2 (errProb (μ h) φ i) ≤
      h2 (singleQueryErrorProb scheme i) := by
    rw [singleQueryErrorProb_eq scheme probing i]
    have hw1 : ∑ a : H × (((ι → Bool) → Bool) × Finset ι),
        (p a.1).toReal * (K a.1 a.2).toReal = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, sum_toReal, mul_one]
    have := sum_mul_h2_le (fun a : H × (((ι → Bool) → Bool) × Finset ι) =>
        (p a.1).toReal * (K a.1 a.2).toReal) (fun a => errProb (μ a.1) a.2 i)
      (fun a => by positivity) hw1 (fun a => ⟨errProb_nonneg _ _ _, errProb_le_one _ _ _⟩)
    simpa only [Fintype.sum_prod_type, mul_sum, mul_assoc] using this
  have hPri := simProb_eq scheme probing sim hpriv i
  have hexpand : ∑ h, (p h).toReal * ∑ φ, (K h φ).toReal *
      ((1 - h2 (errProb (μ h) φ i)) - if i ∈ φ.2 then 1 else 0) =
      1 - ∑ h, (p h).toReal * ∑ φ, (K h φ).toReal * h2 (errProb (μ h) φ i) -
        ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
          (if i ∈ s then (1 : ℝ) else 0) := by
    rw [hPri]
    simp only [mul_sub, sum_sub_distrib, mul_one, sum_toReal, p, K]
  rw [hexpand]
  linarith

/-- Total hint information budget averaged over all orderings `σ` of `ι`. -/
private theorem sum_condBit_budget_le (scheme : Scheme ι H R Q A) (T : ℕ) :
    ∑ i, ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal * (((T : ℝ) + 1) *
      ((∑ σ : ι ≃ Fin (Fintype.card ι),
          (1 - condBit (conditionalSnd (hintJoint scheme) h) (before σ i) i)) /
        Fintype.card (ι ≃ Fin (Fintype.card ι)))) ≤
      ((T : ℝ) + 1) * Real.logb 2 (Fintype.card H) := by
  set p := (hintJoint scheme).map Prod.fst
  set μ := conditionalSnd (hintJoint scheme)
  set N := Fintype.card (ι ≃ Fin (Fintype.card ι)) with hN_def
  set S := Real.logb 2 (Fintype.card H)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩
  have hσ : ∀ σ : ι ≃ Fin (Fintype.card ι),
      ∑ h, (p h).toReal * ∑ i, (1 - condBit (μ h) (before σ i) i) ≤ S := fun σ => by
    calc _ ≤ ∑ h, (p h).toReal * ((Fintype.card ι : ℝ) - entropy (μ h)) := by
          refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
          linarith [entropy_le_sum_condBit (μ h) σ]
      _ = (Fintype.card ι : ℝ) - ∑ h, (p h).toReal * entropy (μ h) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
      _ ≤ S := by linarith [card_sub_logb_le scheme]
  have hreorder : ∑ i, ∑ h, (p h).toReal * (((T : ℝ) + 1) *
      ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit (μ h) (before σ i) i)) / N)) =
      ((T : ℝ) + 1) / N * ∑ σ : ι ≃ Fin (Fintype.card ι),
        ∑ h, (p h).toReal * ∑ i, (1 - condBit (μ h) (before σ i) i) := by
    simp only [sum_div, mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl fun _ _ => sum_comm).trans ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hreorder]
  calc _ ≤ ((T : ℝ) + 1) / N * ∑ _σ : ι ≃ Fin (Fintype.card ι), S :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hσ σ) (by positivity)
    _ = ((T : ℝ) + 1) * S := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hN_def]
        field_simp

end Assembly

section LowerBound

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- Average-error space–time lower bound for client-preprocessing single-server PIR (motivated by
[CorriganGibbsKogan2020], formalized here as a standalone entropy/Fano bound for single-query
private schemes with non-adaptive probing): if a scheme with `S = log₂ |H|` bits of hint is
single-query private and its online server probes at most `T` database positions non-adaptively per
query, then `∑ i, (1 - h₂(δᵢ)) ≤ S * (T + 1) + T`, where `δᵢ` is the single-query error probability
at index `i` and `h₂ = Real.binEntropy / Real.log 2` is the binary entropy in bits. -/
theorem preprocessingPIR_lowerBound_avg (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) :
    ∑ i : ι, (1 - Real.binEntropy (singleQueryErrorProb scheme i) / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  change ∑ i : ι, (1 - h2 (singleQueryErrorProb scheme i)) ≤ _
  set Pr : ι → ℝ := fun i => ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
    (if i ∈ s then (1 : ℝ) else 0)
  calc ∑ i, (1 - h2 (singleQueryErrorProb scheme i)) =
        ∑ i, ((1 - h2 (singleQueryErrorProb scheme i)) - Pr i) + ∑ i, Pr i := by
        rw [← sum_add_distrib]
        simp
    _ ≤ ∑ i, ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal * (((T : ℝ) + 1) *
          ((∑ σ : ι ≃ Fin (Fintype.card ι),
              (1 - condBit (conditionalSnd (hintJoint scheme) h) (before σ i) i)) /
            Fintype.card (ι ≃ Fin (Fintype.card ι)))) + T := by
        refine add_le_add (sum_le_sum fun i _ =>
          (index_advantage_sub_probe_le scheme probing sim hpriv i).trans ?_)
          (sum_simProb_le scheme probing sim)
        exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (perHint_bound _ _ T i (probeKernel_support scheme probing i h))
          ENNReal.toReal_nonneg
    _ ≤ ((T : ℝ) + 1) * Real.logb 2 (Fintype.card H) + T := by
        linarith [sum_condBit_budget_le scheme T]
    _ = Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by ring

/-- Uniform-error space–time lower bound for client-preprocessing single-server PIR: if every
single-query error probability is at most `δ ≤ 1 / 2`, then `n * (1 - h₂(δ)) ≤ S * (T + 1) + T`
with `S = log₂ |H|` and `n = |ι|`. Nonnegativity `0 ≤ δ` is derived when `ι` is nonempty and
irrelevant when `ι` is empty. -/
theorem preprocessingPIR_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (herr : ∀ i, singleQueryErrorProb scheme i ≤ δ) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy δ / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  refine le_trans ?_ (preprocessingPIR_lowerBound_avg scheme probing sim hpriv)
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  · have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg.trans (herr i₀)
    have hδ' : δ ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨hδ0, by simpa [one_div] using hδ⟩
    have hmono : ∀ i, Real.binEntropy (singleQueryErrorProb scheme i) ≤ Real.binEntropy δ :=
      fun i => Real.binEntropy_strictMonoOn.monotoneOn
        ⟨ENNReal.toReal_nonneg, (herr i).trans hδ'.2⟩ hδ' (herr i)
    calc (Fintype.card ι : ℝ) * (1 - Real.binEntropy δ / Real.log 2) =
          ∑ _i : ι, (1 - Real.binEntropy δ / Real.log 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => by
          linarith [div_le_div_of_nonneg_right (hmono i) (Real.log_pos one_lt_two).le]

omit [Fintype ι] [DecidableEq ι] in
private theorem logb_card_le_clog :
    Real.logb 2 (Fintype.card H) ≤ Nat.clog 2 (Fintype.card H) := by
  rcases Nat.eq_zero_or_pos (Fintype.card H) with h0 | hpos
  · simp [h0]
  have hle : (Fintype.card H : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Fintype.card H) := by
    exact_mod_cast Nat.le_pow_clog one_lt_two _
  calc Real.logb 2 (Fintype.card H) ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 (Fintype.card H)) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos) hle
    _ = Nat.clog 2 (Fintype.card H) := by simp [Real.logb_pow]

omit [DecidableEq ι] in
/-- Real-valued perfect-correctness space–time lower bound for preprocessing PIR: a perfectly
correct, single-query private scheme with `T` non-adaptive probes satisfies
`n ≤ log₂ |H| * (T + 1) + T`. -/
theorem preprocessingPIR_lowerBound_perfect_logb (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    (Fintype.card ι : ℝ) ≤ Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  classical
  simpa using preprocessingPIR_lowerBound scheme probing sim hpriv (δ := 0) (by norm_num)
    (fun i => (singleQueryErrorProb_eq_zero_of_isCorrect hc i).le)

omit [DecidableEq ι] in
/-- Integer perfect-correctness space–time lower bound for preprocessing PIR: with
`S = ⌈log₂ |H|⌉` hint bits, `n ≤ S * (T + 1) + T`. -/
theorem preprocessingPIR_lowerBound_perfect (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    Fintype.card ι ≤ Nat.clog 2 (Fintype.card H) * (T + 1) + T := by
  have h := preprocessingPIR_lowerBound_perfect_logb scheme probing sim hpriv hc
  have hlog : Real.logb 2 (Fintype.card H) ≤ Nat.clog 2 (Fintype.card H) := logb_card_le_clog
  have : (Fintype.card ι : ℝ) ≤ (Nat.clog 2 (Fintype.card H) : ℝ) * ((T : ℝ) + 1) + T := by
    nlinarith [show (0 : ℝ) ≤ (T : ℝ) + 1 by positivity]
  exact_mod_cast this

omit [DecidableEq ι] in
/-- The multiplicative `S * T` form of the preprocessing PIR lower bound: for `S = ⌈log₂ |H|⌉ ≥ 1`
and `T ≥ 1`, `n ≤ 3 * S * T`. -/
theorem preprocessingPIR_ST_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect)
    (hS : 1 ≤ Nat.clog 2 (Fintype.card H)) (hT : 1 ≤ T) :
    Fintype.card ι ≤ 3 * Nat.clog 2 (Fintype.card H) * T := by
  have h := preprocessingPIR_lowerBound_perfect scheme probing sim hpriv hc
  nlinarith [Nat.mul_succ (Nat.clog 2 (Fintype.card H)) T]

omit [DecidableEq ι] in
/-- The square-root form of the preprocessing PIR lower bound: `n + 1 ≤ (max S T + 1) ^ 2`, where
`S = ⌈log₂ |H|⌉`. -/
theorem preprocessingPIR_max_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    Fintype.card ι + 1 ≤ (max (Nat.clog 2 (Fintype.card H)) T + 1) ^ 2 := by
  have h := preprocessingPIR_lowerBound_perfect scheme probing sim hpriv hc
  have hS := le_max_left (Nat.clog 2 (Fintype.card H)) T
  have hT := le_max_right (Nat.clog 2 (Fintype.card H)) T
  have hmul : (Nat.clog 2 (Fintype.card H) + 1) * (T + 1) ≤
      (max (Nat.clog 2 (Fintype.card H)) T + 1) * (max (Nat.clog 2 (Fintype.card H)) T + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  nlinarith

end LowerBound

end Cslib.Crypto.Protocols.PIR.Preprocessing
