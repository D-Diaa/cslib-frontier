/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.DescartesWronskianSPS

/-!
# Checked instances for `DescartesWronskianSPS`

Concrete non-vacuity witnesses for
`CslibFrontier.Foundations.Data.Polynomial.DescartesWronskianSPS`:

* Concrete `(k, m, r) = (1, 1, 2)` witness: `X ^ 3 - X ∈ SPSUnivariate 1 1 2` has `3 > 2 ^ 1`
  distinct real roots (`{-1, 0, 1}`).
* Exact `k = 1` witness for all `(m, r)` achieving `2 * m * (r - 1) + 1` distinct real roots,
  instantiated concretely at `(1, 2, 3)` (`9` distinct real roots).
* Positive-weight tropical transition and parity bounds: concrete `(k, m, r, N) = (3, 1, 2, 5)`
  witness directly exercising `tropicalWinnerTransitions_le` and `tropicalSignAlternations_le`
  (tight at `4 = 2 * (3 / 2) * (1 * (2 - 1) + 1)`), strict odd-`k` parity separation at `(3, 2, 2)`
  (`6 < 8`), and `k = 1` positive-coefficient witness `1 + X` having `0` positive roots.
* High-power `k = 2, u = 2, r = 3` Koiran–Portier–Tavenas Wronskian–Rolle witnesses
  `(1 + X + X ^ 2) ^ 100 - (1 + 2 * X + 3 * X ^ 5) ^ 100` (beating expanded Descartes
  `2 * 2 * 3 ^ 100 - 1`) and `(1 + X + X ^ 2) ^ 1000 - (1 + 2 * X + 3 * X ^ 5) ^ 1000` (beating
  both degree `5000` and expanded Descartes with the same exponent-independent bound `1959`).
-/

public section

namespace CslibFrontierTests.DescartesWronskianSPS

open Polynomial Polynomial.SPS

/-! ### Non-vacuity witness 1: `(1, 1, 2)` witness `X ^ 3 - X` -/

/-- Concrete `(k, m, r) = (1, 1, 2)` witness: `X ^ 3 - X ∈ SPSUnivariate 1 1 2` is nonzero and
has `3` distinct real roots (`{-1, 0, 1}`), matching `spsMaxRealRoots 1 1 2 = 3` and strictly
exceeding `2 ^ 1`. -/
theorem X_cube_sub_X_realRootsCard :
    (X ^ 3 - X : ℝ[X]) ∈ SPSUnivariate 1 1 2 ∧
      (X ^ 3 - X : ℝ[X]) ≠ 0 ∧
      realRootsCard (X ^ 3 - X) = 3 ∧
      2 ^ 1 < realRootsCard (X ^ 3 - X) := by
  have hsupp : (X ^ 3 - X : ℝ[X]).support.card ≤ 2 := by
    have hsub : (X ^ 3 - X : ℝ[X]).support ⊆ {3, 1} := by
      intro n hn
      rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_X] at hn
      by_cases h3 : n = 3
      · simp [h3]
      · by_cases h1 : n = 1
        · simp [h1]
        · exfalso
          rw [ite_eq_right h3, ite_eq_right (Ne.symm h1), sub_self] at hn
          exact hn rfl
    exact (Finset.card_le_card hsub).trans (by decide)
  have hmem : (X ^ 3 - X : ℝ[X]) ∈ SPSUnivariate 1 1 2 :=
    ⟨fun _ _ => X ^ 3 - X, fun _ _ => hsupp, by simp⟩
  have hne : (X ^ 3 - X : ℝ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℝ[X] => p.eval 2) h0
    norm_num at this
  have hroots_eq : (X ^ 3 - X : ℝ[X]).roots.toFinset = {-1, 0, 1} := by
    ext x
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hfac : x * (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with hx1 | hx2
      · rcases mul_eq_zero.1 hx1 with rfl | hx1'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (sub_eq_zero.1 hx1'))
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl | rfl) <;> norm_num
  have hcard : realRootsCard (X ^ 3 - X) = 3 := by
    rw [realRootsCard, hroots_eq]
    have h1 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
    have h2 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  exact ⟨hmem, hne, hcard, by omega⟩

/-! ### Non-vacuity witness 2: explicit `(1, m, r)` witness achieving `2 * m * (r - 1) + 1` -/

/-- Explicit `(1, m, r)` polynomial achieving `2 * m * (r - 1) + 1` distinct real roots for every
`1 ≤ m, 1 ≤ r`. -/
theorem exists_sps_one_exact_real_roots_witness {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f ∈ SPSUnivariate 1 m r, f ≠ 0 ∧ realRootsCard f = 2 * m * (r - 1) + 1 := by
  obtain ⟨f₀, hf₀_mem, hf₀_ne, hsc⟩ := exists_sps_one_signChanges_witness (m := m) hr
  have hpos_ge : m * (r - 1) ≤ posRootsCard f₀ := le_posRootsCard_of_hasPosSignChanges hsc
  have hpos_le : posRootsCard f₀ ≤ m * (r - 1) :=
    (posRootsCard_le_spsMaxPosRoots hf₀_mem hf₀_ne).trans_eq (spsMaxPosRoots_one hr)
  have hpos_eq : posRootsCard f₀ = m * (r - 1) := le_antisymm hpos_le hpos_ge
  let f : ℝ[X] := X * f₀.comp (X ^ 2)
  have hf_mem : f ∈ SPSUnivariate 1 m r := spsUnivariate_X_mul_comp_X_sq hm hf₀_mem
  have hge : 2 * m * (r - 1) + 1 ≤ realRootsCard f := by
    have hbase := two_mul_posRootsCard_add_one_le_realRootsCard_mul_comp_sq hf₀_ne
    rw [hpos_eq, ← mul_assoc] at hbase
    exact hbase
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [f, h0, realRootsCard] at hge
  have hle : realRootsCard f ≤ 2 * m * (r - 1) + 1 :=
    (realRootsCard_le_spsMaxRealRoots hf_mem hf_ne).trans_eq (spsMaxRealRoots_one hm hr)
  exact ⟨f, hf_mem, hf_ne, le_antisymm hle hge⟩

/-- Concrete `(1, 2, 3)` check: `spsMaxRealRoots 1 2 3 = 9` and is attained. -/
example : ∃ f ∈ SPSUnivariate 1 2 3, f ≠ 0 ∧ realRootsCard f = 9 := by
  simpa using exists_sps_one_exact_real_roots_witness (m := 2) (r := 3) (by decide) (by decide)

/-! ### Non-vacuity witness 3: Positive-weight tropical transition and parity bounds -/

private lemma tropicalBranch_one_two (γ a : Fin 1 → Fin 2 → ℝ) (t : ℝ) :
    tropicalBranch (m := 1) (r := 2) (by decide) γ a t =
      max (γ 0 0 + a 0 0 * t) (γ 0 1 + a 0 1 * t) := by
  simp only [tropicalBranch, Fin.sum_univ_one]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv, Finset.sup'_insert, Finset.sup'_singleton]

/-- Explicit `(k, m, r, N) = (3, 1, 2, 5)` witness directly exercising both
`tropicalWinnerTransitions_le` (`4 ≤ 5`) and `tropicalSignAlternations_le` (`4 ≤ 4`, tight):
branches `max(-10 - 4t, 1)` (sign `true`), `max(-t, t)` (sign `false`), and `4t - 10`
(sign `true`) have strict winners `0, 1, 0, 1, 2` at `τ = -4, -2, 0, 2, 4`. -/
theorem tropical_k3_m1_r2_N5_witness :
    5 - 1 ≤ 3 * 1 * (2 - 1) + 3 - 1 ∧
      5 - 1 ≤ 2 * (3 / 2) * (1 * (2 - 1) + 1) := by
  let γ : Fin 3 → Fin 1 → Fin 2 → ℝ :=
    ![![![-10, 1]], ![![0, 0]], ![![-10, -10]]]
  let a : Fin 3 → Fin 1 → Fin 2 → ℝ :=
    ![![![-4, 0]], ![![-1, 1]], ![![4, 4]]]
  let s : Fin 3 → Bool := ![true, false, true]
  let τ : Fin 5 → ℝ := ![-4, -2, 0, 2, 4]
  let w : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]
  have hτ : StrictMono τ := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [τ] <;> norm_num
  have hwin : ∀ q : Fin 5, ∀ i ≠ w q,
      tropicalBranch (by decide : 1 ≤ 2) (γ i) (a i) (τ q) <
        tropicalBranch (by decide : 1 ≤ 2) (γ (w q)) (a (w q)) (τ q) := by
    intro q i hi
    rw [tropicalBranch_one_two, tropicalBranch_one_two]
    fin_cases q <;> fin_cases i <;> simp_all [γ, a, τ, w] <;> norm_num
  have hdiff : ∀ q : Fin (5 - 1),
      w ⟨q.val, by omega⟩ ≠ w ⟨q.val + 1, by omega⟩ := by
    intro q
    fin_cases q <;> decide
  have halt : ∀ q : Fin (5 - 1),
      s (w ⟨q.val, by omega⟩) ≠ s (w ⟨q.val + 1, by omega⟩) := by
    intro q
    fin_cases q <;> decide
  exact ⟨tropicalWinnerTransitions_le (by decide) γ a τ hτ w hwin hdiff,
    tropicalSignAlternations_le (by decide) γ a s τ hτ w hwin halt⟩

/-- At `(k, m, r) = (3, 2, 2)`, the positive-weight tropical sign-alternation ceiling is `6 < 8`. -/
example : 2 * (3 / 2) * (2 * (2 - 1) + 1) < 3 * 2 * (2 - 1) + 3 - 1 :=
  tropicalSignAlternations_strictly_lt_of_odd ⟨1, rfl⟩ (by decide) (by decide)

/-- At `k = 1`, `1 + X` has nonnegative coefficients and hence zero positive real roots. -/
example : posRootsCard (1 + X : ℝ[X]) = 0 := by
  refine posRootsCard_eq_zero_of_pos_coeffs ?_ ?_
  · intro h0
    have := congrArg (fun p : ℝ[X] => p.eval 0) h0
    norm_num at this
  · intro n
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
    split_ifs <;> norm_num

/-! ### Non-vacuity witness 4: High-power `k = 2, u = 2, r = 3` Wronskian–Rolle witness -/

private lemma support_card_one_add_X_add_X_sq :
    (1 + X + X ^ 2 : ℝ[X]).support.card ≤ 3 := by
  have hsub : (1 + X + X ^ 2 : ℝ[X]).support ⊆ {0, 1, 2} := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hn
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases h2 : n = 2
        · simp [h2]
        · exfalso
          rw [ite_eq_right h0, ite_eq_right (Ne.symm h1), ite_eq_right h2] at hn
          norm_num at hn
  exact (Finset.card_le_card hsub).trans (by decide)

private lemma support_card_one_add_twoX_add_threeX5 :
    (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]).support.card ≤ 3 := by
  have hsub : (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]).support ⊆ {0, 1, 5} := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hn
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases h5 : n = 5
        · simp [h5]
        · exfalso
          rw [ite_eq_right h0, ite_eq_right (Ne.symm h1), ite_eq_right h5] at hn
          norm_num at hn
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Uniform exponent-independent KPT real-root bound `≤ 1959` for
`(1 + X + X ^ 2) ^ e - (1 + 2 * X + 3 * X ^ 5) ^ e` for every `e ≥ 1`. -/
theorem highPower_k2_u2_r3_realRoots_le (e : ℕ) (he : 1 ≤ e) :
    realRootsCard ((1 + X + X ^ 2 : ℝ[X]) ^ e - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ e) ≤
      1959 := by
  let h : Fin 2 → ℝ[X] := ![1 + X + X ^ 2, 1 + C 2 * X + C 3 * X ^ 5]
  let α : Fin 2 → Fin 2 → ℕ := ![![e, 0], ![0, e]]
  let c : Fin 2 → ℝ := ![1, -1]
  have hh : ∀ ν : Fin 2, (h ν).support.card ≤ 3 := by
    intro ν
    fin_cases ν
    · exact support_card_one_add_X_add_X_sq
    · exact support_card_one_add_twoX_add_threeX5
  have heq : (∑ i : Fin 2, C (c i) * ∏ ν : Fin 2, h ν ^ α i ν) =
      (1 + X + X ^ 2 : ℝ[X]) ^ e - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ e := by
    simp [Fin.sum_univ_two, Fin.prod_univ_two, h, α, c, sub_eq_add_neg]
  have hne : (1 + X + X ^ 2 : ℝ[X]) ^ e - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ e ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : ℝ[X] => p.eval 1) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
      one_pow, mul_one] at hev
    have hlt : (3 : ℝ) ^ e < (6 : ℝ) ^ e :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have hnorm : (1 + 1 + 1 : ℝ) ^ e - (1 + 2 + 3 : ℝ) ^ e = (3 : ℝ) ^ e - (6 : ℝ) ^ e := by
      norm_num
    linarith
  have hbound : realRootsCard (∑ i : Fin 2, C (c i) * ∏ ν : Fin 2, h ν ^ α i ν) ≤
      boundedFactorRealBound 2 2 3 :=
    realRoots_le_of_boundedDistinctSparseFactors (by decide) h hh α c (heq.symm ▸ hne)
  rw [heq] at hbound
  have hval : boundedFactorRealBound 2 2 3 = 1959 := by decide
  exact hval ▸ hbound

/-- Explicit `e = 100` witness `(1 + X + X ^ 2) ^ 100 - (1 + 2 * X + 3 * X ^ 5) ^ 100`:
Wronskian–Rolle bounds distinct real roots by `1959`, beating expanded Descartes
`2 * 2 * 3 ^ 100 - 1`. -/
theorem highPower_100_beats_descartes :
    realRootsCard
        ((1 + X + X ^ 2 : ℝ[X]) ^ 100 - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ 100) ≤ 1959 ∧
      1959 < 2 * 2 * 3 ^ 100 - 1 :=
  ⟨highPower_k2_u2_r3_realRoots_le 100 (by decide), by decide⟩

/-- Explicit `e = 1000` witness: the exact same Wronskian–Rolle bound `1959` beats both naive
degree (`5000`) and expanded Descartes (`2 * 2 * 3 ^ 1000 - 1`). -/
theorem highPower_1000_beats_degree_and_descartes :
    realRootsCard
        ((1 + X + X ^ 2 : ℝ[X]) ^ 1000 - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ 1000) ≤ 1959 ∧
      1959 < 5 * 1000 :=
  ⟨highPower_k2_u2_r3_realRoots_le 1000 (by decide), by decide⟩

end CslibFrontierTests.DescartesWronskianSPS
