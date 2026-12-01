/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Lines
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The invariant of the estimates

At every budget, the error of every task is at most a constant times its allowance. Tasks that the
budget does not open need no case distinction: their estimate is zero and their allowance is at
least one.

## Main definitions

* `RowTask.Ready`, `VecTask.Ready`: the tasks of the invariant at a budget.
* `Trusted`: the invariant at a budget.

## Main results

* `rootDistPow_zero_le`, `vertexNormPow_unit_le`: the errors of zero tables and vectors.
* `ready_direct`, `ready_left`, `ready_right`, `ready_copy`, `ready_negative`: the children are
  ready.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {Hz : Horizon P} {p : EstimatorParams}

/-! ### Ready tasks -/

/-- The kinds of bins. -/
@[expose] def RowKind.isBin {S : Type} : RowKind S → Bool
  | .bin => true
  | .copyBin _ => true
  | _ => false

/-- The kinds of scores. -/
@[expose] def RowKind.isScore {S : Type} : RowKind S → Bool
  | .score _ => true
  | _ => false

/-- The row tasks of the invariant at the budget `M`. -/
structure RowTask.Ready (p : EstimatorParams) (B : HierarchyBase HP) (Hz : Horizon P)
    (τ : RowTask P HP) (M : ℕ) : Prop where
  geo : τ.Geo B Hz p.roof
  u_le : 8 * τ.frame.u + M ≤ 8 * p.roof
  t_le : 8 * τ.frame.t + M ≤ 8 * p.roof
  pad : τ.kind.isBin = true → τ.stage ≤ τ.frame.a + p.pad
  score : τ.kind.isScore = true → τ.frame.a = τ.stage

/-- The vector tasks of the invariant at the budget `M`. -/
structure VecTask.Ready (p : EstimatorParams) (B : HierarchyBase HP) (Hz : Horizon P)
    (v : VecTask P) (M : ℕ) : Prop where
  base_ne : copyBase P HP ≠ 0
  roof_le : p.roof ≤ Hz.maxExponent
  fits : B.Fits Hz v.stage
  stage_le_u : v.stage ≤ v.u
  u_le : 8 * v.u + M ≤ 8 * p.roof
  detector : ∀ i, v.kind = .detector i → i < HP.k ∧ v.u = v.stage

open Classical in
/-- **The invariant** at the budget `M`, with the error constant `Cb`. -/
structure Trusted (p : EstimatorParams) (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (Hz : Horizon P)
    (Cb : ℝ) (M : ℕ) (E : Estimates P HP) : Prop where
  row (τ : RowTask P HP) : τ.Ready p B Hz M → rootDistPow 4 P (rate τ.frame.u)
    (τ.frame.X (copyBase P HP)) (τ.frame.Y (copyBase P HP) τ.frame.a) (τ.truth B) (E.row τ) ≤
      (Cb * allowance p.A M τ.rank τ.frame.a τ.frame.u) ^ 4
  vec (v : VecTask P) : v.Ready p B Hz M → vertexNormPow 4 P (rate v.u)
    (v.frame.X (copyBase P HP)) (fun σ x => v.truth B e₀ x - E.vec v σ x) ≤
      (Cb * allowance p.A M (v.rank HP.k) v.stage v.u) ^ 4

section Children

variable {τ : RowTask P HP} {M : ℕ} (h : τ.Ready p B Hz M)
include h

theorem admits_add_le {k m : ℕ} (hk : k ≤ p.roof) (hm : Admits M (lineOffset τ.frame.a k) m) :
    8 * max τ.frame.a k + m ≤ 8 * p.roof := by
  have ht := h.t_le
  have hat := τ.frame.usage_le
  rcases hm with rfl | hm
  · have := h.geo.a_le
    omega
  · simp only [scaleCutoff, lineOffset] at hm
    omega

theorem ready_direct {k m : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage)
    (hm : Admits M (lineOffset τ.frame.a k) m) : (τ.direct k).Ready p B Hz m := by
  obtain ⟨hk₁, hk₂⟩ := mem_binRange hk
  have hg := h.geo
  have hu := h.u_le
  have := hm.le
  exact ⟨⟨hg.base_ne, hg.roof_le, hk₁, hg.u_le, hg.fits, hg.stage_le, trivial, hg.stage_le_u,
    fun h => by simp [RowTask.detectors, RowTask.direct] at h⟩, by
      change 8 * τ.frame.u + m ≤ _; omega, admits_add_le h hk₁ hm, fun _ => hk₂, fun h => by
      simp [RowKind.isScore, RowTask.direct] at h⟩

theorem ready_left {κ : RowKind (Fin (HP.m + 1))} (hκ : τ.leftKind = some κ) {m : ℕ}
    (hm : m ≤ M) : (τ.left κ).Ready p B Hz m := by
  have hg := h.geo
  have hu := h.u_le
  have hs := hg.stage_le_u
  obtain ⟨d, hd⟩ := left_detectors hκ
  refine ⟨⟨hg.base_ne, hg.roof_le, hg.stage_le, hg.u_le, hg.fits, hg.stage_le,
    left_valid hg hκ, hs, fun _ => rfl⟩, ?_, ?_, fun hb => ?_, fun _ => rfl⟩
  · change 8 * τ.frame.u + m ≤ _; omega
  · change 8 * τ.stage + m ≤ _; omega
  · change τ.stage ≤ τ.stage + p.pad; omega

theorem ready_right {k m : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage)
    (hm : Admits M (lineOffset τ.frame.a k) m) : (τ.right k).Ready p B Hz m := by
  obtain ⟨hk₁, hk₂⟩ := mem_binRange hk
  have hg := h.geo
  have hu := h.u_le
  have hs := hg.stage_le_u
  have := hm.le
  exact ⟨⟨hg.base_ne, hg.roof_le, hk₁, hg.stage_le, hg.fits, hg.stage_le, trivial, le_rfl,
    fun h => by simp [RowTask.detectors, RowTask.right] at h⟩, by
      change 8 * τ.stage + m ≤ _; omega, admits_add_le h hk₁ hm, fun _ => hk₂, fun h => by
      simp [RowKind.isScore, RowTask.right] at h⟩

theorem ready_copy {k m : ℕ} (hk : k ∈ binRange p.roof p.pad τ.stage)
    (hm : Admits M (lineOffset τ.frame.a k) m) (i j : Fin (HP.m + 1)) :
    (τ.copy k i j).Ready p B Hz m := by
  obtain ⟨hk₁, hk₂⟩ := mem_binRange hk
  have hg := h.geo
  have hu := h.u_le
  have hs := hg.stage_le_u
  have hs' := hg.stage_le
  have := hm.le
  refine ⟨⟨hg.base_ne, hg.roof_le, hk₁, hg.u_le, hg.fits.mono (Nat.sub_le _ _), ?_, trivial, ?_,
    fun h => by simp [RowTask.detectors, RowTask.copy] at h⟩, ?_, admits_add_le h hk₁ hm,
    fun _ => ?_, fun h => by simp [RowKind.isScore, RowTask.copy] at h⟩
  · change τ.stage - 1 ≤ _; omega
  · change τ.stage - 1 ≤ τ.frame.u; omega
  · change 8 * τ.frame.u + m ≤ _; omega
  · change τ.stage - 1 ≤ k + p.pad; omega

theorem ready_negative {m : ℕ} (hm : Admits M (lineOffset τ.frame.a τ.stage) m) :
    τ.negative.Ready p B Hz m := by
  have hg := h.geo
  have hu := h.u_le
  have := hm.le
  refine ⟨⟨hg.base_ne, hg.roof_le, hg.stage_le, hg.u_le, hg.fits, hg.stage_le, k_sub_valid,
    hg.stage_le_u, fun _ => rfl⟩, ?_, admits_add_le h hg.stage_le hm, fun hb => ?_, fun _ => rfl⟩
  · change 8 * τ.frame.u + m ≤ _; omega
  · change τ.stage ≤ τ.stage + p.pad; omega

theorem ready_preparation {m : ℕ} (hm : m ≤ M) : τ.preparation.Ready p B Hz m := by
  have hg := h.geo
  have hu := h.u_le
  have ht := h.t_le
  refine ⟨⟨hg.base_ne, hg.roof_le, hg.a_le, hg.u_le, hg.fits, hg.stage_le, hg.valid,
    hg.stage_le_u, hg.narrow⟩, ?_, ?_, h.pad, h.score⟩
  · change 8 * τ.frame.u + m ≤ _; omega
  · change 8 * τ.frame.t + m ≤ _; omega

end Children

/-- The detectors at an endpoint of a stage are ready. -/
theorem ready_detector {l u M m : ℕ} {role : Fin 3} {ss : List (ZMod P)}
    (hb : copyBase P HP ≠ 0) (hr : p.roof ≤ Hz.maxExponent) (hf : B.Fits Hz l) (hl : l ≤ u)
    (hu : 8 * u + M ≤ 8 * p.roof) (hm : m ≤ M) {i : ℕ} (hi : i < HP.k) :
    (⟨role, l, ss, l, .detector i⟩ : VecTask P).Ready p B Hz m where
  base_ne := hb
  roof_le := hr
  fits := hf
  stage_le_u := le_rfl
  u_le := by change 8 * l + m ≤ _; omega
  detector j hj := by
    obtain rfl : i = j := by simpa using hj
    exact ⟨hi, rfl⟩

/-! ### Trivial errors -/

open Classical in
theorem vertexNormPow_one_le (F : RowFrame P 3) (D : ZMod P) (hu : F.u ≤ Hz.maxExponent) :
    vertexNormPow 4 P (rate F.u) (F.X D) (fun _ _ => 1) ≤ 16 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hu0 := rate_pos F.u
  have hdens (x : ZMod P) : (dens ({σ | F.X D σ x} : Finset (Environment P 3)) : ℝ) =
      gridMass P F.u := by
    have h := density (P := P) F.source (side P F.u) (side_le P _)
      (CopyPadding.identifier D F.ss x)
    unfold gridMass
    rw [← h]
    congr 2
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [vertexNormPow_one_eq_sum_dens, sum_congr rfl fun x _ => hdens x, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  have := gridMass_le Hz hu
  rw [mul_inv, show (P : ℝ)⁻¹ * (rate F.u)⁻¹ * (P * gridMass P F.u) =
    gridMass P F.u / rate F.u by field_simp]
  rwa [div_le_iff₀ hu0]

open Classical in
/-- The error of a zero table. -/
theorem rootDistPow_zero_le {τ : RowTask P HP} (hu : τ.frame.u ≤ Hz.maxExponent)
    {T : Environment P 3 → ZMod P → ZMod P → ℝ} (hT : Shape τ T) :
    rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
      (τ.frame.Y (copyBase P HP) τ.frame.a) T 0 ≤ HP.K * tableCap HP * 16 := by
  classical
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hNu : (0 : ℝ) ≤ P * rate τ.frame.u := mul_nonneg hP.le (rate_pos _).le
  have hcap : (0 : ℝ) ≤ tableCap HP := zero_le_one.trans one_le_tableCap
  have h := rowNormPow_le_of_card_le (s := 4) (N := P) (u := rate τ.frame.u)
    (X := τ.frame.X (copyBase P HP)) (Y := τ.frame.Y (copyBase P HP) τ.frame.a) (by decide) hNu
    (B := tableCap HP ^ (4⁻¹ : ℝ)) (Real.rpow_nonneg hcap _) (K := HP.K)
    (Z := fun σ x y => T σ x y ^ (4⁻¹ : ℝ)) (fun σ x y => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hT.mem σ x y).1 _)]
      exact Real.rpow_le_rpow (hT.mem σ x y).1 (hT.mem σ x y).2 (by norm_num)) fun σ x _ => by
      refine le_trans (card_le_card fun y hy => ?_) (hT.row σ x)
      obtain ⟨hy₁, hy₂⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hy₁, fun h0 => hy₂ (by rw [h0, Real.zero_rpow (by norm_num)])⟩
  have hpow : (tableCap HP ^ (4⁻¹ : ℝ)) ^ 4 = tableCap HP := by
    have := Real.rpow_inv_natCast_pow hcap (n := 4) (by decide)
    simpa using this
  rw [hpow] at h
  refine (le_of_eq ?_).trans (h.trans (mul_le_mul_of_nonneg_left
    (vertexNormPow_one_le τ.frame _ hu) (by positivity)))
  unfold rootDistPow
  congr 1
  funext σ x y
  simp

open Classical in
/-- The error of a vector in the unit interval. -/
theorem vertexNormPow_unit_le (F : RowFrame P 3) (D : ZMod P) (hu : F.u ≤ Hz.maxExponent)
    {v : Environment P 3 → ZMod P → ℝ} (hv : ∀ σ x, |v σ x| ≤ 1) :
    vertexNormPow 4 P (rate F.u) (F.X D) v ≤ 16 := by
  classical
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hNu : (0 : ℝ) ≤ P * rate F.u := mul_nonneg hP.le (rate_pos _).le
  refine le_trans ?_ (vertexNormPow_one_le F D hu)
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
    (inv_nonneg.2 hNu)
  exact pow_le_pow_left₀ (abs_nonneg _) ((hv σ x).trans (by simp)) 4

/-! ### Ranks -/

section Ranks

variable (τ : RowTask P HP)

omit [Fact P.Prime] in
theorem rank_preparation (h : τ.prep = false) : τ.preparation.rank + 1 = τ.rank := by
  simp [RowTask.rank, RowTask.preparation, h]

omit [Fact P.Prime] in
theorem rank_direct (h : τ.kind ≠ .bin) (k : ℕ) : (τ.direct k).rank + 1 ≤ τ.rank := by
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> simp only [RowTask.rank, RowTask.direct, RowKind.depth, Bool.false_eq_true,
    ↓reduceIte] <;> first | exact (h rfl).elim | omega

omit [Fact P.Prime] in
theorem rank_right (h : τ.kind ≠ .bin) (k : ℕ) : (τ.right k).rank + 1 ≤ τ.rank :=
  rank_direct τ h k

omit [Fact P.Prime] in
theorem rank_left {κ : RowKind (Fin (HP.m + 1))} (hκ : τ.leftKind = some κ) :
    (τ.left κ).rank + 1 ≤ τ.rank := by
  have hk := HP.k_pos
  obtain ⟨F, l, κ', b⟩ := τ
  rcases κ' with _ | j | (_ | i) | (_ | i) | (_ | i) <;>
    simp only [RowTask.leftKind, RowKind.leftFactor, Option.some.injEq, reduceCtorEq] at hκ <;>
    subst hκ <;>
    simp only [RowTask.rank, RowTask.left, RowKind.depth, Bool.false_eq_true, ↓reduceIte] <;> omega

omit [Fact P.Prime] in
theorem rank_negative {j : Fin (HP.m + 1)} (hj : τ.kind = .copyBin j) :
    τ.negative.rank + 1 ≤ τ.rank := by
  have hk := HP.k_pos
  simp only [RowTask.rank, RowTask.negative, RowKind.depth, hj, Bool.false_eq_true, ↓reduceIte]
  omega

theorem rank_copy (hs : τ.stage ≠ 0) (k : ℕ) (i j : Fin (HP.m + 1)) :
    (τ.copy k i j).rank + 1 ≤ τ.rank := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have h : stageLag HP.k * τ.stage = stageLag HP.k * l + stageLag HP.k := by
    rw [hl, Nat.mul_succ]
  have h' : τ.stage - 1 = l := by omega
  simp only [RowTask.rank, RowTask.copy, RowKind.depth, h, h', Bool.false_eq_true, ↓reduceIte]
  unfold stageLag
  omega

omit [Fact P.Prime] in
theorem rank_weight (hs : τ.stage ≠ 0) {i : ℕ} (hi : i < HP.k) (F : RowFrame P 3) :
    (sourceDetector F (τ.stage - 1) i).rank HP.k + 1 ≤ τ.rank := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hs
  have h : stageLag HP.k * τ.stage = stageLag HP.k * l + stageLag HP.k := by
    rw [hl, Nat.mul_succ]
  have h' : τ.stage - 1 = l := by omega
  simp only [RowTask.rank, VecTask.rank, sourceDetector, h, h']
  unfold stageLag
  omega

omit [Fact P.Prime] in
theorem rank_multiplier {n : ℕ} (hn : τ.detectors = some n) {i : ℕ} (hi : i < n)
    (hv : τ.kind.Valid HP.k) (hb : τ.prep = false) :
    i < HP.k ∧ (terminalDetector τ.frame τ.stage i).rank HP.k + 1 ≤ τ.rank := by
  obtain ⟨F, l, κ, b⟩ := τ
  subst hb
  cases κ with
  | pilotCorr j =>
    obtain rfl : j + 1 = n := by simpa [RowTask.detectors] using hn
    have hj : j < HP.k := hv
    simp only [RowTask.rank, VecTask.rank, terminalDetector, RowKind.depth, Bool.false_eq_true,
      ↓reduceIte]
    omega
  | corr j =>
    obtain rfl : HP.k = n := by simpa [RowTask.detectors] using hn
    simp only [RowTask.rank, VecTask.rank, terminalDetector, RowKind.depth, Bool.false_eq_true,
      ↓reduceIte]
    omega
  | bin => simp [RowTask.detectors] at hn
  | copyBin j => simp [RowTask.detectors] at hn
  | score j => simp [RowTask.detectors] at hn

omit [Fact P.Prime] in
theorem one_le_rank : 1 ≤ τ.rank := by
  unfold RowTask.rank
  omega

end Ranks

/-! ### Errors of vectors of maxima -/

/-- The difference of two maxima is at most the sum of the differences. -/
theorem abs_maxVec_sub_le (f g : ℕ → ℝ) : ∀ n : ℕ,
    |Nat.rec (motive := fun _ => ℝ) 0 (fun i r => max r (f i)) n -
      Nat.rec (motive := fun _ => ℝ) 0 (fun i r => max r (g i)) n| ≤
      ∑ i ∈ range n, |f i - g i|
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact (abs_maxVec_sub_le f g n).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)

omit [Fact P.Prime] in
theorem maxVec_eq_rec (v : ℕ → Environment P 3 → ZMod P → ℝ) (n : ℕ) (σ : Environment P 3)
    (x : ZMod P) : maxVec v n σ x =
      Nat.rec (motive := fun _ => ℝ) 0 (fun i r => max r (v i σ x)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [maxVec, ih]

theorem detMax_eq_rec (l n : ℕ) (x : ZMod P) : B.detMax P l n x =
    Nat.rec (motive := fun _ => ℝ) 0 (fun i r => max r (B.detVec P l i x)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [HierarchyBase.detMax, ih]

open Classical in
/-- The error of a function of the maximum of vectors, if its fourth root is Lipschitz. -/
theorem vertexNormPow_max_le {N u : ℝ} (hNu : 0 ≤ N * u) {X : Environment P 3 → ZMod P → Prop}
    {f : ℝ → ℝ} {Lf : ℝ} (hLf : 0 ≤ Lf)
    (hf : ∀ a b, |f a ^ (4⁻¹ : ℝ) - f b ^ (4⁻¹ : ℝ)| ≤ Lf * |a - b|) {l n : ℕ}
    {v : ℕ → Environment P 3 → ZMod P → ℝ} {e : ℕ → ℝ} (he : ∀ i < n, 0 ≤ e i)
    (hv : ∀ i < n, vertexNormPow 4 N u X (fun σ x => B.detVec P l i x - v i σ x) ≤ e i ^ 4) :
    vertexNormPow 4 N u X (fun σ x =>
      f (B.detMax P l n x) ^ (4⁻¹ : ℝ) - f (maxVec v n σ x) ^ (4⁻¹ : ℝ)) ≤
      (Lf * ∑ i ∈ range n, e i) ^ 4 := by
  have hsum := vertexNormPow_sum_le_pow_sum (p := 4) (X := X) (by decide) hNu (range n)
    (fun i σ x => |B.detVec P l i x - v i σ x|) (fun _ => Lf) e (fun _ _ => hLf)
    (fun i hi => he i (mem_range.1 hi)) (fun i hi => by
      simpa only [vertexNormPow, abs_abs] using hv i (mem_range.1 hi))
  rw [← mul_sum] at hsum
  refine le_trans ?_ hsum
  unfold vertexNormPow
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ => ?_)
    (inv_nonneg.2 hNu)
  refine pow_le_pow_left₀ (abs_nonneg _) ((hf _ _).trans ?_) 4
  dsimp only
  rw [← mul_sum, abs_of_nonneg (mul_nonneg hLf (sum_nonneg fun _ _ => abs_nonneg _)),
    detMax_eq_rec, maxVec_eq_rec]
  exact mul_le_mul_of_nonneg_left (abs_maxVec_sub_le _ _ n) hLf

open Classical in
/-- A narrower mask of the same vertices, at another rate. -/
theorem vertexNormPow_change {N : ℝ} (hN : 0 < N) {u l : ℕ} {X X' : Environment P 3 → ZMod P → Prop}
    (hX : ∀ σ x, X σ x → X' σ x) (v : Environment P 3 → ZMod P → ℝ) {e : ℝ}
    (he : vertexNormPow 4 N (rate l) X' v ≤ e ^ 4) :
    vertexNormPow 4 N (rate u) X v ≤ ((2 : ℝ) ^ ((u : ℝ) - l) * e) ^ 4 := by
  have hu := rate_pos u
  have hl := rate_pos l
  have hrate : rate l / rate u = ((2 : ℝ) ^ ((u : ℝ) - l)) ^ 4 := by
    rw [← rate_div_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hl.le hu.le)]
    norm_num
  rw [mul_pow, ← hrate]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  unfold vertexNormPow
  rw [← mul_assoc]
  have hc : rate l / rate u * (N * rate l)⁻¹ = (N * rate u)⁻¹ := by field_simp
  rw [hc]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => ?_) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.2 ⟨mem_univ _,
    hX σ x (mem_filter.1 hx).2⟩) fun _ _ _ => by positivity

end Matrix.HierarchyParams.H4RankEnvironment
