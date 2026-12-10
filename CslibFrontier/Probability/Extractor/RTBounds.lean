/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Extractor.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Data.Finset.PaleyZygmund
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.Extractor.RTBounds.Basic
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radhakrishnan–Ta-Shma tight lower bounds for dispersers and seeded extractors

Non-asymptotic lower bounds for dispersers and seeded weak/strong randomness extractors following
Radhakrishnan and Ta-Shma [RadhakrishnanTaShma2000]:

1. **Disperser predicate and seed lower bound (`IsDisperser`, `isExtractor_isDisperser`,
   `disperser_choose_bound`, `disperser_seed_lower_bound`):**
   Every `(k, ε)`-extractor with `k ≤ log₂ K` is a `(K, ε)`-disperser, every `(K, ε)`-disperser
   satisfies `N * C(M - D, t) < K * C(M, t)` where `t = ⌊ε * M⌋₊ + 1`, and hence
   `D ≥ log (N / K) / (32 * ε)` when `1 ≤ ε * M`, `2 * D ≤ M`, and `2 * t ≤ M`.
2. **Extractor seed lower bound (`extractor_seed_lower_bound`,
   `strongExtractor_seed_lower_bound`):**
   Any `(k, ε)`-extractor with `k ≤ log₂ K`, `1 ≤ K`, `2 * K ≤ N`, `2 * D ≤ M`, and `0 < ε ≤ 1/16`
   satisfies `D ≥ log (N / K) / (864 * ε²)`. For a strong `(k, ε)`-extractor, applying the bound to
   `s ↦ (s, ext x s)` replaces `2 * D ≤ M` by `2 ≤ M`.
3. **Extractor entropy-loss lower bound (`extractor_entropy_loss_lower_bound`,
   `strongExtractor_entropy_loss_lower_bound`):**
   Any `(k, ε)`-extractor with `k ≤ log₂ K`, `131072 ≤ K`, `4 * K ≤ N`, `2 * D ≤ M`, and
   `0 < ε ≤ 1/2` satisfies `M ≤ 262144 * K * D * ε²` (logarithmic form
   `log₂ M ≤ log₂ K + log₂ D - 2 log₂ (1 / ε) + 18`), and a strong `(k, ε)`-extractor with
   `2 ≤ M` satisfies `M ≤ 262144 * K * ε²`.
4. **Seed-length sharpness (`weakExtractor_seed_passthrough`):**
   Outputting the seed (`ext x s = s`, so `M = D`) gives a `(0, 0)`-extractor, showing that `D < M`
   (such as `2 * D ≤ M`) is strictly necessary for weak extractor seed and entropy-loss bounds.

## Main definitions

* `Cslib.Probability.IsDisperser`: `(K, ε)`-dispersers.

## Main results

* `Cslib.Probability.isExtractor_isDisperser`: every `(k, ε)`-extractor with `k ≤ log₂ K` is a
  `(K, ε)`-disperser.
* `Cslib.Probability.disperser_choose_bound`, `Cslib.Probability.disperser_seed_lower_bound_t`,
  `Cslib.Probability.disperser_seed_lower_bound`: hypergeometric and logarithmic disperser seed
  lower bounds.
* `Cslib.Probability.weakExtractor_seed_passthrough`: sharpness witness with `M = D`.
* `Cslib.Probability.extractor_seed_lower_bound`,
  `Cslib.Probability.strongExtractor_seed_lower_bound`: seed lower bounds for weak and strong
  extractors.
* `Cslib.Probability.extractor_entropy_loss_lower_bound`,
  `Cslib.Probability.strongExtractor_entropy_loss_lower_bound`,
  `Cslib.Probability.extractor_entropy_loss_log_lower_bound`,
  `Cslib.Probability.strongExtractor_entropy_loss_log_lower_bound`,
  `Cslib.Probability.extractor_entropy_loss_log_lower_bound_of_real`,
  `Cslib.Probability.strongExtractor_entropy_loss_log_lower_bound_of_real`: polynomial and
  logarithmic entropy-loss lower bounds.

## References

* [J. Radhakrishnan, A. Ta-Shma, *Bounds for Dispersers, Extractors, and Depth-Two
  Superconcentrators*][RadhakrishnanTaShma2000]
-/

public section

namespace Cslib.Probability

open Cslib.BitString Cslib.Probability.PMF Cslib.Probability.RTBounds Finset
open scoped BigOperators

section Dispersers

variable {Input Seed Output : Type*}

open Classical in
/-- A **`(K, ε)`-disperser** [RadhakrishnanTaShma2000]: every set `A` of at least `K` inputs has
image of size at least `(1 - ε) * |Output|` under all seeds. -/
@[expose] def IsDisperser [Fintype Seed] [Fintype Output]
    (disp : Input → Seed → Output) (K : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Finset Input, K ≤ A.card →
    (1 - ε) * Fintype.card Output ≤ (A.biUnion fun x => Finset.univ.image (disp x)).card

open Classical in
private lemma abs_sum_sub_le_dist_finset [Fintype Output] (p q : PMF Output)
    (T : Finset Output) :
    |∑ y ∈ T, ((p y).toReal - (q y).toReal)| ≤ dist p q := by
  have h := abs_toOuterMeasure_toReal_sub_le_dist p q (T : Set Output)
  have hsum (r : PMF Output) :
      (r.toOuterMeasure (T : Set Output)).toReal = ∑ y ∈ T, (r y).toReal := by
    rw [toOuterMeasure_apply_toReal]
    simp only [Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum p, hsum q, ← Finset.sum_sub_distrib] at h
  exact h

/-- Every `(k, ε)`-extractor with `k ≤ log₂ K` (`1 ≤ K`) is a `(K, ε)`-disperser. -/
theorem isExtractor_isDisperser [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K) :
    IsDisperser ext K ε := by
  classical
  intro A hA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hent : k ≤ minEntropy (PMF.uniformOfFinset A hAne) := by
    rw [minEntropy_uniformOfFinset]
    exact hk.trans (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK)
      (by exact_mod_cast hA))
  let outDist := (PMF.uniformOfFinset A hAne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hdist : dist outDist (PMF.uniformOfFintype Output) ≤ ε := hext _ hent
  let S : Finset Output := A.biUnion fun x => Finset.univ.image (ext x)
  have hzero : ∀ y ∉ S, (outDist y).toReal = 0 := fun y hy => by
    have h0 : outDist y = 0 := by
      simp only [outDist, PMF.bind_apply, tsum_eq_zero_iff]
      intro x
      by_cases hx : x ∈ A
      · have hmap : ((PMF.uniformOfFintype Seed).map (ext x)) y = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro s
          have hne : y ≠ ext x s := fun heq =>
            hy (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
              ⟨s, Finset.mem_univ s, heq.symm⟩⟩)
          simp only [hne, ↓reduceIte]
        simp only [hmap, mul_zero]
      · simp only [PMF.uniformOfFinset_apply, hx, ↓reduceIte, zero_mul]
    simp only [h0, ENNReal.toReal_zero]
  have hsum_out : ∑ y ∈ S, (outDist y).toReal = 1 := by
    rw [← sum_toReal outDist]
    exact Finset.sum_subset (Finset.subset_univ S) fun y _ hy => hzero y hy
  have hlb := (le_abs_self _).trans ((abs_sum_sub_le_dist_finset outDist
    (PMF.uniformOfFintype Output) S).trans hdist)
  simp only [Finset.sum_sub_distrib, hsum_out, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Finset.sum_const, nsmul_eq_mul] at hlb
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have h1 : 1 - ε ≤ (S.card : ℝ) / Fintype.card Output := by
    rw [div_eq_mul_inv]; linarith
  exact (le_div_iff₀ hMpos).mp h1

open Classical in
private theorem disperser_avoid_card_lt [Fintype Input] [Fintype Seed] [Fintype Output]
    {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (T : Finset Output)
    (hT : T.card = ⌊ε * Fintype.card Output⌋₊ + 1) :
    (Finset.univ.filter fun x : Input =>
      Disjoint (Finset.univ.image (disp x)) T).card < K := by
  by_contra hge
  push Not at hge
  set A := Finset.univ.filter fun x : Input => Disjoint (Finset.univ.image (disp x)) T
  have hU := hdisp A hge
  set U := A.biUnion fun x => Finset.univ.image (disp x)
  have hdisj : Disjoint U T := by
    rw [Finset.disjoint_biUnion_left]
    exact fun x hx => (Finset.mem_filter.mp hx).2
  have hcard_le : U.card + T.card ≤ Fintype.card Output := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hlt_t : ε * Fintype.card Output < (T.card : ℝ) := by
    rw [hT]; push_cast; exact Nat.lt_floor_add_one (ε * Fintype.card Output)
  have hcard_leR : (U.card : ℝ) + T.card ≤ Fintype.card Output := by
    simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hcard_le
  dsimp only [U] at hcard_leR
  rw [sub_mul, one_mul] at hU
  linarith

/-- **Exact binomial disperser bound** [RadhakrishnanTaShma2000]:
any `(K, ε)`-disperser satisfies `N * C(M - D, t) < K * C(M, t)` where `t = ⌊ε * M⌋₊ + 1`. -/
theorem disperser_choose_bound [Fintype Input] [Fintype Seed] [Fintype Output]
    {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (htD : ⌊ε * Fintype.card Output⌋₊ + 1 + Fintype.card Seed ≤ Fintype.card Output) :
    Fintype.card Input *
        Nat.choose (Fintype.card Output - Fintype.card Seed) (⌊ε * Fintype.card Output⌋₊ + 1) <
      K * Nat.choose (Fintype.card Output) (⌊ε * Fintype.card Output⌋₊ + 1) := by
  classical
  set t := ⌊ε * Fintype.card Output⌋₊ + 1
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set P := (Finset.univ : Finset Output).powersetCard t
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos (by omega : t ≤ M)
  have hsum_lt :
      ∑ T ∈ P, (Finset.univ.filter fun x : Input =>
          Disjoint (Finset.univ.image (disp x)) T).card < K * Nat.choose M t := by
    calc ∑ T ∈ P, (Finset.univ.filter fun x : Input =>
            Disjoint (Finset.univ.image (disp x)) T).card
        < ∑ _T ∈ P, K := Finset.sum_lt_sum_of_nonempty hPne fun T hT =>
          disperser_avoid_card_lt hdisp T (Finset.mem_powersetCard.mp hT).2
      _ = K * Nat.choose M t := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]
  have hdouble :
      ∑ T ∈ P, (Finset.univ.filter fun x : Input =>
          Disjoint (Finset.univ.image (disp x)) T).card =
      ∑ x : Input, (P.filter fun T => Disjoint (Finset.univ.image (disp x)) T).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hrow_ge (x : Input) :
      Nat.choose (M - D) t ≤ (P.filter fun T => Disjoint (Finset.univ.image (disp x)) T).card := by
    set Nx := Finset.univ.image (disp x)
    have hNx_le : Nx.card ≤ D :=
      Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl, D])
    have hfilt : (P.filter fun T => Disjoint Nx T) = Nxᶜ.powersetCard t := by
      ext T
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_compl_iff_disjoint_left, and_comm]
    rw [hfilt, Finset.card_powersetCard, Finset.card_compl]
    exact Nat.choose_le_choose t (Nat.sub_le_sub_left hNx_le M)
  have hlb : Fintype.card Input * Nat.choose (M - D) t ≤
      ∑ x : Input, (P.filter fun T => Disjoint (Finset.univ.image (disp x)) T).card := by
    calc Fintype.card Input * Nat.choose (M - D) t
        = ∑ _x : Input, Nat.choose (M - D) t := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ x : Input, (P.filter fun T => Disjoint (Finset.univ.image (disp x)) T).card :=
        Finset.sum_le_sum fun x _ => hrow_ge x
  omega

/-- Non-asymptotic logarithmic seed lower bound for dispersers (`t`-form)
[RadhakrishnanTaShma2000], valid for all `0 < ε < 1`. -/
theorem disperser_seed_lower_bound_t [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (htM : 2 * (⌊ε * Fintype.card Output⌋₊ + 1) ≤ Fintype.card Output) :
    Real.log ((Fintype.card Input : ℝ) / K) <
      16 * (Fintype.card Seed : ℝ) * (⌊ε * Fintype.card Output⌋₊ + 1 : ℕ) /
        Fintype.card Output := by
  set t := ⌊ε * Fintype.card Output⌋₊ + 1
  set M := Fintype.card Output
  set D := Fintype.card Seed
  set N := Fintype.card Input
  have hch := disperser_choose_bound hdisp hε0 hε1 (by omega : t + D ≤ M)
  have hNpos : (0 : ℝ) < N := by cast_linarith [Fintype.card_pos (α := Input)]
  have hKpos_nat : 0 < K := by
    by_contra hK0
    push Not at hK0
    rw [Nat.le_zero.mp hK0, zero_mul] at hch
    exact Nat.not_lt_zero _ hch
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hKpos_nat
  have hden_pos : (0 : ℝ) < Nat.choose (M - D) t := by
    exact_mod_cast Nat.choose_pos (by omega : t ≤ M - D)
  have hratio_lt : (N : ℝ) / K < (Nat.choose M t : ℝ) / (Nat.choose (M - D) t : ℝ) := by
    rw [div_lt_div_iff₀ hKpos hden_pos]
    have hch' : N * Nat.choose (M - D) t < Nat.choose M t * K := by simpa only [mul_comm] using hch
    exact_mod_cast hch'
  have hexp := choose_div_choose_le_exp (by omega : 1 ≤ t) hDM htM
  have hlog := Real.log_lt_log (div_pos hNpos hKpos) (hratio_lt.trans_le hexp)
  rwa [Real.log_exp] at hlog

/-- Explicit non-asymptotic disperser seed lower bound `D ≥ log (N / K) / (32 * ε)`
[RadhakrishnanTaShma2000], when `1 ≤ ε * M`, `2 * D ≤ M`, and `2 * t ≤ M` (with
`t = ⌊ε * M⌋₊ + 1`). -/
theorem disperser_seed_lower_bound [Fintype Input] [Nonempty Input] [Fintype Seed]
    [Fintype Output] {disp : Input → Seed → Output} {K : ℕ} {ε : ℝ}
    (hdisp : IsDisperser disp K ε) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεM : 1 ≤ ε * Fintype.card Output)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (htM : 2 * (⌊ε * Fintype.card Output⌋₊ + 1) ≤ Fintype.card Output) :
    Real.log ((Fintype.card Input : ℝ) / K) / (32 * ε) ≤ Fintype.card Seed := by
  have hlt := disperser_seed_lower_bound_t hdisp hε0 hε1 hDM htM
  set M := Fintype.card Output
  set D := Fintype.card Seed
  have hMpos : (0 : ℝ) < M := by cast_linarith
  have ht_le : ((⌊ε * M⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * ε * M := by
    push_cast
    linarith [Nat.floor_le (show (0 : ℝ) ≤ ε * M by positivity)]
  have hupper : 16 * (D : ℝ) * (⌊ε * M⌋₊ + 1 : ℕ) / M ≤ 32 * ε * D := by
    rw [div_le_iff₀ hMpos]
    have hDnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith
  have hlog_le : Real.log ((Fintype.card Input : ℝ) / K) ≤ 32 * ε * D := hlt.le.trans hupper
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * ε)).mpr (by linarith)

/-- **Sharpness witness for weak extractors**: outputting the seed unchanged
(`ext x s = s`, with `Output = Seed`, so `M = D`) is a `(0, 0)`-extractor for any input space.
This shows `D < M` (such as `2 * D ≤ M`) is strictly necessary for weak extractor lower bounds. -/
theorem weakExtractor_seed_passthrough (Input Seed : Type*) [Fintype Seed] [Nonempty Seed] :
    IsExtractor (fun (_ : Input) (s : Seed) => s) 0 0 := by
  intro source _
  have heq : (source.bind fun _ => (PMF.uniformOfFintype Seed).map fun s => s) =
      PMF.uniformOfFintype Seed := by
    rw [show (fun s : Seed => s) = id from rfl, PMF.map_id, PMF.bind_const]
  rw [heq, dist_self]

end Dispersers

section SeedLowerBounds

variable {Input Seed Output : Type*}

private lemma extractor_radTest_sum_le [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    {A : Finset Input} (hA : K ≤ A.card) (r : Output → Bool) :
    |∑ x ∈ A, radTest ext x r| ≤ 2 * ε * A.card := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hent : k ≤ minEntropy (PMF.uniformOfFinset A hAne) := by
    rw [minEntropy_uniformOfFinset]
    exact hk.trans (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK)
      (by exact_mod_cast hA))
  set qA := (PMF.uniformOfFinset A hAne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hdist : dist qA (PMF.uniformOfFintype Output) ≤ ε := hext _ hent
  set T : Finset Output := Finset.univ.filter fun y => r y = false
  have hq_sub (y : Output) : (qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal =
      (A.card : ℝ)⁻¹ * ∑ x ∈ A, extBias ext x y := by
    rw [extDist_apply_toReal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
    simp only [extBias, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    field_simp [hA0]
  have hzero : ∑ y : Output, ((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
  have hT : ∑ y ∈ T, ((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal) =
      (1 / 2 : ℝ) * ∑ y : Output,
        ((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal) * signVal (r y) := by
    calc ∑ y ∈ T, ((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal)
        = ∑ y : Output, if y ∈ T then
            (qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      _ = (1 / 2 : ℝ) * ∑ y : Output,
            (((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal) * signVal (r y) +
              ((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          cases hy : r y <;> simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hy,
            ↓reduceIte, Bool.true_eq_false, signVal_false, signVal_true] <;> ring
      _ = (1 / 2 : ℝ) * ∑ y : Output,
            ((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal) * signVal (r y) := by
          rw [Finset.sum_add_distrib, hzero, add_zero]
  have hgap : ∑ y ∈ T, ((qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal) =
      (2 * (A.card : ℝ))⁻¹ * ∑ x ∈ A, radTest ext x r := by
    rw [hT]
    simp_rw [hq_sub, radTest, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have habs := (abs_sum_sub_le_dist_finset qA (PMF.uniformOfFintype Output) T).trans hdist
  rw [hgap, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (A.card : ℝ))⁻¹)] at habs
  have h2A : (0 : ℝ) < 2 * A.card := by cast_linarith [hAne.card_pos]
  have hmul := mul_le_mul_of_nonneg_left habs h2A.le
  rw [← mul_assoc, mul_inv_cancel₀ h2A.ne', one_mul] at hmul
  linarith

private lemma extractor_sum_abs_radTest_le [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (r : Output → Bool) :
    ∑ x : Input, |radTest ext x r| ≤ 6 * ε * Fintype.card Input := by
  set P := Finset.univ.filter fun x : Input => 0 ≤ radTest ext x r
  set Q := Finset.univ.filter fun x : Input => ¬0 ≤ radTest ext x r
  have hPQ_card : P.card + Q.card = Fintype.card Input := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  set Spos := ∑ x ∈ P, radTest ext x r
  set Sneg := ∑ x ∈ Q, (-radTest ext x r)
  have hSneg_nn : 0 ≤ Sneg := Finset.sum_nonneg fun x hx => by
    have := not_le.mp (Finset.mem_filter.mp hx).2; linarith
  have habs_sum : ∑ x : Input, |radTest ext x r| = Spos + Sneg := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Input => 0 ≤ radTest ext x r) (fun x => |radTest ext x r|)
    have h1 : ∑ x ∈ P, |radTest ext x r| = Spos :=
      Finset.sum_congr rfl fun x hx => abs_of_nonneg (Finset.mem_filter.mp hx).2
    have h2 : ∑ x ∈ Q, |radTest ext x r| = Sneg :=
      Finset.sum_congr rfl fun x hx => abs_of_neg (not_le.mp (Finset.mem_filter.mp hx).2)
    linarith
  have hdiff_sum : ∑ x : Input, radTest ext x r = Spos - Sneg := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Input => 0 ≤ radTest ext x r) (fun x => radTest ext x r)
    have hneg : ∑ x ∈ Q, radTest ext x r = -Sneg := by
      simp only [Sneg, Finset.sum_neg_distrib, neg_neg]
    linarith
  have hall := extractor_radTest_sum_le hext hK hk
    (by simp only [Finset.card_univ]; omega : K ≤ (Finset.univ : Finset Input).card) r
  simp only [Finset.card_univ] at hall; rw [hdiff_sum] at hall
  have hall_b := abs_le.mp hall
  have hε_nn : 0 ≤ ε := by
    have hN : (0 : ℝ) < Fintype.card Input := by cast_linarith
    nlinarith [abs_nonneg (Spos - Sneg)]
  by_cases hP : K ≤ P.card
  · have hPb := (abs_le.mp (extractor_radTest_sum_le hext hK hk hP r)).2
    have hPle : (P.card : ℝ) ≤ Fintype.card Input := by exact_mod_cast Finset.card_le_univ P
    nlinarith
  · have hQ : K ≤ Q.card := by omega
    have hQb := extractor_radTest_sum_le hext hK hk hQ r
    have hQle : (Q.card : ℝ) ≤ Fintype.card Input := by exact_mod_cast Finset.card_le_univ Q
    have h1 : |∑ x ∈ Q, radTest ext x r| = Sneg := by
      rw [show ∑ x ∈ Q, radTest ext x r = -Sneg by
          simp only [Sneg, Finset.sum_neg_distrib, neg_neg],
        abs_neg, abs_of_nonneg hSneg_nn]
    rw [h1] at hQb; nlinarith

private lemma extBias_sq_sum_ge [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) :
    (2 * (Fintype.card Seed : ℝ))⁻¹ ≤ ∑ y : Output, (extBias ext x y) ^ 2 := by
  have hid : ∑ y : Output, (extBias ext x y) ^ 2 =
      (∑ y : Output, (extProb ext x y) ^ 2) - (Fintype.card Output : ℝ)⁻¹ := by
    have hexp (y : Output) : (extBias ext x y) ^ 2 =
        (extProb ext x y) ^ 2 - 2 * (Fintype.card Output : ℝ)⁻¹ * extProb ext x y +
          ((Fintype.card Output : ℝ)⁻¹) ^ 2 := by dsimp [extBias]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_extProb,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hM0 : (Fintype.card Output : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hM0]; ring
  set Sx : Finset Output := Finset.univ.image (ext x)
  have hSx_card : (Sx.card : ℝ) ≤ Fintype.card Seed := by
    exact_mod_cast Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl])
  have hsupp : ∑ y ∈ Sx, extProb ext x y = 1 := sum_extProb_image ext x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sx (fun _ => (1 : ℝ)) (fun y => extProb ext x y)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsupp] at hcs
  have hsub : ∑ y ∈ Sx, (extProb ext x y) ^ 2 ≤ ∑ y : Output, (extProb ext x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sx) fun _ _ _ => sq_nonneg _
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hp2_ge : (Fintype.card Seed : ℝ)⁻¹ ≤ ∑ y : Output, (extProb ext x y) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hDpos]
    calc (1 : ℝ) ≤ (Sx.card : ℝ) * ∑ y ∈ Sx, (extProb ext x y) ^ 2 := hcs
      _ ≤ (Fintype.card Seed : ℝ) * ∑ y : Output, (extProb ext x y) ^ 2 :=
          mul_le_mul hSx_card hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) hDpos.le
  have hMinv : (Fintype.card Output : ℝ)⁻¹ ≤ (2 * (Fintype.card Seed : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast hDM)
  have hhalf : (2 * (Fintype.card Seed : ℝ))⁻¹ =
      (Fintype.card Seed : ℝ)⁻¹ - (2 * (Fintype.card Seed : ℝ))⁻¹ := by
    field_simp [hDpos.ne']; ring
  linarith

private lemma extractor_one_le_mul_eps_sq [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) :
    1 ≤ 144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
  classical
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith
  have hkh (x : Input) : (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤
      ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
        |radTest ext x r| := by
    have hkk := expect_norm_sum_sq_le_two_mul_sq (V := ℝ) (extBias ext x)
    have hm2 : 𝔼 r : Output → Bool, (radTest ext x r) ^ 2 = ∑ y, (extBias ext x y) ^ 2 :=
      expect_sq_sum_mul_signVal (extBias ext x)
    have hnorm (r : Output → Bool) :
        ‖∑ y, signVal (r y) • extBias ext x y‖ = |radTest ext x r| := by
      rw [Real.norm_eq_abs, radTest]
      congr 1; exact Finset.sum_congr rfl fun y _ => by rw [smul_eq_mul, mul_comm]
    simp_rw [hnorm, ← Real.sqrt_sq_eq_abs, Real.sq_sqrt (sq_nonneg _)] at hkk
    rw [hm2] at hkk
    simp_rw [Real.sqrt_sq_eq_abs] at hkk
    have hexp := sum_uniformOfFintype_toReal_mul (fun r : Output → Bool => |radTest ext x r|)
    rw [← hexp] at hkk
    set L := ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
      |radTest ext x r|
    have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have h2 := extBias_sq_sum_ge ext x hDM
    have hsq : ((Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹) ^ 2 ≤ L ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by positivity),
        show (4 : ℝ) * Fintype.card Seed = 2 * (2 * Fintype.card Seed) by ring, mul_inv]
      linarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hL] at h1
  have havg : (Fintype.card Input : ℝ) * (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤
      6 * ε * Fintype.card Input := by
    calc (Fintype.card Input : ℝ) * (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹
        = ∑ _x : Input, (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ x : Input, ∑ r : Output → Bool,
            ((PMF.uniformOfFintype (Output → Bool)) r).toReal * |radTest ext x r| :=
          Finset.sum_le_sum fun x _ => hkh x
      _ = ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
            ∑ x : Input, |radTest ext x r| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
            (6 * ε * Fintype.card Input) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (extractor_sum_abs_radTest_le hext hK hk hKN r)
              ENNReal.toReal_nonneg
      _ = 6 * ε * Fintype.card Input := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hinv_le : (Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹ ≤ 6 * ε := by nlinarith
  have hsq : ((Real.sqrt (4 * (Fintype.card Seed : ℝ)))⁻¹) ^ 2 ≤ (6 * ε) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv_le 2
  rw [inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * Fintype.card Seed)] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * Fintype.card Seed)
  rw [mul_inv_cancel₀ (by positivity : (4 : ℝ) * Fintype.card Seed ≠ 0)] at hmul
  linarith

private lemma radTest_tail_large_var [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) {ε : ℝ} (hε0 : 0 < ε)
    (hV : 8 * ε ^ 2 ≤ ∑ y : Output, (extBias ext x y) ^ 2) :
    (1 / 24 : ℝ) ≤ ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
      ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
  have hm2 : 𝔼 r : Output → Bool, (radTest ext x r) ^ 2 = ∑ y, (extBias ext x y) ^ 2 :=
    expect_sq_sum_mul_signVal (extBias ext x)
  have hm4 : 𝔼 r : Output → Bool, ((radTest ext x r) ^ 2) ^ 2 ≤
      3 * (∑ y, (extBias ext x y) ^ 2) ^ 2 := by
    simpa only [radTest, ← pow_mul] using expect_sum_mul_signVal_pow_four_le (extBias ext x)
  have hpz := Fintype.sq_one_sub_mul_expect_le_dens_mul_expect_sq (ι := Output → Bool)
    (f := fun r => (radTest ext x r) ^ 2) (fun _ => sq_nonneg _) (θ := 1 / 2)
    (by norm_num) (by norm_num)
  rw [hm2] at hpz
  set V := ∑ y : Output, (extBias ext x y) ^ 2
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity : (0 : ℝ) < 8 * ε ^ 2) hV
  have hd_ge : (1 / 12 : ℝ) ≤ ((Finset.univ.filter
      fun r : Output → Bool => (1 / 2) * V < (radTest ext x r) ^ 2).dens : ℝ) := by
    have hmul : ((1 - 1 / 2 : ℝ) * V) ^ 2 ≤ ((Finset.univ.filter
        fun r : Output → Bool => (1 / 2) * V < (radTest ext x r) ^ 2).dens : ℝ) *
        (3 * V ^ 2) := hpz.trans (mul_le_mul_of_nonneg_left hm4 (by positivity))
    have hV2 : 0 < V ^ 2 := sq_pos_of_pos hVpos
    nlinarith
  have hdens_eq (S : Finset (Output → Bool)) : (S.dens : ℝ) =
      ∑ r ∈ S, ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
    simp_rw [PMF.uniformOfFintype_apply]
    rw [Finset.nnratCast_dens, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [hdens_eq] at hd_ge
  set Gpos := Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r)
  set Gneg := Finset.univ.filter (fun r : Output → Bool => radTest ext x r < -(2 * ε))
  have hsub : Finset.univ.filter (fun r : Output → Bool => (1 / 2) * V < (radTest ext x r) ^ 2) ⊆
      Gpos ∪ Gneg := by
    intro r hr
    have hgt : (2 * ε) ^ 2 < (radTest ext x r) ^ 2 := by
      have := (Finset.mem_filter.mp hr).2; linarith
    have habs : 2 * ε < |radTest ext x r| := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * ε), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    rcases lt_abs.mp habs with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hdisj : Disjoint Gpos Gneg := by rw [Finset.disjoint_filter]; intro r _ h1 h2; linarith
  have hsym : ∑ r ∈ Gneg, ((PMF.uniformOfFintype (Output → Bool)) r).toReal =
      ∑ r ∈ Gpos, ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
    let negR : (Output → Bool) → (Output → Bool) := fun r y => !(r y)
    have hinv : Function.Involutive negR := fun r => by ext y; simp only [negR, Bool.not_not]
    have hrad_neg (r : Output → Bool) : radTest ext x (negR r) = -radTest ext x r := by
      simp only [radTest, negR, signVal_not, mul_neg, Finset.sum_neg_distrib]
    refine Finset.sum_nbij negR (fun r hr => ?_) (fun _ _ _ _ h => hinv.injective h)
      (fun r hr => ⟨negR r, ?_, hinv r⟩) (fun _ _ => by simp only [PMF.uniformOfFintype_apply])
    · simp only [Gpos, Gneg, Finset.mem_filter, Finset.mem_univ, true_and, hrad_neg] at hr ⊢
      linarith
    · simp only [Gpos, Gneg, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        hrad_neg] at hr ⊢
      linarith
  have hle := hd_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    ENNReal.toReal_nonneg)
  rw [Finset.sum_union hdisj, hsym] at hle
  linarith

private lemma radTest_tilted_mean_eq [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (x : Input) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    let Sx : Finset Output := Finset.univ.image (ext x)
    let q : Output → unitInterval := fun y =>
      ⟨if y ∈ Sx then 1 / 2 - 6 * ε else 1 / 2, by split_ifs <;> constructor <;> linarith⟩
    ∑ r : Output → Bool, ((PMF.pi fun y => PMF.coin (q y)) r).toReal * radTest ext x r =
      ∑ y : Output, extBias ext x y * (if y ∈ Sx then 12 * ε else 0) := by
  intro Sx q
  have hmean_y (y : Output) : ∑ b : Bool, (PMF.coin (q y) b).toReal * signVal b =
      if y ∈ Sx then 12 * ε else 0 := by
    rw [Fintype.sum_bool]
    by_cases hy : y ∈ Sx <;> simp only [hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true,
      signVal_false, Bool.false_eq_true, q] <;> ring
  change ∑ r, ((PMF.pi fun y => PMF.coin (q y)) r).toReal *
    ∑ y, extBias ext x y * signVal (r y) = _
  rw [sum_pi_mul_sum (fun y => PMF.coin (q y)) (fun y b => extBias ext x y * signVal b)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hmean_y y, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

private lemma radTest_tilted_mean_var [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    let Sx : Finset Output := Finset.univ.image (ext x)
    let q : Output → unitInterval := fun y =>
      ⟨if y ∈ Sx then 1 / 2 - 6 * ε else 1 / 2, by split_ifs <;> constructor <;> linarith⟩
    let Q := PMF.pi fun y => PMF.coin (q y)
    let μ := ∑ r : Output → Bool, (Q r).toReal * radTest ext x r
    6 * ε ≤ μ ∧ ∑ r : Output → Bool, (Q r).toReal * (radTest ext x r - μ) ^ 2 ≤
      ∑ y : Output, (extBias ext x y) ^ 2 := by
  intro Sx q Q μ
  have hμ_sum : μ = ∑ y : Output, extBias ext x y * (if y ∈ Sx then 12 * ε else 0) :=
    radTest_tilted_mean_eq ext x hε0 hε1
  have hmean_ge : 6 * ε ≤ μ := by
    have hsupp : ∑ y ∈ Sx, extProb ext x y = 1 := sum_extProb_image ext x
    have hμ_eq : μ = 12 * ε * (1 - (Sx.card : ℝ) / Fintype.card Output) := by
      rw [hμ_sum]
      have hite (y : Output) : extBias ext x y * (if y ∈ Sx then 12 * ε else 0) =
          if y ∈ Sx then 12 * ε * extBias ext x y else 0 := by split_ifs <;> ring
      simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : Finset.univ.filter (· ∈ Sx) = Sx := by ext y; simp
      rw [hfilt, ← Finset.mul_sum]
      simp only [extBias, Finset.sum_sub_distrib, hsupp, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    rw [hμ_eq]
    have hSx_le : (Sx.card : ℝ) ≤ Fintype.card Seed := by
      exact_mod_cast Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl])
    have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
    have hfrac : (Sx.card : ℝ) / Fintype.card Output ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]; cast_linarith
    nlinarith
  refine ⟨hmean_ge, ?_⟩
  let f : Output → Bool → ℝ := fun y b =>
    extBias ext x y * (signVal b - (if y ∈ Sx then 12 * ε else 0))
  have hfm (y : Output) : ∑ b : Bool, (PMF.coin (q y) b).toReal * f y b = 0 := by
    rw [Fintype.sum_bool]
    by_cases hy : y ∈ Sx <;> simp only [f, hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true,
      signVal_false, Bool.false_eq_true, q] <;> ring
  have hdiff (r : Output → Bool) : radTest ext x r - μ = ∑ y, f y (r y) := by
    rw [hμ_sum, radTest, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by dsimp [f]; ring
  simp_rw [hdiff]
  rw [sum_pi_mul_sq_sum (fun y => PMF.coin (q y)) f hfm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Fintype.sum_bool]
  by_cases hy : y ∈ Sx
  · simp only [f, hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true, signVal_false, q,
      Bool.false_eq_true]
    have hfac :
        (1 / 2 - 6 * ε) * (extBias ext x y * (-1 - 12 * ε)) ^ 2 +
          (1 - (1 / 2 - 6 * ε)) * (extBias ext x y * (1 - 12 * ε)) ^ 2 =
        (extBias ext x y) ^ 2 * (1 - 144 * ε ^ 2) := by ring
    rw [hfac]; nlinarith [sq_nonneg (extBias ext x y), sq_nonneg ε]
  · simp only [f, hy, ↓reduceIte, PMF.coin_apply_toReal, signVal_true, signVal_false, q,
      Bool.false_eq_true]
    linarith [show (1 / 2 : ℝ) * (extBias ext x y * (-1 - 0)) ^ 2 +
        (1 - 1 / 2) * (extBias ext x y * (1 - 0)) ^ 2 = (extBias ext x y) ^ 2 by ring]

private lemma radTest_tilted_prob_ge_half [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hV : ∑ y : Output, (extBias ext x y) ^ 2 < 8 * ε ^ 2) :
    let Sx : Finset Output := Finset.univ.image (ext x)
    let q : Output → unitInterval := fun y =>
      ⟨if y ∈ Sx then 1 / 2 - 6 * ε else 1 / 2, by split_ifs <;> constructor <;> linarith⟩
    (1 / 2 : ℝ) ≤ ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
      ((PMF.pi fun y => PMF.coin (q y)) r).toReal := by
  intro Sx q
  set Q := PMF.pi fun y => PMF.coin (q y)
  set μ := ∑ r : Output → Bool, (Q r).toReal * radTest ext x r
  obtain ⟨hmean_ge, hvar⟩ := radTest_tilted_mean_var ext x hDM hε0 hε1
  set E := Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r)
  have hbad : (16 * ε ^ 2) * ∑ r ∈ Eᶜ, (Q r).toReal ≤
      ∑ r : Output → Bool, (Q r).toReal * (radTest ext x r - μ) ^ 2 := by
    calc (16 * ε ^ 2) * ∑ r ∈ Eᶜ, (Q r).toReal
        = ∑ r ∈ Eᶜ, (Q r).toReal * (16 * ε ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ r ∈ Eᶜ, (Q r).toReal * (radTest ext x r - μ) ^ 2 := by
          refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hle : radTest ext x r ≤ 2 * ε := by
            have := Finset.mem_compl.mp hr; simpa [E] using this
          nlinarith
      _ ≤ ∑ r : Output → Bool, (Q r).toReal * (radTest ext x r - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hcompl_lt : ∑ r ∈ Eᶜ, (Q r).toReal < 1 / 2 := by
    have h16 : 0 < 16 * ε ^ 2 := by positivity
    nlinarith
  have htot : ∑ r ∈ E, (Q r).toReal + ∑ r ∈ Eᶜ, (Q r).toReal = 1 := by
    rw [Finset.sum_add_sum_compl, sum_toReal]
  linarith

private lemma radTest_tail_small_var [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] [DecidableEq Output] (ext : Input → Seed → Output) (x : Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hV : ∑ y : Output, (extBias ext x y) ^ 2 < 8 * ε ^ 2) :
    (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
      ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
        ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
  set Sx : Finset Output := Finset.univ.image (ext x)
  let q : Output → unitInterval := fun y =>
    ⟨if y ∈ Sx then 1 / 2 - 6 * ε else 1 / 2, by split_ifs <;> constructor <;> linarith⟩
  set Q := PMF.pi fun y => PMF.coin (q y)
  set P := PMF.uniformOfFintype (Output → Bool)
  set E := Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r)
  have hQE : (1 / 2 : ℝ) ≤ ∑ r ∈ E, (Q r).toReal :=
    radTest_tilted_prob_ge_half ext x hDM hε0 hε1 hV
  have hsupp : Q.support ⊆ P.support := fun r _ => PMF.mem_support_uniformOfFintype r
  have hkl : ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal) ≤
      144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
    have h1 := kl_pi_coin_uniform Sx (δ := 6 * ε) (by linarith) (by linarith)
    have hSx_le : (Sx.card : ℝ) ≤ Fintype.card Seed := by
      exact_mod_cast Finset.card_image_le.trans (by simp only [Finset.card_univ, le_refl])
    calc ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)
        ≤ 4 * Sx.card * (6 * ε) ^ 2 := h1
      _ ≤ 4 * (Fintype.card Seed : ℝ) * (6 * ε) ^ 2 := by gcongr
      _ = 144 * (Fintype.card Seed : ℝ) * ε ^ 2 := by ring
  have hcm := kl_change_of_measure_lower Q P hsupp E hQE
  have hexp_mono : Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
      Real.exp (-2 * ∑ r, (Q r).toReal * Real.log ((Q r).toReal / (P r).toReal)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h124 : (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
      (1 / 4 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) := by
    have : 0 ≤ Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) := (Real.exp_pos _).le
    linarith
  exact h124.trans ((mul_le_mul_of_nonneg_left hexp_mono (by norm_num)).trans hcm)

private lemma extractor_double_count_lt [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    (Fintype.card Input : ℝ) *
        ((1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2)) < K := by
  classical
  have htail (x : Input) :
      (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤
        ∑ r ∈ Finset.univ.filter (fun r : Output → Bool => 2 * ε < radTest ext x r),
          ((PMF.uniformOfFintype (Output → Bool)) r).toReal := by
    by_cases hV : 8 * ε ^ 2 ≤ ∑ y : Output, (extBias ext x y) ^ 2
    · have hexp_le : Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hnn : 0 ≤ 288 * (Fintype.card Seed : ℝ) * ε ^ 2 := by positivity
        linarith
      calc (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2)
          ≤ 1 / 24 := by linarith
        _ ≤ _ := radTest_tail_large_var ext x hε0 hV
    · push Not at hV
      exact radTest_tail_small_var ext x hDM hε0 hε1 hV
  have hbad_lt (r : Output → Bool) :
      ((Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r).card : ℝ) < K := by
    set A := Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r
    by_contra hge; push Not at hge
    have hA_nat : K ≤ A.card := by exact_mod_cast hge
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hup := extractor_radTest_sum_le hext hK hk hA_nat r
    have hlo : 2 * ε * A.card < ∑ x ∈ A, radTest ext x r := by
      calc 2 * ε * A.card = ∑ _x ∈ A, (2 * ε) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ < ∑ x ∈ A, radTest ext x r :=
            Finset.sum_lt_sum_of_nonempty hAne fun x hx => (Finset.mem_filter.mp hx).2
    linarith [(abs_le.mp hup).2]
  calc (Fintype.card Input : ℝ) *
          ((1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2))
      = ∑ _x : Input, (1 / 24 : ℝ) * Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ x : Input, ∑ r ∈ Finset.univ.filter
          (fun r : Output → Bool => 2 * ε < radTest ext x r),
          ((PMF.uniformOfFintype (Output → Bool)) r).toReal :=
        Finset.sum_le_sum fun x _ => htail x
    _ = ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal *
          ((Finset.univ.filter fun x : Input => 2 * ε < radTest ext x r).card : ℝ) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by
          split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
    _ < ∑ r : Output → Bool, ((PMF.uniformOfFintype (Output → Bool)) r).toReal * K :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ =>
          mul_lt_mul_of_pos_left (hbad_lt r) (by simp [PMF.uniformOfFintype_apply])
    _ = K := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-- Explicit non-asymptotic seed lower bound `D ≥ log (N / K) / (864 * ε²)` for any
`(k, ε)`-extractor [RadhakrishnanTaShma2000] with `k ≤ log₂ K`, `1 ≤ K`, `2 * K ≤ N`, `2 * D ≤ M`,
and `0 < ε ≤ 1 / 16`. -/
theorem extractor_seed_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  classical
  have h1 := extractor_one_le_mul_eps_sq hext hK hk hKN hDM
  have hdouble := extractor_double_count_lt hext hK hk hDM hε0 hε1
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith
  have hNK_lt : (Fintype.card Input : ℝ) / K <
      24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2) := by
    rw [div_lt_iff₀ hKpos]
    have hexp_inv : Real.exp (-288 * (Fintype.card Seed : ℝ) * ε ^ 2) =
        (Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_inv] at hdouble
    have hepos := Real.exp_pos (288 * (Fintype.card Seed : ℝ) * ε ^ 2)
    have hmul := mul_lt_mul_of_pos_right hdouble
      (show 0 < 24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2) by positivity)
    have hlhs : (Fintype.card Input : ℝ) * ((1 / 24 : ℝ) *
        (Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2))⁻¹) *
        (24 * Real.exp (288 * (Fintype.card Seed : ℝ) * ε ^ 2)) = Fintype.card Input := by
      field_simp [hepos.ne']
    linarith
  have hlog_lt : Real.log ((Fintype.card Input : ℝ) / K) <
      Real.log 24 + 288 * (Fintype.card Seed : ℝ) * ε ^ 2 := by
    have h := Real.log_lt_log (div_pos hNpos hKpos) hNK_lt
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
  have hlog24 : Real.log 24 < 4 := by
    have he : (5 / 2 : ℝ) < Real.exp 1 := (by norm_num : (5 / 2 : ℝ) < 2.7182818283).trans
      Real.exp_one_gt_d9
    have h24 : (24 : ℝ) < Real.exp 4 := by
      calc (24 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h24
  have hbound : Real.log ((Fintype.card Input : ℝ) / K) ≤
      864 * (Fintype.card Seed : ℝ) * ε ^ 2 := by linarith
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 864 * ε ^ 2)).mpr (by linarith)

/-- Explicit non-asymptotic seed lower bound `D ≥ log (N / K) / (864 * ε²)` for any strong
`(k, ε)`-extractor [RadhakrishnanTaShma2000] with `2 ≤ |Output|`, `k ≤ log₂ K`, `1 ≤ K`,
`2 * K ≤ N`, and `0 < ε ≤ 1 / 16`. -/
theorem strongExtractor_seed_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsStrongExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 2 * K ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    Real.log ((Fintype.card Input : ℝ) / K) / (864 * ε ^ 2) ≤ Fintype.card Seed := by
  have hDM : 2 * Fintype.card Seed ≤ Fintype.card (Seed × Output) := by
    rw [Fintype.card_prod, mul_comm (Fintype.card Seed)]
    exact Nat.mul_le_mul_right _ hM
  exact extractor_seed_lower_bound (ext := fun x s => (s, ext x s)) hext hK hk hKN hDM hε0 hε1

end SeedLowerBounds

section EntropyLossBounds

variable {Input Seed Output : Type*}

private lemma extractor_output_le_two_mul [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 2 * K * Fintype.card Seed := by
  classical
  have hdisp := isExtractor_isDisperser hext hK hk
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (by simpa only [Finset.card_univ] using hKN : K ≤ (Finset.univ : Finset Input).card)
  have hlb := hdisp A hAcard.ge
  have hub_nat : (A.biUnion fun x => Finset.univ.image (ext x)).card ≤ K * Fintype.card Seed := by
    calc (A.biUnion fun x => Finset.univ.image (ext x)).card
        ≤ ∑ x ∈ A, (Finset.univ.image (ext x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ A, Fintype.card Seed :=
          Finset.sum_le_sum fun x _ => Finset.card_image_le.trans
            (by simp only [Finset.card_univ, le_refl])
      _ = K * Fintype.card Seed := by rw [Finset.sum_const, hAcard, smul_eq_mul]
  have hub : ((A.biUnion fun x => Finset.univ.image (ext x)).card : ℝ) ≤ K * Fintype.card Seed := by
    exact_mod_cast hub_nat
  have hMnn : (0 : ℝ) ≤ Fintype.card Output := Nat.cast_nonneg _
  nlinarith

private lemma sum_abs_subsetDev_le [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K) (hε0 : 0 < ε)
    (f : Input → Bool) :
    ∑ y : Output, |subsetDev ext y f| ≤
      2 * ε * Fintype.card Seed * (∑ x : Input, bitVal ℝ (f x)) +
        (if (Finset.univ.filter fun x => f x = true).card < K then
          2 * (Fintype.card Seed : ℝ) * K else 0) := by
  classical
  set A := Finset.univ.filter fun x : Input => f x = true
  have hAcard : (∑ x : Input, bitVal ℝ (f x)) = (A.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ => by
      cases f x <;> simp only [bitVal_true, bitVal_false] <;> norm_num
  by_cases hlt : A.card < K
  · rw [ite_eq_left hlt]
    have htri := sum_abs_subsetDev_le_trivial ext f
    have hAle : (A.card : ℝ) ≤ K := by exact_mod_cast hlt.le
    have hnn : 0 ≤ 2 * ε * Fintype.card Seed * ∑ x : Input, bitVal ℝ (f x) := by
      rw [hAcard]; positivity
    have hDnn : (0 : ℝ) ≤ Fintype.card Seed := Nat.cast_nonneg _
    nlinarith
  · rw [ite_eq_right hlt, add_zero, hAcard]
    have hAge : K ≤ A.card := Nat.le_of_not_lt hlt
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hent : k ≤ minEntropy (PMF.uniformOfFinset A hAne) := by
      rw [minEntropy_uniformOfFinset]
      exact hk.trans (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK)
        (by exact_mod_cast hAge))
    set qA := (PMF.uniformOfFinset A hAne).bind fun x =>
      (PMF.uniformOfFintype Seed).map fun s => ext x s
    have hdist : dist qA (PMF.uniformOfFintype Output) ≤ ε := hext _ hent
    have hAD : (0 : ℝ) < (A.card : ℝ) * Fintype.card Seed :=
      mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    have hscale (y : Output) : |subsetDev ext y f| =
        ((A.card : ℝ) * Fintype.card Seed) *
          |(qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal| := by
      rw [subsetDev_eq_sum_filter, extDist_apply_toReal, PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ← abs_of_pos hAD, ← abs_mul]
      congr 1
      have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
      have hD0 : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [extProb, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      field_simp [hA0, hD0]; dsimp only [A]; ring
    simp_rw [hscale, ← Finset.mul_sum]
    have hsum_eq : ∑ y : Output, |(qA y).toReal - ((PMF.uniformOfFintype Output) y).toReal| =
        2 * dist qA (PMF.uniformOfFintype Output) := by rw [dist_eq]; ring
    rw [hsum_eq]; nlinarith

private lemma entropyLoss_upper_expectation [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hε0 : 0 < ε) :
    let p : unitInterval := ⟨(2 * (K : ℝ)) / Fintype.card Input, by
      have hN : (4 * K : ℝ) ≤ Fintype.card Input := by exact_mod_cast hKN
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        ∑ y : Output, |subsetDev ext y f| ≤
      4 * ε * Fintype.card Seed * K + 4 * Fintype.card Seed := by
  intro p
  set π := PMF.pi fun _ : Input => PMF.coin p
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith
  have hpN : (p : ℝ) * Fintype.card Input = 2 * K := by dsimp [p]; field_simp [hNpos.ne']
  have hmean : ∑ f : Input → Bool, (π f).toReal * ∑ x : Input, bitVal ℝ (f x) = 2 * K := by
    have h := sum_pi_coin_bitVal_mean p (fun _ : Input => (1 : ℝ))
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [h, hpN]
  have hprob_le := bernoulli_card_lt_half_mean_prob (Input := Input) hK hKN
  calc ∑ f, (π f).toReal * ∑ y : Output, |subsetDev ext y f|
      ≤ ∑ f, (π f).toReal * (2 * ε * Fintype.card Seed * (∑ x : Input, bitVal ℝ (f x)) +
          (if (Finset.univ.filter fun x => f x = true).card < K then
            2 * (Fintype.card Seed : ℝ) * K else 0)) :=
        Finset.sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left (sum_abs_subsetDev_le hext hK hk hε0 f) ENNReal.toReal_nonneg
    _ = 2 * ε * Fintype.card Seed * (∑ f, (π f).toReal * ∑ x : Input, bitVal ℝ (f x)) +
          2 * (Fintype.card Seed : ℝ) * ((K : ℝ) * ∑ f, (π f).toReal *
            (if (Finset.univ.filter fun x => f x = true).card < K then (1 : ℝ) else 0)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
        · rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by
            by_cases h : (Finset.univ.filter fun x => f x = true).card < K
            · simp only [h, ↓reduceIte]; ring
            · simp only [h, ↓reduceIte, mul_zero]
    _ ≤ 4 * ε * Fintype.card Seed * K + 4 * Fintype.card Seed := by
        rw [hmean]
        have hDnn : (0 : ℝ) ≤ Fintype.card Seed := Nat.cast_nonneg _
        nlinarith

private lemma entropyLoss_coord_lower [Fintype Input] [DecidableEq Input]
    [Fintype Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    (ext : Input → Seed → Output) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (p : unitInterval) (hp_half : (p : ℝ) ≤ 1 / 2) (y : Output) :
    let μ := (p : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ)
    (1 / (16 * Real.sqrt 2)) * min μ (Real.sqrt μ) ≤
      ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
  intro μ
  let c : Input → ℝ := fun x => (extDeg ext x y : ℝ) - (Fintype.card Seed : ℝ) / Fintype.card Output
  have hsym := symmetrize_bernoulli_khintchine p c
  let q2 : unitInterval := ⟨2 * (p : ℝ) * (1 - (p : ℝ)), by
    have h0 := p.property.1; have h1 := p.property.2; constructor <;> nlinarith⟩
  have hhl := heavy_light_sqrt_lower q2 (fun x => extDeg ext x y)
  have hq2_ge : (p : ℝ) ≤ (q2 : ℝ) := by dsimp [q2]; nlinarith [p.property.1]
  have hμ_le : μ ≤ ∑ x : Input, (q2 : ℝ) * (extDeg ext x y : ℝ) := by
    have hμ_eq : μ = ∑ x : Input, (p : ℝ) * (extDeg ext x y : ℝ) := by
      dsimp only [μ]; rw [Finset.mul_sum]
    rw [hμ_eq]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right hq2_ge (Nat.cast_nonneg _)
  have hmin_le : min μ (Real.sqrt μ) ≤
      min (∑ x : Input, (q2 : ℝ) * (extDeg ext x y : ℝ))
        (Real.sqrt (∑ x : Input, (q2 : ℝ) * (extDeg ext x y : ℝ))) :=
    min_le_min hμ_le (Real.sqrt_le_sqrt hμ_le)
  have hcomb : (1 / 8 : ℝ) * min μ (Real.sqrt μ) ≤
      ∑ z : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
        Real.sqrt (∑ x, (c x) ^ 2 * bitVal ℝ (z x)) := by
    calc (1 / 8 : ℝ) * min μ (Real.sqrt μ)
        ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * min (∑ x, (q2 : ℝ) * (extDeg ext x y : ℝ))
            (Real.sqrt (∑ x, (q2 : ℝ) * (extDeg ext x y : ℝ)))) := by linarith
      _ ≤ (1 / 2 : ℝ) * ∑ z, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
            Real.sqrt (∑ x, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x)) :=
          mul_le_mul_of_nonneg_left hhl (by norm_num)
      _ = ∑ z, ((PMF.pi fun _ : Input => PMF.coin q2) z).toReal *
            ((1 / 2 : ℝ) * Real.sqrt (∑ x, (extDeg ext x y : ℝ) ^ 2 * bitVal ℝ (z x))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (sqrt_extDeg_le_two_mul_centered ext hDM y z)
            ENNReal.toReal_nonneg
  have h16 : (1 / (16 * Real.sqrt 2)) * min μ (Real.sqrt μ) =
      (1 / (2 * Real.sqrt 2)) * ((1 / 8 : ℝ) * min μ (Real.sqrt μ)) := by ring
  rw [h16]
  exact (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans hsym

private lemma entropyLoss_bad_output_gap [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    (ext : Input → Seed → Output) {K : ℕ} (hK : 1 ≤ K) {y : Output}
    (hlt : (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ) <
      (K : ℝ) * Fintype.card Seed / Fintype.card Output) :
    (2 * (Fintype.card Output : ℝ))⁻¹ ≤
      ((PMF.uniformOfFintype Output) y).toReal -
        (((PMF.uniformOfFintype Input).bind fun x =>
          (PMF.uniformOfFintype Seed).map fun s => ext x s) y).toReal := by
  have hNpos : (0 : ℝ) < Fintype.card Input := by cast_linarith [Fintype.card_pos (α := Input)]
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  rw [uniform_output_toReal_eq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have hq_lt : ((Fintype.card Input : ℝ) * Fintype.card Seed)⁻¹ *
      ∑ x : Input, (extDeg ext x y : ℝ) < (2 * (Fintype.card Output : ℝ))⁻¹ := by
    have hrel : (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ) =
        (2 * K * Fintype.card Seed) * (((Fintype.card Input : ℝ) * Fintype.card Seed)⁻¹ *
          ∑ x : Input, (extDeg ext x y : ℝ)) := by field_simp [hNpos.ne', hDpos.ne']
    have hrhs : (K : ℝ) * Fintype.card Seed / Fintype.card Output =
        (2 * K * Fintype.card Seed) * (2 * (Fintype.card Output : ℝ))⁻¹ := by
      field_simp [hMpos.ne']
    rw [hrel, hrhs] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hhalf : (Fintype.card Output : ℝ)⁻¹ - (2 * (Fintype.card Output : ℝ))⁻¹ =
      (2 * (Fintype.card Output : ℝ))⁻¹ := by field_simp [hMpos.ne']; ring
  linarith

private lemma entropyLoss_good_outputs [Fintype Input] [Nonempty Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : K ≤ Fintype.card Input) (hε1 : ε ≤ 1 / 4) :
    (Fintype.card Output : ℝ) / 2 ≤
      ((Finset.univ.filter fun y : Output =>
        (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
          (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)).card : ℝ) := by
  have hent : k ≤ minEntropy (PMF.uniformOfFintype Input) := by
    rw [minEntropy_uniformOfFintype]
    exact hk.trans (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK)
      (by exact_mod_cast hKN))
  set qU := (PMF.uniformOfFintype Input).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hdist : dist qU (PMF.uniformOfFintype Output) ≤ ε := hext _ hent
  set G := Finset.univ.filter fun y : Output =>
    (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
      (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hsum_le : ∑ y ∈ Gᶜ, (((PMF.uniformOfFintype Output) y).toReal - (qU y).toReal) ≤ ε := by
    have h1 := (abs_sum_sub_le_dist_finset qU (PMF.uniformOfFintype Output) Gᶜ).trans hdist
    have hneg : ∑ y ∈ Gᶜ, ((qU y).toReal - ((PMF.uniformOfFintype Output) y).toReal) =
        -(∑ y ∈ Gᶜ, (((PMF.uniformOfFintype Output) y).toReal - (qU y).toReal)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hneg, abs_neg] at h1
    exact (le_abs_self _).trans h1
  have hbad : (Gᶜ.card : ℝ) / (2 * Fintype.card Output) ≤ ε := by
    calc (Gᶜ.card : ℝ) / (2 * Fintype.card Output)
        = ∑ _y ∈ Gᶜ, (2 * (Fintype.card Output : ℝ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ y ∈ Gᶜ, (((PMF.uniformOfFintype Output) y).toReal - (qU y).toReal) :=
          Finset.sum_le_sum fun y hy => entropyLoss_bad_output_gap ext hK (by
            have := Finset.mem_compl.mp hy; simpa [G] using this)
      _ ≤ ε := hsum_le
  have hGc_le : (Gᶜ.card : ℝ) ≤ (Fintype.card Output : ℝ) / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card Output)] at hbad
    nlinarith
  have hcard_sum : (G.card : ℝ) + (Gᶜ.card : ℝ) = Fintype.card Output := by
    exact_mod_cast Finset.card_add_card_compl G
  linarith

private lemma entropyLoss_good_sum_lower [Fintype Input] [Nonempty Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 4) :
    let p : unitInterval := ⟨(2 * (K : ℝ)) / Fintype.card Input, by
      have hN : (4 * K : ℝ) ≤ Fintype.card Input := by exact_mod_cast hKN
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    let G := Finset.univ.filter fun y : Output =>
      (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
        (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ)
    (1 / 64 : ℝ) * Real.sqrt ((Fintype.card Output : ℝ) * K * Fintype.card Seed) ≤
      ∑ y ∈ G, ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
  intro p G
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hNge : (4 * K : ℝ) ≤ Fintype.card Input := by exact_mod_cast hKN
  have hp_half : (p : ℝ) ≤ 1 / 2 := by
    dsimp [p]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hM_le_2KD := extractor_output_le_two_mul hext hK hk (by omega) (by linarith)
  have hgood := entropyLoss_good_outputs hext hK hk (by omega) hε1
  set M := (Fintype.card Output : ℝ)
  set D := (Fintype.card Seed : ℝ)
  set KR := (K : ℝ)
  have h1 : (G.card : ℝ) * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2)) ≤
      ∑ y ∈ G, ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        |subsetDev ext y f| := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    have hμ_ge : KR * D / M ≤ (p : ℝ) * ∑ x : Input, (extDeg ext x y : ℝ) :=
      (Finset.mem_filter.mp hy).2
    have hhalf : (1 / 2 : ℝ) ≤ KR * D / M := by rw [le_div_iff₀ hMpos]; linarith
    have hmin := (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hμ_ge)
      (Real.sqrt_nonneg 2)).trans (min_ge_sqrt_div_sqrt_two (hhalf.trans hμ_ge))
    exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans
      (entropyLoss_coord_lower ext hDM p hp_half y)
  have hM_mul : M * Real.sqrt (KR * D / M) = Real.sqrt (M * KR * D) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hMpos.le]
    rw [← Real.sqrt_mul (sq_nonneg M)]; congr 1; field_simp [hMpos.ne']
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hstep := mul_le_mul_of_nonneg_right hgood
    (by positivity : (0 : ℝ) ≤ (1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2))
  have hsimp : M / 2 * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2)) =
      (1 / 64 : ℝ) * Real.sqrt (M * KR * D) := by
    calc M / 2 * ((1 / (16 * Real.sqrt 2)) * (Real.sqrt (KR * D / M) / Real.sqrt 2))
        = (M * Real.sqrt (KR * D / M)) / (32 * (Real.sqrt 2 * Real.sqrt 2)) := by ring
      _ = (1 / 64 : ℝ) * Real.sqrt (M * KR * D) := by rw [hM_mul, h2sq]; ring
  linarith

private lemma entropyLoss_lower_expectation [Fintype Input] [Nonempty Input] [DecidableEq Input]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] [DecidableEq Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 1 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε1 : ε ≤ 1 / 4) :
    let p : unitInterval := ⟨(2 * (K : ℝ)) / Fintype.card Input, by
      have hN : (4 * K : ℝ) ≤ Fintype.card Input := by exact_mod_cast hKN
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩
    (1 / 64 : ℝ) * Real.sqrt ((Fintype.card Output : ℝ) * K * Fintype.card Seed) ≤
      ∑ f : Input → Bool, ((PMF.pi fun _ : Input => PMF.coin p) f).toReal *
        ∑ y : Output, |subsetDev ext y f| := by
  intro p
  set π := PMF.pi fun _ : Input => PMF.coin p
  have hswap : ∑ f : Input → Bool, (π f).toReal * ∑ y : Output, |subsetDev ext y f| =
      ∑ y : Output, ∑ f : Input → Bool, (π f).toReal * |subsetDev ext y f| := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  have hGsum := entropyLoss_good_sum_lower hext hK hk hKN hDM hε1
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (s := Finset.univ.filter fun y : Output =>
      (K : ℝ) * Fintype.card Seed / Fintype.card Output ≤
        (2 * (K : ℝ) / Fintype.card Input) * ∑ x : Input, (extDeg ext x y : ℝ))
    (Finset.subset_univ _)
    (f := fun y => ∑ f : Input → Bool, (π f).toReal * |subsetDev ext y f|)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
  exact hGsum.trans hsub

/-- Explicit non-asymptotic entropy-loss lower bound `M ≤ 262144 * K * D * ε²` for any
`(k, ε)`-extractor [RadhakrishnanTaShma2000] with `k ≤ log₂ K`, `131072 ≤ K`, `4 * K ≤ N`,
`2 * D ≤ M`, and `0 < ε ≤ 1 / 2`. -/
theorem extractor_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 131072 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 262144 * K * Fintype.card Seed * ε ^ 2 := by
  classical
  have hK1 : 1 ≤ K := by omega
  have hM_le_2KD := extractor_output_le_two_mul hext hK1 hk (by omega) hε1
  by_cases hε_big : 1 / 4 < ε
  · have h16 : (1 / 16 : ℝ) ≤ ε ^ 2 := by nlinarith
    have hKD_nn : (0 : ℝ) ≤ K * Fintype.card Seed := by positivity
    have hmul : 2 * (K : ℝ) * Fintype.card Seed ≤
        262144 * (K : ℝ) * Fintype.card Seed * ε ^ 2 := by
      have : (2 : ℝ) ≤ 262144 * ε ^ 2 := by linarith
      nlinarith
    linarith
  · push Not at hε_big
    have : Nonempty Input := Fintype.card_pos_iff.mp (by omega)
    have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
    have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
    have hKpos : (0 : ℝ) < K := by cast_linarith
    have hDM' : 2 * (Fintype.card Seed : ℝ) ≤ Fintype.card Output := by exact_mod_cast hDM
    have hK' : (131072 : ℝ) ≤ K := by exact_mod_cast hK
    have hup := entropyLoss_upper_expectation hext hK1 hk hKN hε0
    have hlo := entropyLoss_lower_expectation hext hK1 hk hKN hDM hε_big
    set M := (Fintype.card Output : ℝ)
    set D := (Fintype.card Seed : ℝ)
    set KR := (K : ℝ)
    have habsorb : 4 * D ≤ (1 / 128 : ℝ) * Real.sqrt (M * KR * D) := by
      have hsq : (512 * D) ^ 2 ≤ M * KR * D := by nlinarith
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at h1
      linarith
    have hsqrt_ub : Real.sqrt (M * KR * D) ≤ 512 * ε * D * KR := by linarith
    have hsq_ub : M * KR * D ≤ (512 * ε * D * KR) ^ 2 := by
      calc M * KR * D = (Real.sqrt (M * KR * D)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (512 * ε * D * KR) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_ub 2
    have hKD_pos : 0 < KR * D := mul_pos hKpos hDpos
    nlinarith

/-- Explicit non-asymptotic entropy-loss lower bound `M ≤ 262144 * K * ε²` for any strong
`(k, ε)`-extractor [RadhakrishnanTaShma2000] with `2 ≤ |Output|`, `k ≤ log₂ K`, `131072 ≤ K`,
`4 * K ≤ N`, and `0 < ε ≤ 1 / 2`. -/
theorem strongExtractor_entropy_loss_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsStrongExtractor ext k ε) (hK : 131072 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (Fintype.card Output : ℝ) ≤ 262144 * K * ε ^ 2 := by
  have hDM : 2 * Fintype.card Seed ≤ Fintype.card (Seed × Output) := by
    rw [Fintype.card_prod, mul_comm (Fintype.card Seed)]
    exact Nat.mul_le_mul_right _ hM
  have h := extractor_entropy_loss_lower_bound (ext := fun x s => (s, ext x s))
    hext hK hk hKN hDM hε0 hε1
  rw [Fintype.card_prod, Nat.cast_mul] at h
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  nlinarith

/-- Logarithmic form of `extractor_entropy_loss_lower_bound`:
`log₂ M ≤ log₂ K + log₂ D - 2 log₂ (1 / ε) + 18`. -/
theorem extractor_entropy_loss_log_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsExtractor ext k ε) (hK : 131072 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤
      Real.logb 2 K + Real.logb 2 (Fintype.card Seed) - 2 * Real.logb 2 (1 / ε) + 18 := by
  have hmul := extractor_entropy_loss_lower_bound hext hK hk hKN hDM hε0 hε1
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hKpos : (0 : ℝ) < K := by cast_linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hMpos hmul
  have hpow : Real.logb 2 262144 = 18 := by
    rw [show (262144 : ℝ) = (2 : ℝ) ^ (18 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) hDpos.ne',
    Real.logb_mul (by norm_num) hKpos.ne', Real.logb_pow, hpow] at hlog
  rw [Real.logb_div (by norm_num) hε0.ne', Real.logb_one, zero_sub]
  push_cast at hlog
  linarith

/-- Logarithmic form of `strongExtractor_entropy_loss_lower_bound`:
`log₂ M ≤ log₂ K - 2 log₂ (1 / ε) + 18`. -/
theorem strongExtractor_entropy_loss_log_lower_bound [Fintype Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ} {K : ℕ}
    (hext : IsStrongExtractor ext k ε) (hK : 131072 ≤ K) (hk : k ≤ Real.logb 2 K)
    (hKN : 4 * K ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤
      Real.logb 2 K - 2 * Real.logb 2 (1 / ε) + 18 := by
  have hDM : 2 * Fintype.card Seed ≤ Fintype.card (Seed × Output) := by
    rw [Fintype.card_prod, mul_comm (Fintype.card Seed)]
    exact Nat.mul_le_mul_right _ hM
  have h := extractor_entropy_loss_log_lower_bound (ext := fun x s => (s, ext x s))
    hext hK hk hKN hDM hε0 hε1
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul hDpos.ne' hMpos.ne'] at h
  linarith

/-- Real-parameter entropy-loss form for weak extractors:
`log₂ M ≤ k + log₂ D - 2 log₂ (1 / ε) + 19`. -/
theorem extractor_entropy_loss_log_lower_bound_of_real [Fintype Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ}
    (hext : IsExtractor ext k ε) (hk_lo : (131072 : ℝ) ≤ (2 : ℝ) ^ k)
    (hk_hi : 8 * (2 : ℝ) ^ k ≤ Fintype.card Input)
    (hDM : 2 * Fintype.card Seed ≤ Fintype.card Output) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤
      k + Real.logb 2 (Fintype.card Seed) - 2 * Real.logb 2 (1 / ε) + 19 := by
  set K := ⌈(2 : ℝ) ^ k⌉₊
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hK_ge : (2 : ℝ) ^ k ≤ K := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have hlt := Nat.ceil_lt_add_one h2k_pos.le
    linarith
  have hK_nat : 131072 ≤ K := by exact_mod_cast (hk_lo.trans hK_ge)
  have hKN : 4 * K ≤ Fintype.card Input := by cast_linarith
  have hk_le : k ≤ Real.logb 2 K := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2k_pos hK_ge
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hlogK_le : Real.logb 2 K ≤ k + 1 := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hK_le
    rw [Real.logb_mul (by norm_num) h2k_pos.ne', Real.logb_self_eq_one (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at h
    linarith
  have hbound := extractor_entropy_loss_log_lower_bound hext hK_nat hk_le hKN hDM hε0 hε1
  linarith

/-- Real-parameter entropy-loss form for strong extractors:
`log₂ M ≤ k - 2 log₂ (1 / ε) + 19`. -/
theorem strongExtractor_entropy_loss_log_lower_bound_of_real [Fintype Input] [Fintype Seed]
    [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {ext : Input → Seed → Output} {k ε : ℝ}
    (hext : IsStrongExtractor ext k ε) (hk_lo : (131072 : ℝ) ≤ (2 : ℝ) ^ k)
    (hk_hi : 8 * (2 : ℝ) ^ k ≤ Fintype.card Input) (hM : 2 ≤ Fintype.card Output)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.logb 2 (Fintype.card Output) ≤ k - 2 * Real.logb 2 (1 / ε) + 19 := by
  have hDM : 2 * Fintype.card Seed ≤ Fintype.card (Seed × Output) := by
    rw [Fintype.card_prod, mul_comm (Fintype.card Seed)]
    exact Nat.mul_le_mul_right _ hM
  have h := extractor_entropy_loss_log_lower_bound_of_real (ext := fun x s => (s, ext x s))
    hext hk_lo hk_hi hDM hε0 hε1
  have hDpos : (0 : ℝ) < Fintype.card Seed := by cast_linarith [Fintype.card_pos (α := Seed)]
  have hMpos : (0 : ℝ) < Fintype.card Output := by cast_linarith [Fintype.card_pos (α := Output)]
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul hDpos.ne' hMpos.ne'] at h
  linarith

end EntropyLossBounds

end Cslib.Probability
