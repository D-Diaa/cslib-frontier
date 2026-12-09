/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.RampScheme
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Nested Linear-Code Ramp Secret Sharing and Wiretap II Duality

Given nested linear codes `C₂ ≤ C₁ : Submodule F (ι → F)` over a finite field `F`, coset coding
([OzarowWyner1984], [Wei1991]) represents a secret as a coset `nestedCodeSecret C₂ C₁ x ∈ C₁ ⧸ C₂`
and distributes a uniformly sampled codeword `x ∈ C₁` so that party `i : ι` receives coordinate
`x i`.

Reusing `Cslib.Code.{punctureLinear, shortenLinear, minDist}` and
`Cslib.BitString.{orthogonal, finrank_orthogonal_add_finrank, orthogonal_orthogonal}`, this module
establishes:
1. **Linear-Code Puncturing / Shortening Duality** (`orthogonal_antitone`,
   `orthogonal_punctureLinear`, `orthogonal_shortenLinear`,
   `finrank_punctureLinear_add_finrank_shortenLinear_compl`, `finrank_shortenLinear_compl_eq_dual`,
   `shortenLinear_eq_bot_of_card_lt_minDist`):
   `(π_emb C)⊥ = C⊥|_emb`, `(C|_emb)⊥ = π_emb (C⊥)`, `dim (π_T C) + dim (C|_{Tᶜ}) = dim C`, and
   shortening below `minDist C` collapses to `⊥`.
2. **Exact Equivocation and Wiretap II Duality** (`nestedCode_entropy_secret`,
   `nestedCode_conditionalEntropy_primal_shorten`, `nestedCode_conditionalEntropy_dual_puncture`,
   `nestedCode_conditionalEntropy_dual_shorten`, `nestedCode_mutualInfo_eq`,
   `nestedCode_wiretapII_top`): for every coalition `T : Finset ι`,
   * `H(S) = (dim C₁ - dim C₂) * log₂ |F|`,
   * `H(S | X_T) = (dim (C₁|_{Tᶜ}) - dim (C₂|_{Tᶜ})) * log₂ |F|` (primal shortening),
   * `H(S | X_T) = (dim (π_{Tᶜ}(C₂⊥)) - dim (π_{Tᶜ}(C₁⊥))) * log₂ |F|` (dual puncturing),
   * `H(S | X_T) = ((dim C₁ - dim C₂) - (dim (C₂⊥|_T) - dim (C₁⊥|_T))) * log₂ |F|`
     (dual shortening),
   * `I(X_T; S) = (dim (C₂⊥|_T) - dim (C₁⊥|_T)) * log₂ |F|` (exact leakage).
   Specializing to `C₁ = ⊤` recovers the Ozarow–Wyner / Wei Wiretap II equivocation and leakage
   identities `H(S | X_T) = (dim C₂⊥ - dim (C₂⊥|_T)) * log₂ |F| = dim (π_{Tᶜ}(C₂⊥)) * log₂ |F|`
   and `I(X_T; S) = dim (C₂⊥|_T) * log₂ |F|` ([OzarowWyner1984], [Wei1991]).
3. **Nested-Code Ramp Thresholds** (`nestedCode_isRampScheme`): whenever `d₁ ≤ minDist C₁` and
   `d₂ ≤ minDist (C₂⊥)`, coset coding over `C₂ ≤ C₁` is a `(d₂ - 1, |ι| - d₁ + 1)`-ramp scheme.

## Scope

This module formalizes exact finite-field nested linear-code ramp equivocation, Ozarow–Wyner /
Wei Wiretap II duality, and the minimum-distance ramp thresholds `t = d₁(C₂⊥) - 1`,
`r = |ι| - d₁(C₁) + 1`. Generalized Hamming weight hierarchies `d_r(C)` (`r ≥ 2`) and noisy-channel
coding theorems are out of scope. No primary-source section/theorem/page locators are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.nestedCodeSecret`: the coset-projection map
  `C₁ →ₗ[F] (C₁ ⧸ C₂.comap C₁.subtype)`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.orthogonal_punctureLinear`,
  `Cslib.Crypto.Protocols.SecretSharing.orthogonal_shortenLinear`,
  `Cslib.Crypto.Protocols.SecretSharing.finrank_punctureLinear_add_finrank_shortenLinear_compl`,
  `Cslib.Crypto.Protocols.SecretSharing.finrank_shortenLinear_compl_eq_dual`,
  `Cslib.Crypto.Protocols.SecretSharing.shortenLinear_eq_bot_of_card_lt_minDist`: linear-code
  puncturing/shortening duality and distance vanishing.
* `Cslib.Crypto.Protocols.SecretSharing.nestedCode_entropy_secret`,
  `Cslib.Crypto.Protocols.SecretSharing.nestedCode_conditionalEntropy_primal_shorten`,
  `Cslib.Crypto.Protocols.SecretSharing.nestedCode_conditionalEntropy_dual_puncture`,
  `Cslib.Crypto.Protocols.SecretSharing.nestedCode_conditionalEntropy_dual_shorten`,
  `Cslib.Crypto.Protocols.SecretSharing.nestedCode_mutualInfo_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.nestedCode_wiretapII_top`: exact equivocation and
  Wiretap II duality.
* `Cslib.Crypto.Protocols.SecretSharing.nestedCode_isRampScheme`: `(d₂ - 1, |ι| - d₁ + 1)`-ramp
  scheme theorem for nested linear codes.

## References

* [L. H. Ozarow, A. D. Wyner, *Wire-Tap Channel II*][OzarowWyner1984]
* [V. K. Wei, *Generalized Hamming Weights for Linear Codes*][Wei1991]
* [H. Yamamoto, *Secret Sharing System Using (k, L, n) Threshold Scheme*][Yamamoto1986]
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability
open scoped Matrix

/-! ## Section 1: Linear-Code Puncturing and Shortening Duality -/

section CodeDuality

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Taking orthogonal complements reverses inclusion of linear codes. -/
theorem orthogonal_antitone {C₂ C₁ : Submodule F (ι → F)} (h : C₂ ≤ C₁) :
    Cslib.BitString.orthogonal C₁ ≤ Cslib.BitString.orthogonal C₂ :=
  fun _ hy => Cslib.BitString.mem_orthogonal.mpr fun x hx =>
    Cslib.BitString.mem_orthogonal.mp hy x (h hx)

omit [Fintype ι] in
/-- Shortening preserves inclusion of linear codes. -/
theorem shortenLinear_mono {κ : Type*} {C₂ C₁ : Submodule F (ι → F)} (h : C₂ ≤ C₁)
    (emb : κ ↪ ι) :
    Cslib.Code.shortenLinear C₂ emb ≤ Cslib.Code.shortenLinear C₁ emb :=
  fun z hz =>
    (Cslib.Code.mem_shortenLinear C₁ emb z).mpr (h ((Cslib.Code.mem_shortenLinear C₂ emb z).mp hz))

/-- **Puncturing–shortening duality**: the dual of puncturing `C` along an embedding `emb` is
shortening `C⊥` along `emb`. -/
theorem orthogonal_punctureLinear {κ : Type*} [Fintype κ]
    (C : Submodule F (ι → F)) (emb : κ ↪ ι) :
    Cslib.BitString.orthogonal (Cslib.Code.punctureLinear C emb) =
      Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C) emb := by
  have hdot (x : ι → F) (y : κ → F) :
      x ⬝ᵥ Cslib.Code.extend emb y = (x ∘ emb) ⬝ᵥ y := by
    classical
    simp only [dotProduct, Function.comp_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
      (fun i _ hi => by
        rw [Cslib.Code.extend_of_notMem emb y
          (fun j hj => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)), mul_zero]),
      Finset.sum_image fun _ _ _ _ h => emb.injective h]
    exact Finset.sum_congr rfl fun j _ => by rw [Cslib.Code.extend_emb]
  ext y
  simp only [Cslib.BitString.mem_orthogonal, Cslib.Code.mem_punctureLinear,
    Cslib.Code.mem_shortenLinear, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hy x hx => ?_, fun hy x hx => ?_⟩
  · rw [hdot]; exact hy x hx
  · rw [← hdot]; exact hy x hx

/-- **Shortening–puncturing duality**: the dual of shortening `C` along an embedding `emb` is
puncturing `C⊥` along `emb`. -/
theorem orthogonal_shortenLinear {κ : Type*} [Fintype κ]
    (C : Submodule F (ι → F)) (emb : κ ↪ ι) :
    Cslib.BitString.orthogonal (Cslib.Code.shortenLinear C emb) =
      Cslib.Code.punctureLinear (Cslib.BitString.orthogonal C) emb := by
  have h := congrArg Cslib.BitString.orthogonal
    (orthogonal_punctureLinear (Cslib.BitString.orthogonal C) emb)
  simpa only [Cslib.BitString.orthogonal_orthogonal] using h.symm

/-- For a linear code `C` and subset `T : Finset ι`, the kernel of restricting `C` to `T` is
linearly isomorphic to the complementary shortened code `shortenLinear C (subtype (· ∈ Tᶜ))`. -/
private noncomputable def kerRestrictEquivShortenCompl [DecidableEq ι]
    (C : Submodule F (ι → F)) (T : Finset ι) :
    LinearMap.ker ((LinearMap.funLeft F F (Function.Embedding.subtype (· ∈ T))).domRestrict C)
      ≃ₗ[F] Cslib.Code.shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ)) where
  toFun v := ⟨fun i : ↥(Tᶜ) => (v.val : ι → F) i.val, by
    rw [Cslib.Code.mem_shortenLinear]
    have heq : Cslib.Code.extend (Function.Embedding.subtype (· ∈ Tᶜ))
        (fun i : ↥(Tᶜ) => (v.val : ι → F) i.val) = (v.val : ι → F) := by
      ext i
      by_cases hi : i ∈ Tᶜ
      · exact Cslib.Code.extend_emb (Function.Embedding.subtype (· ∈ Tᶜ)) _ ⟨i, hi⟩
      · have hiT : i ∈ T := by simpa [Finset.mem_compl] using hi
        have hzero : (v.val : ι → F) i = 0 := congrFun (LinearMap.mem_ker.mp v.property) ⟨i, hiT⟩
        rw [hzero]
        exact Cslib.Code.extend_of_notMem _ _ fun j hj => hi (hj ▸ j.property)
    rw [heq]
    exact v.val.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨⟨Cslib.Code.extend (Function.Embedding.subtype (· ∈ Tᶜ)) z.val,
      (Cslib.Code.mem_shortenLinear C _ z.val).mp z.property⟩, by
    rw [LinearMap.mem_ker]
    ext ⟨i, hi⟩
    exact Cslib.Code.extend_of_notMem _ _ fun j hj =>
      (Finset.mem_compl.mp j.property) ((show (j : ι) = i from hj) ▸ hi)⟩
  left_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ Tᶜ
    · exact Cslib.Code.extend_emb (Function.Embedding.subtype (· ∈ Tᶜ)) _ ⟨i, hi⟩
    · have hiT : i ∈ T := by simpa [Finset.mem_compl] using hi
      have hzero : (v.val : ι → F) i = 0 := congrFun (LinearMap.mem_ker.mp v.property) ⟨i, hiT⟩
      rw [hzero]
      exact Cslib.Code.extend_of_notMem _ _ fun j hj => hi (hj ▸ j.property)
  right_inv z := by
    apply Subtype.ext
    ext ⟨i, hi⟩
    exact Cslib.Code.extend_emb (Function.Embedding.subtype (· ∈ Tᶜ)) z.val ⟨i, hi⟩

/-- **Rank-nullity for puncturing and complementary shortening**:
`dim (π_T C) + dim (C|_{Tᶜ}) = dim C`. -/
theorem finrank_punctureLinear_add_finrank_shortenLinear_compl [DecidableEq ι]
    (C : Submodule F (ι → F)) (T : Finset ι) :
    Module.finrank F (Cslib.Code.punctureLinear C (Function.Embedding.subtype (· ∈ T))) +
      Module.finrank F (Cslib.Code.shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ))) =
        Module.finrank F C := by
  let f : C →ₗ[F] (T → F) :=
    (LinearMap.funLeft F F (Function.Embedding.subtype (· ∈ T))).domRestrict C
  have hrange : LinearMap.range f =
      Cslib.Code.punctureLinear C (Function.Embedding.subtype (· ∈ T)) := by
    have hfl (x : ι → F) :
        LinearMap.funLeft F F (Function.Embedding.subtype (· ∈ T)) x =
          x ∘ Function.Embedding.subtype (· ∈ T) :=
      funext fun _ => rfl
    ext y
    simp only [LinearMap.mem_range, Cslib.Code.mem_punctureLinear, Subtype.exists, f,
      LinearMap.domRestrict_apply, hfl, exists_prop]
  have hker : Module.finrank F (LinearMap.ker f) =
      Module.finrank F (Cslib.Code.shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ))) :=
    (kerRestrictEquivShortenCompl C T).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker] at hrk

/-- **Dual shortening identity**:
`dim (C|_{Tᶜ}) + |T| = dim C + dim (C⊥|_T)`. -/
theorem finrank_shortenLinear_compl_eq_dual [DecidableEq ι]
    (C : Submodule F (ι → F)) (T : Finset ι) :
    Module.finrank F (Cslib.Code.shortenLinear C (Function.Embedding.subtype (· ∈ Tᶜ))) + T.card =
      Module.finrank F C +
        Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C)
          (Function.Embedding.subtype (· ∈ T))) := by
  have h1 := finrank_punctureLinear_add_finrank_shortenLinear_compl C T
  have h2 := Cslib.BitString.finrank_orthogonal_add_finrank
    (Cslib.Code.punctureLinear C (Function.Embedding.subtype (· ∈ T)))
  rw [orthogonal_punctureLinear, Fintype.card_coe] at h2
  omega

/-- **Shortening below minimum distance vanishes**: if `|κ| < minDist C`, then
`shortenLinear C emb = ⊥`. -/
theorem shortenLinear_eq_bot_of_card_lt_minDist {κ : Type*} [Fintype κ] [DecidableEq F]
    (C : Submodule F (ι → F)) (emb : κ ↪ ι)
    (hcard : (Fintype.card κ : ℕ∞) < Cslib.Code.minDist (C : Set (ι → F))) :
    Cslib.Code.shortenLinear C emb = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  by_contra hne
  have hext_ne : Cslib.Code.extend emb z ≠ 0 := by
    intro h0
    have hz0 : Cslib.Code.extend emb (0 : κ → F) = 0 := by
      rw [← Cslib.Code.extendLinearMap_apply F F emb, map_zero]
    exact hne (Cslib.Code.extend_injective emb (h0.trans hz0.symm))
  have hmin := (Cslib.Code.le_minDist_iff_hammingNorm C).mp le_rfl
    (Cslib.Code.extend emb z) ((Cslib.Code.mem_shortenLinear C emb z).mp hz) hext_ne
  have hwt : hammingNorm (Cslib.Code.extend emb z) ≤ Fintype.card κ := by
    rw [Cslib.Code.hammingNorm_extend]
    exact Finset.card_le_univ _
  exact not_lt_of_ge (hmin.trans (by exact_mod_cast hwt)) hcard

end CodeDuality

/-! ## Section 2: Nested Linear-Code Ramp Secret Sharing and Wiretap II Duality -/

section NestedCodeRamp

variable {F ι : Type*} [Field F]

/-- Coset-projection secret map `C₁ →ₗ[F] (C₁ ⧸ C₂.comap C₁.subtype)` for nested linear codes
`C₂ ≤ C₁`. -/
@[expose] noncomputable def nestedCodeSecret (C₂ C₁ : Submodule F (ι → F)) :
    C₁ →ₗ[F] (C₁ ⧸ C₂.comap C₁.subtype) :=
  Submodule.mkQ (C₂.comap C₁.subtype)

/-- Secret entropy in coset coding over nested linear codes `C₂ ≤ C₁`:
`H(S) = (dim C₁ - dim C₂) * log₂ |F|`. -/
theorem nestedCode_entropy_secret [Fintype F] {C₂ C₁ : Submodule F (ι → F)}
    (hle : C₂ ≤ C₁) [Fintype C₁] :
    PMF.entropy ((PMF.uniformOfFintype C₁).map (nestedCodeSecret C₂ C₁)) =
      ((Module.finrank F C₁ : ℝ) - (Module.finrank F C₂ : ℝ)) *
        Real.logb 2 (Fintype.card F) := by
  have hsub_equiv : C₂.comap C₁.subtype ≃ₗ[F] C₂ := {
    toFun := fun x => ⟨x.val.val, x.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun y => ⟨⟨y.val, hle y.property⟩, y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hquot := Submodule.finrank_quotient_add_finrank (C₂.comap C₁.subtype)
  rw [hsub_equiv.finrank_eq] at hquot
  have hrange : LinearMap.range (nestedCodeSecret C₂ C₁) = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  rw [entropy_map_linearMap_uniform (nestedCodeSecret C₂ C₁), hrange, finrank_top]
  have hdiff : (Module.finrank F (C₁ ⧸ C₂.comap C₁.subtype) : ℝ) =
      (Module.finrank F C₁ : ℝ) - (Module.finrank F C₂ : ℝ) := by
    cast_linarith [hquot]
  rw [hdiff]

/-- **Primal Shortening Equivocation** for nested linear codes `C₂ ≤ C₁`:
`H(S | X_T) = (dim (C₁|_{Tᶜ}) - dim (C₂|_{Tᶜ})) * log₂ |F|`. -/
theorem nestedCode_conditionalEntropy_primal_shorten [Fintype F] [Fintype ι] [DecidableEq ι]
    {C₂ C₁ : Submodule F (ι → F)} (hle : C₂ ≤ C₁) [Fintype C₁] (T : Finset ι) :
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype C₁).map fun x : C₁ =>
          (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ C₁ x)) =
      ((Module.finrank F (Cslib.Code.shortenLinear C₁
          (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ) -
        (Module.finrank F (Cslib.Code.shortenLinear C₂
          (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ)) *
        Real.logb 2 (Fintype.card F) := by
  let L₁ : C₁ →ₗ[F] (T → F) :=
    (LinearMap.funLeft F F (Function.Embedding.subtype (· ∈ T))).domRestrict C₁
  have hker₁ : Module.finrank F (LinearMap.ker L₁) =
      Module.finrank F (Cslib.Code.shortenLinear C₁ (Function.Embedding.subtype (· ∈ Tᶜ))) :=
    (kerRestrictEquivShortenCompl C₁ T).finrank_eq
  let L₂ := nestedCodeSecret C₂ C₁
  let eker : (LinearMap.ker L₁ ⊓ LinearMap.ker L₂ : Submodule F C₁) ≃ₗ[F]
      LinearMap.ker ((LinearMap.funLeft F F (Function.Embedding.subtype (· ∈ T))).domRestrict C₂) :=
    { toFun := fun v =>
        ⟨⟨v.val.val, by simpa [L₂, nestedCodeSecret, Submodule.ker_mkQ] using v.property.2⟩,
          by simpa [LinearMap.mem_ker, L₁] using v.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨⟨w.val.val, hle w.val.property⟩,
        ⟨by simpa [LinearMap.mem_ker, L₁] using w.property,
          by simp [L₂, nestedCodeSecret, Submodule.ker_mkQ]⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker₁₂ : Module.finrank F (LinearMap.ker L₁ ⊓ LinearMap.ker L₂ : Submodule F C₁) =
      Module.finrank F (Cslib.Code.shortenLinear C₂ (Function.Embedding.subtype (· ∈ Tᶜ))) :=
    eker.finrank_eq.trans (kerRestrictEquivShortenCompl C₂ T).finrank_eq
  have hfun : (fun x : C₁ => (L₁ x, L₂ x)) =
      fun x : C₁ => (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ C₁ x) := by
    funext x
    exact Prod.ext (funext fun i => rfl) rfl
  have hce := conditionalEntropy_map_linearMap_uniform_eq_ker L₁ L₂
  rw [hfun, hker₁, hker₁₂] at hce
  exact hce

/-- **Dual Shortening Equivocation** (Ozarow–Wyner / Wei duality for nested codes `C₂ ≤ C₁`):
`H(S | X_T) = ((dim C₁ - dim C₂) - (dim (C₂⊥|_T) - dim (C₁⊥|_T))) * log₂ |F|`. -/
theorem nestedCode_conditionalEntropy_dual_shorten [Fintype F] [Fintype ι]
    {C₂ C₁ : Submodule F (ι → F)} (hle : C₂ ≤ C₁) [Fintype C₁] (T : Finset ι) :
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype C₁).map fun x : C₁ =>
          (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ C₁ x)) =
      (((Module.finrank F C₁ : ℝ) - (Module.finrank F C₂ : ℝ)) -
        ((Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
            (Function.Embedding.subtype (· ∈ T))) : ℝ) -
          (Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₁)
            (Function.Embedding.subtype (· ∈ T))) : ℝ))) *
        Real.logb 2 (Fintype.card F) := by
  classical
  rw [nestedCode_conditionalEntropy_primal_shorten hle T]
  have hdiff :
      (Module.finrank F (Cslib.Code.shortenLinear C₁ (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ) -
        (Module.finrank F (Cslib.Code.shortenLinear C₂ (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ) =
      ((Module.finrank F C₁ : ℝ) - (Module.finrank F C₂ : ℝ)) -
        ((Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
            (Function.Embedding.subtype (· ∈ T))) : ℝ) -
          (Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₁)
            (Function.Embedding.subtype (· ∈ T))) : ℝ)) := by
    cast_linarith [finrank_shortenLinear_compl_eq_dual C₁ T,
      finrank_shortenLinear_compl_eq_dual C₂ T]
  rw [hdiff]

/-- **Dual Puncturing Equivocation** for nested linear codes `C₂ ≤ C₁`:
`H(S | X_T) = (dim (π_{Tᶜ}(C₂⊥)) - dim (π_{Tᶜ}(C₁⊥))) * log₂ |F|`. -/
theorem nestedCode_conditionalEntropy_dual_puncture [Fintype F] [Fintype ι] [DecidableEq ι]
    {C₂ C₁ : Submodule F (ι → F)} (hle : C₂ ≤ C₁) [Fintype C₁] (T : Finset ι) :
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype C₁).map fun x : C₁ =>
          (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ C₁ x)) =
      ((Module.finrank F (Cslib.Code.punctureLinear (Cslib.BitString.orthogonal C₂)
          (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ) -
        (Module.finrank F (Cslib.Code.punctureLinear (Cslib.BitString.orthogonal C₁)
          (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ)) *
        Real.logb 2 (Fintype.card F) := by
  rw [nestedCode_conditionalEntropy_dual_shorten hle T]
  have hp (C : Submodule F (ι → F)) :
      Module.finrank F (Cslib.Code.punctureLinear (Cslib.BitString.orthogonal C)
          (Function.Embedding.subtype (· ∈ Tᶜ))) +
        Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C)
          (Function.Embedding.subtype (· ∈ T))) =
      Module.finrank F (Cslib.BitString.orthogonal C) := by
    have h := finrank_punctureLinear_add_finrank_shortenLinear_compl
      (Cslib.BitString.orthogonal C) Tᶜ
    rwa [compl_compl] at h
  have hdiff :
      ((Module.finrank F C₁ : ℝ) - (Module.finrank F C₂ : ℝ)) -
        ((Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
            (Function.Embedding.subtype (· ∈ T))) : ℝ) -
          (Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₁)
            (Function.Embedding.subtype (· ∈ T))) : ℝ)) =
      (Module.finrank F (Cslib.Code.punctureLinear (Cslib.BitString.orthogonal C₂)
          (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ) -
        (Module.finrank F (Cslib.Code.punctureLinear (Cslib.BitString.orthogonal C₁)
          (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ) := by
    cast_linarith [Cslib.BitString.finrank_orthogonal_add_finrank C₁,
      Cslib.BitString.finrank_orthogonal_add_finrank C₂, hp C₁, hp C₂]
  rw [hdiff]

/-- **Exact Mutual Information (Leakage)** for nested linear codes `C₂ ≤ C₁`:
`I(X_T; S) = (dim (C₂⊥|_T) - dim (C₁⊥|_T)) * log₂ |F|`. -/
theorem nestedCode_mutualInfo_eq [Fintype F] [Fintype ι] {C₂ C₁ : Submodule F (ι → F)}
    (hle : C₂ ≤ C₁) [Fintype C₁] (T : Finset ι) :
    PMF.mutualInfo
        ((PMF.uniformOfFintype C₁).map fun x : C₁ =>
          (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ C₁ x)) =
      ((Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
          (Function.Embedding.subtype (· ∈ T))) : ℝ) -
        (Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₁)
          (Function.Embedding.subtype (· ∈ T))) : ℝ)) *
        Real.logb 2 (Fintype.card F) := by
  rw [PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, PMF.map_comp]
  change PMF.entropy ((PMF.uniformOfFintype C₁).map (nestedCodeSecret C₂ C₁)) -
    PMF.conditionalEntropy ((PMF.uniformOfFintype C₁).map fun x : C₁ =>
      (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ C₁ x)) = _
  rw [nestedCode_entropy_secret hle, nestedCode_conditionalEntropy_dual_shorten hle T]
  ring

/-- **Ozarow–Wyner / Wei Wiretap II Specialization (`C₁ = ⊤`)** ([OzarowWyner1984], [Wei1991]):
for any linear code `C₂ ≤ ⊤` and wiretapped coordinate set `T`,
* `H(S) = dim (C₂⊥) * log₂ |F|`,
* `H(S | X_T) = (dim (C₂⊥) - dim (C₂⊥|_T)) * log₂ |F|`,
* `H(S | X_T) = dim (π_{Tᶜ}(C₂⊥)) * log₂ |F|`,
* `I(X_T; S) = dim (C₂⊥|_T) * log₂ |F|`. -/
theorem nestedCode_wiretapII_top [Fintype F] [Fintype ι] [DecidableEq ι]
    (C₂ : Submodule F (ι → F)) [Fintype (⊤ : Submodule F (ι → F))] (T : Finset ι) :
    PMF.entropy
        ((PMF.uniformOfFintype (⊤ : Submodule F (ι → F))).map (nestedCodeSecret C₂ ⊤)) =
      (Module.finrank F (Cslib.BitString.orthogonal C₂) : ℝ) * Real.logb 2 (Fintype.card F) ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule F (ι → F))).map fun x : (⊤ : Submodule F (ι → F)) =>
          (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ ⊤ x)) =
      ((Module.finrank F (Cslib.BitString.orthogonal C₂) : ℝ) -
        (Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
          (Function.Embedding.subtype (· ∈ T))) : ℝ)) * Real.logb 2 (Fintype.card F) ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule F (ι → F))).map fun x : (⊤ : Submodule F (ι → F)) =>
          (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ ⊤ x)) =
      (Module.finrank F (Cslib.Code.punctureLinear (Cslib.BitString.orthogonal C₂)
        (Function.Embedding.subtype (· ∈ Tᶜ))) : ℝ) * Real.logb 2 (Fintype.card F) ∧
    PMF.mutualInfo
        ((PMF.uniformOfFintype (⊤ : Submodule F (ι → F))).map fun x : (⊤ : Submodule F (ι → F)) =>
          (fun i : T => (x : ι → F) i, nestedCodeSecret C₂ ⊤ x)) =
      (Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
        (Function.Embedding.subtype (· ∈ T))) : ℝ) * Real.logb 2 (Fintype.card F) := by
  have htop_orth : Cslib.BitString.orthogonal (⊤ : Submodule F (ι → F)) = ⊥ := by
    have h := Cslib.BitString.finrank_orthogonal_add_finrank (⊤ : Submodule F (ι → F))
    rw [finrank_top, Module.finrank_fintype_fun_eq_card] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hbot_shorten :
      Cslib.Code.shortenLinear (⊥ : Submodule F (ι → F))
        (Function.Embedding.subtype (· ∈ T)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have h0 : Cslib.Code.extend (Function.Embedding.subtype (· ∈ T)) z = 0 :=
      (Submodule.mem_bot F).mp ((Cslib.Code.mem_shortenLinear _ _ _).mp hz)
    have hz0 : Cslib.Code.extend (Function.Embedding.subtype (· ∈ T)) (0 : T → F) = 0 := by
      rw [← Cslib.Code.extendLinearMap_apply F F _, map_zero]
    exact Cslib.Code.extend_injective _ (h0.trans hz0.symm)
  have hbot_puncture :
      Cslib.Code.punctureLinear (⊥ : Submodule F (ι → F))
        (Function.Embedding.subtype (· ∈ Tᶜ)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rcases (Cslib.Code.mem_punctureLinear).mp hy with ⟨x, hx, rfl⟩
    rw [(Submodule.mem_bot F).mp hx]
    rfl
  have htop_dim : (Module.finrank F (⊤ : Submodule F (ι → F)) : ℝ) - (Module.finrank F C₂ : ℝ) =
      (Module.finrank F (Cslib.BitString.orthogonal C₂) : ℝ) := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    cast_linarith [Cslib.BitString.finrank_orthogonal_add_finrank C₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nestedCode_entropy_secret le_top, htop_dim]
  · rw [nestedCode_conditionalEntropy_dual_shorten le_top T, htop_dim, htop_orth, hbot_shorten,
      finrank_bot, Nat.cast_zero, sub_zero]
  · rw [nestedCode_conditionalEntropy_dual_puncture le_top T, htop_orth, hbot_puncture,
      finrank_bot, Nat.cast_zero, sub_zero]
  · rw [nestedCode_mutualInfo_eq le_top T, htop_orth, hbot_shorten,
      finrank_bot, Nat.cast_zero, sub_zero]

/-- **Nested Linear-Code Ramp Thresholds** ([Yamamoto1986], [OzarowWyner1984], [Wei1991]):
for nested linear codes `C₂ ≤ C₁` with `(d₁ : ℕ∞) ≤ minDist C₁` and `(d₂ : ℕ∞) ≤ minDist (C₂⊥)`,
coset coding over `C₁` is a `(d₂ - 1, |ι| - d₁ + 1)`-ramp scheme. -/
theorem nestedCode_isRampScheme [Finite F] [DecidableEq F] [Fintype ι]
    {C₂ C₁ : Submodule F (ι → F)} (hle : C₂ ≤ C₁) [Fintype C₁]
    {d₁ d₂ : ℕ}
    (hd₁ : (d₁ : ℕ∞) ≤ Cslib.Code.minDist (C₁ : Set (ι → F)))
    (hd₂ : (d₂ : ℕ∞) ≤ Cslib.Code.minDist (Cslib.BitString.orthogonal C₂ : Set (ι → F))) :
    IsRampScheme (d₂ - 1) (Fintype.card ι - d₁ + 1)
      (nestedCodeSecret C₂ C₁)
      (fun (i : ι) (x : C₁) => (x : ι → F) i)
      (PMF.uniformOfFintype C₁) := by
  classical
  let := Fintype.ofFinite F
  refine ⟨fun T hT => ?_, fun T hT => ?_⟩
  · have hTc_lt : Tᶜ.card < d₁ := by
      have hcard : T.card ≤ Fintype.card ι := Finset.card_le_univ T
      rw [Finset.card_compl]
      omega
    have hbot₁ : Cslib.Code.shortenLinear C₁ (Function.Embedding.subtype (· ∈ Tᶜ)) = ⊥ :=
      shortenLinear_eq_bot_of_card_lt_minDist C₁ _ (by
        rw [Fintype.card_coe]
        exact (Nat.cast_lt.mpr hTc_lt).trans_le hd₁)
    have hbot₂ : Cslib.Code.shortenLinear C₂ (Function.Embedding.subtype (· ∈ Tᶜ)) = ⊥ :=
      le_bot_iff.mp (hbot₁ ▸ shortenLinear_mono hle _)
    rw [nestedCode_conditionalEntropy_primal_shorten hle T, hbot₁, hbot₂]
    simp
  · have hbot₂ : Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
        (Function.Embedding.subtype (· ∈ T)) = ⊥ := by
      rcases Nat.eq_zero_or_pos d₂ with rfl | hd₂pos
      · have hT0 : T.card = 0 := Nat.le_zero.mp hT
        have hfin : Module.finrank F (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
            (Function.Embedding.subtype (· ∈ T))) = 0 := by
          have hle_fin := Submodule.finrank_le
            (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₂)
              (Function.Embedding.subtype (· ∈ T)))
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hT0] at hle_fin
          exact Nat.le_zero.mp hle_fin
        exact Submodule.finrank_eq_zero.mp hfin
      · exact shortenLinear_eq_bot_of_card_lt_minDist (Cslib.BitString.orthogonal C₂) _ (by
          rw [Fintype.card_coe]
          exact (Nat.cast_lt.mpr (by omega : T.card < d₂)).trans_le hd₂)
    have hbot₁ : Cslib.Code.shortenLinear (Cslib.BitString.orthogonal C₁)
        (Function.Embedding.subtype (· ∈ T)) = ⊥ :=
      le_bot_iff.mp (hbot₂ ▸ shortenLinear_mono (orthogonal_antitone hle) _)
    rw [nestedCode_conditionalEntropy_dual_shorten hle T, nestedCode_entropy_secret hle,
      hbot₁, hbot₂]
    simp

end NestedCodeRamp

end Cslib.Crypto.Protocols.SecretSharing
