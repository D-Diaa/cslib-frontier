/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.RampScheme.NestedCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Ramp Secret-Sharing and Wiretap II Concrete Witnesses

Concrete non-vacuity and sharpness witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.RampScheme` and
`CslibFrontier.Crypto.Protocols.SecretSharing.RampScheme.NestedCode`:

1. **Tight Packed Shamir `(t = 1, r = 3, n = 4)` linear ramp witness over `ZMod 7`** (`ℓ = 2`
   secrets at `![0, 1]`, `4` parties at `![2, 3, 4, 5]`):
   * `zmod7_isLinearRampScheme`: exact `IsLinearRampScheme 1 3`.
   * `zmod7_equivocation_profile`: exact linear equivocation `2 log₂ 7 → log₂ 7 → 0` across
     coalition sizes `1, 2, 3`.
   * `zmod7_yamamoto_sharp`: every party achieves `H(V_i) = log₂ 7 = H(S) / 2`, matching
     `yamamoto_max_shareEntropy_ge` and `yamamoto_card_secret_le_pow` (`49 ≤ 7 ^ 2`) with equality.
   * `zmod7_nonuniform_ramp`: arbitrary non-uniform secret prior `PMF.pure ![3, 5]` still
     satisfies `IsRampScheme 1 3`.
2. **Nested Linear-Code Wiretap II witness over `ZMod 2`, `Fin 3`** (`C₂ = span {111} ≤ C₁ = ⊤`,
   so `C₂⊥` is the `[3, 2, 2]` single-parity-check code):
   * `wiretap3_isRampScheme`: `IsRampScheme 1 3` from `minDist (C₂⊥) ≥ 2` and `minDist ⊤ ≥ 1`.
   * `wiretap3_equivocation_profile`: exact Wiretap II equivocation and leakage
     `H(S) = 2`, `H(S | X_{0}) = 2`, `H(S | X_{0,1}) = 1`, `H(S | X_{0,1,2}) = 0`.
-/

public section

namespace CslibFrontierTests.Crypto.RampScheme

open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

/-! ### 1. Tight Packed Shamir `(t = 1, r = 3, n = 4)` over `ZMod 7` -/

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Tight `(t = 1, d = 2, r = 3, n = 4, ℓ = 2)` packed Shamir parameters over `ZMod 7`. -/
@[expose] def params7 : PackedParams (ZMod 7) (Fin 2) (Fin 4) where
  privacyThreshold := 1
  degree := 2
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint := ![0, 1]
  secretPoint_injective := by decide
  partyPoint i := (i.val + 2 : ZMod 7)
  partyPoint_injective := by decide
  disjoint_points := by decide

theorem zmod7_isLinearRampScheme :
    IsLinearRampScheme 1 3
      (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
      (fun i p => packShare params7 p.1 p.2 i)
      (PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))) :=
  packedShamir_isLinearRampScheme params7 (by decide) (by decide)

theorem zmod7_equivocation_profile :
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => (fun i : ({0} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
      2 * Real.logb 2 7 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => (fun i : ({0, 1} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
      Real.logb 2 7 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => (fun i : ({0, 1, 2} : Finset (Fin 4)) => packShare params7 p.1 p.2 i, p.2)) =
      0 := by
  have hlin := zmod7_isLinearRampScheme
  have hS : PMF.entropy
      ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) =
      2 * Real.logb 2 7 := by
    simpa [ZMod.card] using packedShamir_entropy_secret params7
  refine ⟨?_, ?_, ?_⟩
  · rw [hlin.1.2 {0} (by decide), hS]
  · rw [hlin.2 {0, 1} (by decide) (by decide), hS]
    norm_num
    ring
  · exact hlin.1.1 {0, 1, 2} (by decide)

theorem zmod7_yamamoto_sharp (i : Fin 4) :
    PMF.entropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => packShare params7 p.1 p.2 i) =
      Real.logb 2 7 ∧
    PMF.entropy
        ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map
          fun p => packShare params7 p.1 p.2 i) =
      PMF.entropy
          ((PMF.uniformOfFintype (PackedRandomness params7 × (Fin 2 → ZMod 7))).map Prod.snd) /
        2 := by
  have h := packedShamir_yamamoto_sharp params7 (by decide) (by decide) i
  simpa [params7, ZMod.card] using h

theorem zmod7_nonuniform_ramp :
    IsRampScheme 1 3
      (Prod.snd : PackedRandomness params7 × (Fin 2 → ZMod 7) → (Fin 2 → ZMod 7))
      (fun i p => packShare params7 p.1 p.2 i)
      ((PMF.uniformOfFintype (PackedRandomness params7)).bind fun r =>
        (PMF.pure (![3, 5] : Fin 2 → ZMod 7)).map (r, ·)) :=
  packedShamir_isRampScheme_of_prior params7 (PMF.pure ![3, 5])

/-! ### 2. Nested Linear-Code Wiretap II Witness over `ZMod 2`, `Fin 3` -/

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Trivial decidability of membership in `⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)`. -/
local instance instDecidablePredMemTop3 :
    DecidablePred (· ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  fun _ => isTrue trivial

/-- The length-3 binary repetition code `C₂ = span {111} ≤ (Fin 3 → ZMod 2)`. -/
@[expose] def repCode3 : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ => 1}

private theorem mem_orthogonal_repCode3_iff (y : Fin 3 → ZMod 2) :
    y ∈ Cslib.BitString.orthogonal repCode3 ↔ y 0 + y 1 + y 2 = 0 := by
  rw [Cslib.BitString.mem_orthogonal]
  constructor
  · intro hy
    have h1 := hy (fun _ => 1) (Submodule.subset_span rfl)
    simpa [dotProduct, Fin.sum_univ_three, add_assoc] using h1
  · intro hy x hx
    rw [repCode3, Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_one]
    linear_combination c * hy

private theorem two_le_minDist_orthogonal_repCode3 :
    (2 : ℕ∞) ≤ Cslib.Code.minDist (Cslib.BitString.orthogonal repCode3 : Set (Fin 3 → ZMod 2)) := by
  rw [Cslib.Code.le_minDist_iff_hammingNorm]
  intro y hy hne
  have hsum : y 0 + y 1 + y 2 = 0 := (mem_orthogonal_repCode3_iff y).mp hy
  have hwt : 2 ≤ hammingNorm y :=
    (show ∀ v : Fin 3 → ZMod 2, v ≠ 0 → v 0 + v 1 + v 2 = 0 → 2 ≤ hammingNorm v by decide)
      y hne hsum
  exact_mod_cast hwt

private theorem one_le_minDist_top3 :
    (1 : ℕ∞) ≤
      Cslib.Code.minDist ((⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) : Set (Fin 3 → ZMod 2)) := by
  rw [Cslib.Code.le_minDist_iff_hammingNorm]
  intro y _ hne
  have hwt : 1 ≤ hammingNorm y := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hne)
  exact_mod_cast hwt

private theorem finrank_orthogonal_repCode3 :
    Module.finrank (ZMod 2) (Cslib.BitString.orthogonal repCode3) = 2 := by
  have h1 : Module.finrank (ZMod 2) repCode3 = 1 :=
    finrank_span_singleton (show (fun _ : Fin 3 => (1 : ZMod 2)) ≠ 0 by decide)
  have h2 := Cslib.BitString.finrank_orthogonal_add_finrank repCode3
  rw [h1, Fintype.card_fin] at h2
  omega

private theorem finrank_shorten_repCode3_pair :
    Module.finrank (ZMod 2)
      (Cslib.Code.shortenLinear (Cslib.BitString.orthogonal repCode3)
        (Function.Embedding.subtype (· ∈ ({0, 1} : Finset (Fin 3))))) = 1 := by
  let emb := Function.Embedding.subtype (· ∈ ({0, 1} : Finset (Fin 3)))
  let u : ({0, 1} : Finset (Fin 3)) → ZMod 2 := fun _ => 1
  have heq : Cslib.Code.shortenLinear (Cslib.BitString.orthogonal repCode3) emb =
      Submodule.span (ZMod 2) {u} := by
    ext z
    rw [Cslib.Code.mem_shortenLinear, mem_orthogonal_repCode3_iff, Submodule.mem_span_singleton]
    have h0 : Cslib.Code.extend emb z 0 = z ⟨0, by decide⟩ :=
      Cslib.Code.extend_emb emb z ⟨0, by decide⟩
    have h1 : Cslib.Code.extend emb z 1 = z ⟨1, by decide⟩ :=
      Cslib.Code.extend_emb emb z ⟨1, by decide⟩
    have h2 : Cslib.Code.extend emb z 2 = 0 :=
      Cslib.Code.extend_of_notMem _ _ fun j hj =>
        absurd ((show (j : Fin 3) = 2 from hj) ▸ j.property) (by decide)
    rw [h0, h1, h2, add_zero]
    constructor
    · intro hz
      refine ⟨z ⟨0, by decide⟩, funext fun ⟨i, hi⟩ => ?_⟩
      have h01 : z ⟨1, by decide⟩ = z ⟨0, by decide⟩ :=
        (show ∀ a b : ZMod 2, a + b = 0 → b = a by decide) _ _ hz
      rcases (show i = 0 ∨ i = 1 by simpa using hi) with rfl | rfl <;> simp [u, h01]
    · rintro ⟨c, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul, u, mul_one]
      exact (show ∀ x : ZMod 2, x + x = 0 by decide) c
  rw [heq]
  exact finrank_span_singleton fun h0 => by
    have := congrFun h0 ⟨0, by decide⟩
    revert this
    decide

theorem wiretap3_isRampScheme :
    IsRampScheme 1 3
      (nestedCodeSecret repCode3 (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)))
      (fun (i : Fin 3) (x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) => (x : Fin 3 → ZMod 2) i)
      (PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  nestedCode_isRampScheme (C₂ := repCode3) (C₁ := ⊤) le_top
    one_le_minDist_top3 two_le_minDist_orthogonal_repCode3

theorem wiretap3_equivocation_profile :
    PMF.entropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          (nestedCodeSecret repCode3 ⊤)) = 2 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          fun x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) =>
            (fun i : ({0} : Finset (Fin 3)) => (x : Fin 3 → ZMod 2) i,
              nestedCodeSecret repCode3 ⊤ x)) = 2 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          fun x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) =>
            (fun i : ({0, 1} : Finset (Fin 3)) => (x : Fin 3 → ZMod 2) i,
              nestedCodeSecret repCode3 ⊤ x)) = 1 ∧
    PMF.conditionalEntropy
        ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
          fun x : (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) =>
            (fun i : ({0, 1, 2} : Finset (Fin 3)) => (x : Fin 3 → ZMod 2) i,
              nestedCodeSecret repCode3 ⊤ x)) = 0 := by
  have hlog : Real.logb 2 (Fintype.card (ZMod 2)) = 1 := by
    rw [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hS :
      PMF.entropy
          ((PMF.uniformOfFintype (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2))).map
            (nestedCodeSecret repCode3 ⊤)) = 2 := by
    rw [(nestedCode_wiretapII_top repCode3 ∅).1, finrank_orthogonal_repCode3, hlog]
    norm_num
  have hramp := wiretap3_isRampScheme
  refine ⟨hS, ?_, ?_, ?_⟩
  · rw [hramp.2 {0} (by decide), hS]
  · rw [(nestedCode_wiretapII_top repCode3 {0, 1}).2.1, finrank_orthogonal_repCode3,
      finrank_shorten_repCode3_pair, hlog]
    norm_num
  · exact hramp.1 {0, 1, 2} (by decide)

end CslibFrontierTests.Crypto.RampScheme
