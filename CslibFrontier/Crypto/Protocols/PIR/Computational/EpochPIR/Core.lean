/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Core
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EpochPIR Core: Rotated Secrets, Bivariate Hint Products, Rounding, `Col`, and `RowSelector`

Formalizes the deterministic algebraic architecture and correctness of EpochPIR over
`Negacyclic (ZMod q) d` and `Negacyclic (ZMod Q) d'` using `RLWE.BFV.Basic`, `RLWE.CMuxTree`,
`RLWE.InspiRING.Basic`, and `ReInsPIRe.Core`:

1. **Rotated secrets & hint-product transpose** (`epochSecret`, `epochSecret_eq_rotMatrix_col`,
   `rotMatrix_negacyclicRev_eq_transpose`, `sum_abs_epochSecret_eq`,
   `mul_rotMatrix_row_eq_negacyclicRev`, `mulVec_epochSecret_eq_negacyclicRev`):
   defines the `k`-th rotated epoch secret `X^k * s mod (X^d + 1)` and proves that
   `(A * rotMatrix s.coeffs) r k = (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`,
   reducing `d` rotated SimplePIR secrets to one rank-`1` Module-LWE instance.
2. **Bivariate negacyclic hint products & windowing** (`hintKernel`, `hintProduct`,
   `hintBivariatePoly`, `hintProduct_eq_bivariateNegacyclicMul`, `hintWindowSlice`,
   `hintWindowProduct`, `hintWindowSliceSum`, `hintWindowProduct_eq_sliceSum`,
   `hintWindowProduct_eq_bivariate_slice`, `sum_hintWindowProduct_eq_hintProduct`,
   `hintProduct_phase_and_noise_le`, `hintProduct_phase_and_noise_le_of_mod_one`):
   expresses all `d` hint products simultaneously as a single bivariate negacyclic product in
   `Negacyclic (Negacyclic (ZMod Q) d') d`, proves exact width-`w` windowed slicing (`w ∣ d`),
   and bounds BFV hint-product noise by `(Q % q') * d * B_s + d * d' * (q' / 2) * B_ϵ`.
3. **Hint rounding & column selector `Col`** (`roundHint`, `roundAns`, `hintRoundingNoiseBound`,
   `hintRounding_error_le`, `colSelect`, `colSelectNoiseBound`, `colSelect_phase_and_noise_le`):
   applies `ZMod.modulusSwitch (q / 2 ^ r)` (`q' = q / 2 ^ r`, `p ∣ q'`) to `H` and `ans`, bounds
   the rounding error by `‖D *ᵥ e_k‖_∞ / 2 ^ r + (1 + ‖s‖₁) / 2`, and subtracts `W_{b, k}` from
   `Δ_{q'} • ans'^{(b)}_k` to obtain a BFV ciphertext encrypting column `D^{(b)}[:, j]`.
4. **Pluggable `RowSelector` & concrete `cmuxRowSelector`** (`RowSelector`,
   `RowSelector.CorrectWithNoiseBound`, `cmuxRowSelect`, `cmuxRowDecode`, `cmuxRowNoiseBound`,
   `cmuxRowSelector_deterministic_correct`, `cmuxRowSelector`, `cmuxRowSelector_correct`):
   modular row-selection interface instantiated via `cmuxTree`, `rgswExternalProduct` monomial
   folding, `asymModSwitch`, and `ZMod.modulusSwitch`.

## Scope and modeling boundaries

* **Pluggable components & deterministic correctness**: This core module proves exact algebraic
  identities and worst-case `ℓ_∞` noise bounds for key expansion, hint products, rounding, `Col`,
  and `cmuxRowSelector` given valid ciphertexts in support; adaptive privacy and end-to-end
  3-hybrid composition are proved in `EpochPIR.Security`.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.epochSecret`: `k`-th rotated epoch secret
  `X^k * s mod (X^d + 1)`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintKernel`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintProduct`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintBivariatePoly`: bivariate negacyclic hint product.
* `Cslib.Crypto.Protocols.PIR.Computational.roundHint`,
  `Cslib.Crypto.Protocols.PIR.Computational.roundAns`,
  `Cslib.Crypto.Protocols.PIR.Computational.colSelect`: rounded SimplePIR views and `Col`
  column-selector ciphertext.
* `Cslib.Crypto.Protocols.PIR.Computational.RowSelector`,
  `Cslib.Crypto.Protocols.PIR.Computational.cmuxRowSelector`: pluggable row-selector interface and
  its `cmuxTree` + monomial-fold + asymmetric modulus-switching instantiation.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.mul_rotMatrix_row_eq_negacyclicRev`: rotated-secret
  transpose identity linking `A * rotMatrix s.coeffs` to `negacyclicRev s.coeffs`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintProduct_eq_bivariateNegacyclicMul`,
  `Cslib.Crypto.Protocols.PIR.Computational.hintProduct_phase_and_noise_le`: bivariate hint
  product equivalence and BFV phase/noise bound.
* `Cslib.Crypto.Protocols.PIR.Computational.hintRounding_error_le`,
  `Cslib.Crypto.Protocols.PIR.Computational.colSelect_phase_and_noise_le`: rounding noise bound
  and `Col` BFV encryption correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.cmuxRowSelector_correct`: exact row selection under
  `RowSelector.CorrectWithNoiseBound`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
* [S. Angel, H. Chen, K. Laine, and S. Setty, *PIR with Compressed Queries and Amortized Query
  Processing*][AngelChenLaineSetty2018], IEEE S&P 2018.
-/

public section

open scoped BigOperators Matrix

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING Probability

/-! ### Shared Negacyclic Reversal & BFV Scaling Helpers -/

/-- Canonical index involution `i ↦ (if i = 0 then 0 else d - i)` on `Fin d` (`d ≠ 0`). -/
@[expose] def negacyclicRevFinEquiv (d : ℕ) (hd : d ≠ 0) : Fin d ≃ Fin d where
  toFun i :=
    if h : i.val = 0 then ⟨0, Nat.pos_of_ne_zero hd⟩
    else ⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero h)⟩
  invFun i :=
    if h : i.val = 0 then ⟨0, Nat.pos_of_ne_zero hd⟩
    else ⟨d - i.val, Nat.sub_lt (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero h)⟩
  left_inv i := by
    ext
    dsimp only
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : d - i.val ≠ 0 := by omega
      simp [h0, h1]
      omega
  right_inv i := by
    ext
    dsimp only
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : d - i.val ≠ 0 := by omega
      simp [h0, h1]
      omega

/-- At index `0`, `negacyclicRevFinEquiv` fixes `0`. -/
@[simp] theorem negacyclicRevFinEquiv_val_zero (d : ℕ) (hd : d ≠ 0) {i : Fin d}
    (h0 : i.val = 0) : negacyclicRevFinEquiv d hd i = i := by
  ext
  simp [negacyclicRevFinEquiv, h0]

/-- At nonzero index `i`, `(negacyclicRevFinEquiv d hd i).val = d - i.val`. -/
theorem negacyclicRevFinEquiv_val_ne_zero (d : ℕ) (hd : d ≠ 0) {i : Fin d} (h0 : i.val ≠ 0) :
    (negacyclicRevFinEquiv d hd i).val = d - i.val := by
  simp [negacyclicRevFinEquiv, h0]

/-- Reversal of `negacyclicRevFinEquiv d hd i` in `coeffs_negacyclicRev`. -/
theorem coeffs_negacyclicRev_revFin {R : Type*} [Ring R] {d : ℕ} (hd : d ≠ 0) (a : Fin d → R)
    (i : Fin d) :
    (negacyclicRev a).coeffs (negacyclicRevFinEquiv d hd i) =
      if i.val = 0 then a i else -a i := by
  by_cases h0 : i.val = 0
  · rw [negacyclicRevFinEquiv_val_zero d hd h0, coeffs_negacyclicRev, dite_eq_left h0,
      ite_eq_left h0]
  · have hne : (negacyclicRevFinEquiv d hd i).val ≠ 0 := by
      rw [negacyclicRevFinEquiv_val_ne_zero d hd h0]
      omega
    have hidx : (⟨d - (negacyclicRevFinEquiv d hd i).val, by omega⟩ : Fin d) = i := by
      ext
      simp only [negacyclicRevFinEquiv_val_ne_zero d hd h0]
      omega
    rw [coeffs_negacyclicRev, dite_eq_right hne, hidx, ite_eq_right h0]

/-- Modulo `Q`, `BFV.delta Q q * q = -(Q % q)`. -/
theorem delta_mul_mod_eq_neg_rem (Q q : ℕ) :
    (BFV.delta Q q : ZMod Q) * (q : ZMod Q) = -((Q % q : ℕ) : ZMod Q) := by
  have hQ0 : ((q * BFV.delta Q q + Q % q : ℕ) : ZMod Q) = 0 := by
    rw [BFV.delta, Nat.div_add_mod Q q, ZMod.natCast_self]
  push_cast at hQ0
  exact eq_neg_of_add_eq_zero_left (by linear_combination hQ0)

/-! ## Section 1: Rotated Secrets and Hint-Product Transpose Identity -/

/-- The `k`-th rotated epoch secret `X^k * s mod (X^d + 1)` as a coefficient vector `Fin d → R`.
This is column `k` of `rotMatrix s.coeffs`. -/
@[expose] def epochSecret {R : Type*} [CommRing R] {d : ℕ} (s : Negacyclic R d)
    (k : Fin d) : Fin d → R :=
  (negacyclicMonomial k.val * s).coeffs

/-- Entry `i` of `epochSecret s k` equals `rotMatrix s.coeffs i k`. -/
theorem epochSecret_eq_rotMatrix_col {R : Type*} [CommRing R] {d : ℕ} (s : Negacyclic R d)
    (i k : Fin d) :
    epochSecret s k i = rotMatrix s.coeffs i k := by
  rw [epochSecret, mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k]
  · simp [coeffs_negacyclicMonomial, Nat.mod_eq_of_lt k.isLt, Nat.div_eq_of_lt k.isLt]
  · intro j _ hjk
    have hne : k.val % d ≠ j.val := by
      rw [Nat.mod_eq_of_lt k.isLt]
      exact fun h => hjk (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · exact fun hk => absurd (Finset.mem_univ k) hk

/-- Entrywise absolute value of `epochSecret s k` over `ℤ` is bounded by `‖s‖_∞`. -/
theorem abs_epochSecret_le {d B_s : ℕ} {s : Negacyclic ℤ d}
    (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s) (k i : Fin d) :
    |epochSecret s k i| ≤ B_s := by
  rw [epochSecret_eq_rotMatrix_col]
  exact abs_rotMatrix_le hs i k

/-- Reducing `epochSecret` along a ring homomorphism commutes with `mapPoly`. -/
theorem epochSecret_mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (s : Negacyclic R d) (k i : Fin d) :
    f (epochSecret s k i) = epochSecret (mapPoly f s) k i := by
  simp only [epochSecret, ← mapPoly_negacyclicMonomial f k.val, ← map_mul, coeffs_mapPoly]

/-- `rotMatrix (negacyclicRev a).coeffs` is the matrix transpose `(rotMatrix a)ᵀ` for any
coefficient ring `R`. -/
theorem rotMatrix_negacyclicRev_eq_transpose {R : Type*} [Ring R] {d : ℕ} (a : Fin d → R) :
    rotMatrix (negacyclicRev a).coeffs = (rotMatrix a)ᵀ := by
  ext k j
  simp only [Matrix.transpose_apply, rotMatrix, Matrix.of_apply, coeffs_negacyclicRev]
  by_cases hjk : j.val ≤ k.val
  · rw [dite_eq_left hjk]
    by_cases hkj : k.val ≤ j.val
    · have hjk_eq : j.val = k.val := le_antisymm hjk hkj
      have h0 : k.val - j.val = 0 := by omega
      rw [dite_eq_left h0, dite_eq_left hkj]
      exact congrArg a (Fin.ext (by dsimp; omega))
    · have hne0 : k.val - j.val ≠ 0 := by omega
      rw [dite_eq_right hne0, dite_eq_right hkj]
      exact congrArg (fun x => -a x) (Fin.ext (by dsimp; omega))
  · have hkj : k.val ≤ j.val := by omega
    have hne0 : d + k.val - j.val ≠ 0 := by omega
    rw [dite_eq_right hjk, dite_eq_right hne0, dite_eq_left hkj, neg_neg]
    exact congrArg a (Fin.ext (by dsimp; omega))

/-- Every column `k` of `rotMatrix s.coeffs` over `ℤ` is a signed permutation of `s.coeffs`,
so its `ℓ₁` norm equals `‖s‖₁ = ∑ i, |s.coeffs i|`. -/
theorem sum_abs_epochSecret_eq {d : ℕ} (s : Negacyclic ℤ d) (k : Fin d) :
    ∑ i : Fin d, |epochSecret s k i| = ∑ i : Fin d, |s.coeffs i| := by
  have hd : d ≠ 0 := k.pos.ne'
  have hrow : ∑ i : Fin d, |epochSecret s k i| =
      ∑ i : Fin d, |rotMatrix (negacyclicRev s.coeffs).coeffs k i| :=
    Finset.sum_congr rfl fun i _ => by
      rw [epochSecret_eq_rotMatrix_col, rotMatrix_negacyclicRev_eq_transpose,
        Matrix.transpose_apply]
  rw [hrow, sum_abs_rotMatrix_apply, ← (negacyclicRevFinEquiv d hd).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffs_negacyclicRev_revFin hd]
  split_ifs <;> simp

/-- For any matrix `A : Matrix (Fin m) (Fin d) R`, row `r : Fin m`, and query column `k : Fin d`,
`(A * rotMatrix s.coeffs) r k = (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`. -/
theorem mul_rotMatrix_row_eq_negacyclicRev {R : Type*} [CommRing R] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) R) (s : Negacyclic R d) (r : Fin m) (k : Fin d) :
    (A * rotMatrix s.coeffs) r k =
      (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k := by
  rw [mul_comm (Negacyclic.ofCoeffs (A r)) (negacyclicRev s.coeffs), Negacyclic.coeffs_mul,
    negacyclicMul, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotMatrix_negacyclicRev_eq_transpose, Matrix.transpose_apply, Negacyclic.coeffs_ofCoeffs,
    mul_comm]

/-- Matrix-vector product `A *ᵥ epochSecret s k` at row `r` equals `(A * rotMatrix s.coeffs) r k`
and hence `(Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k`. -/
theorem mulVec_epochSecret_eq_negacyclicRev {R : Type*} [CommRing R] {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) R) (s : Negacyclic R d) (r : Fin m) (k : Fin d) :
    (A *ᵥ epochSecret s k) r =
      (Negacyclic.ofCoeffs (A r) * negacyclicRev s.coeffs).coeffs k := by
  rw [← mul_rotMatrix_row_eq_negacyclicRev A s r k, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [epochSecret_eq_rotMatrix_col]

/-! ## Section 2: Bivariate Negacyclic Hint Products and Windowed Slicing -/

/-- Extended negacyclic hint kernel `hintKernel hd H b t : Negacyclic ℤ d'` for block `b : Fin B`:
takes centered lifts `(H b i (t % d)).valMinAbs` negated by `(-1) ^ (t / d)`. -/
@[expose] def hintKernel {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) : Negacyclic ℤ d' :=
  (-1 : ℤ) ^ (t / d) •
    Negacyclic.ofCoeffs fun i : Fin d' =>
      (H b i ⟨t % d, Nat.mod_lt t (Nat.pos_of_ne_zero hd)⟩).valMinAbs

@[simp] theorem coeffs_hintKernel {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    (hintKernel hd H b t).coeffs i =
      (-1 : ℤ) ^ (t / d) * (H b i ⟨t % d, Nat.mod_lt t (Nat.pos_of_ne_zero hd)⟩).valMinAbs := rfl

/-- Shifting `t` by `d` negates `hintKernel hd H b t`:
`hintKernel hd H b (t + d) = -hintKernel hd H b t`. -/
theorem hintKernel_add_d {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) :
    hintKernel hd H b (t + d) = -hintKernel hd H b t := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  ext i
  simp only [coeffs_hintKernel, Negacyclic.coeffs_neg, Pi.neg_apply,
    Nat.add_div_right t hd_pos, Nat.add_mod_right, pow_succ]
  ring

/-- Every coefficient of `hintKernel hd H b t` has absolute value at most `q_hint / 2`. -/
theorem abs_hintKernel_le {B d' d q_hint : ℕ} [NeZero q_hint] (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (t : ℕ) (i : Fin d') :
    |(hintKernel hd H b t).coeffs i| ≤ (q_hint / 2 : ℕ) := by
  rw [coeffs_hintKernel, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)

/-- Bivariate-ready hint product `W_{b, k} := ∑ j : Fin d, hintKernel H b (j + k) * K j` over
`Ciphertext d' Q`. -/
@[expose] def hintProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (K : Fin d → Ciphertext d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ j : Fin d, castPoly (hintKernel hd H b (j.val + k.val)) * (K j).mask
  body := ∑ j : Fin d, castPoly (hintKernel hd H b (j.val + k.val)) * (K j).body

/-- Packed hint polynomial `H_b ∈ Negacyclic (Negacyclic (ZMod Q) d') d` whose `t`-th outer
coefficient is `castPoly (hintKernel hd H b t.val)`. -/
@[expose] def hintBivariatePoly {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) :
    Negacyclic (Negacyclic (ZMod Q) d') d :=
  Negacyclic.ofCoeffs fun t : Fin d => castPoly (hintKernel hd H b t.val)

private theorem sum_negacyclicRev_mul_eq_hintKernel {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (f : Fin d → Negacyclic (ZMod Q) d')
    (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b * negacyclicRev f).coeffs k =
      ∑ j : Fin d, castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) * f j := by
  let revIdx := negacyclicRevFinEquiv d hd
  rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, ← revIdx.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_lt := j.isLt
  have hk_lt := k.isLt
  have hrev_c := coeffs_negacyclicRev_revFin hd f j
  simp only [hintBivariatePoly, rotMatrix, Matrix.of_apply, Negacyclic.coeffs_ofCoeffs]
  rw [hrev_c]
  by_cases hj0 : j.val = 0
  · have hle : (revIdx j).val ≤ k.val := by
      change (negacyclicRevFinEquiv d hd j).val ≤ k.val
      rw [negacyclicRevFinEquiv_val_zero d hd hj0]
      omega
    change (if h : (negacyclicRevFinEquiv d hd j).val ≤ k.val then _ else _) * _ = _
    rw [dite_eq_left hle, negacyclicRevFinEquiv_val_zero d hd hj0, ite_eq_left hj0]
    simp only [hj0, Nat.sub_zero, zero_add, mul_comm]
  · have hrv : (negacyclicRevFinEquiv d hd j).val = d - j.val :=
      negacyclicRevFinEquiv_val_ne_zero d hd hj0
    rw [ite_eq_right hj0]
    change (if h : (negacyclicRevFinEquiv d hd j).val ≤ k.val then _ else _) * _ = _
    by_cases hle : (negacyclicRevFinEquiv d hd j).val ≤ k.val
    · have hadd_eq : j.val + k.val = (j.val + k.val - d) + d := by omega
      have hsub_eq : k.val - (negacyclicRevFinEquiv d hd j).val = j.val + k.val - d := by omega
      rw [dite_eq_left hle, hadd_eq, hintKernel_add_d hd H b, hsub_eq, map_neg, neg_mul, mul_neg,
        mul_comm]
    · have hsum_eq : d + k.val - (negacyclicRevFinEquiv d hd j).val = j.val + k.val := by omega
      rw [dite_eq_right hle, hsum_eq, neg_mul, mul_neg, neg_neg, mul_comm]

/-- **Bivariate negacyclic hint-product identity**: for both RLWE ciphertext components,
`hintProduct hd K H b k` is the `k`-th coefficient of the single bivariate negacyclic product
`hintBivariatePoly hd H b * negacyclicRev (fun j => (K j).{mask, body})` in
`Negacyclic (Negacyclic (ZMod Q) d') d`. -/
theorem hintProduct_eq_bivariateNegacyclicMul {B d' d q_hint Q : ℕ} (hd : d ≠ 0)
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b * negacyclicRev fun j => (K j).mask).coeffs k =
        (hintProduct hd K H b k).mask ∧
      (hintBivariatePoly (Q := Q) hd H b * negacyclicRev fun j => (K j).body).coeffs k =
        (hintProduct hd K H b k).body :=
  ⟨sum_negacyclicRev_mul_eq_hintKernel hd H b (fun j => (K j).mask) k,
    sum_negacyclicRev_mul_eq_hintKernel hd H b (fun j => (K j).body) k⟩

/-- Windowed slice of a `d`-tuple `x : Fin d → α` restricted to window `u : Fin (d / w)` of
width `w` (`w ∣ d`). -/
@[expose] def hintWindowSlice {α : Type*} [Zero α] {d : ℕ} (w : ℕ)
    (x : Fin d → α) (u : Fin (d / w)) : Fin d → α :=
  fun j => if j.val / w = u.val then x j else 0

/-- Windowed hint-product sum over window `u : Fin (d / w)` of width `w`. -/
@[expose] def hintWindowProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (w : ℕ)
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ j : Fin d, if j.val / w = u.val then
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).mask else 0
  body := ∑ j : Fin d, if j.val / w = u.val then
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).body else 0

/-- Direct `w`-term slice formula for `hintWindowProduct` when `w ∣ d`. -/
@[expose] def hintWindowSliceSum {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ}
    (hdvd : w ∣ d) (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) : Ciphertext d' Q where
  mask := ∑ l : Fin w,
    let j : Fin d := ⟨u.val * w + l.val, by
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      have := l.isLt; omega⟩
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).mask
  body := ∑ l : Fin w,
    let j : Fin d := ⟨u.val * w + l.val, by
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      have := l.isLt; omega⟩
    castPoly (hintKernel hd H b (j.val + k.val)) * (K j).body

private theorem sum_filter_eq_slice {R : Type*} [AddCommMonoid R] {d w : ℕ} (hw : 0 < w)
    (hdvd : w ∣ d) (u : Fin (d / w)) (g : Fin d → R) :
    (∑ j : Fin d, if j.val / w = u.val then g j else 0) =
      ∑ l : Fin w, g ⟨u.val * w + l.val, by
        have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
        rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
        have := l.isLt; omega⟩ := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun l _ => ⟨u.val * w + l.val, by
      have hmul : (u.val + 1) * w ≤ (d / w) * w := Nat.mul_le_mul_right w u.isLt
      rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
      have := l.isLt; omega⟩) ?_ ?_ ?_ ?_).symm
  · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mul_comm u.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt l.isLt, add_zero]
  · intro l₁ _ l₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val % w, Nat.mod_lt _ hw⟩, Finset.mem_univ _,
      Fin.ext (by dsimp only; rw [← hj, Nat.div_add_mod'])⟩
  · exact fun _ _ => rfl

/-- `hintWindowProduct` agrees with the `w`-term sum `hintWindowSliceSum` whenever `w ∣ d`. -/
theorem hintWindowProduct_eq_sliceSum {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ} (hw : w ≠ 0)
    (hdvd : w ∣ d) (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) :
    hintWindowProduct hd w K H b u k = hintWindowSliceSum hd hdvd K H b u k := by
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  rw [hintWindowProduct, hintWindowSliceSum]
  exact Ciphertext.ext (sum_filter_eq_slice hwpos hdvd u _)
    (sum_filter_eq_slice hwpos hdvd u _)

/-- Each `w`-window product matches the bivariate negacyclic product with
`hintWindowSlice w K u`. -/
theorem hintWindowProduct_eq_bivariate_slice {B d' d q_hint Q : ℕ} (hd : d ≠ 0) (w : ℕ)
    (K : Fin d → Ciphertext d' Q) (H : Fin B → Fin d' → Fin d → ZMod q_hint)
    (b : Fin B) (u : Fin (d / w)) (k : Fin d) :
    (hintBivariatePoly (Q := Q) hd H b *
        negacyclicRev (hintWindowSlice w (fun j => (K j).mask) u)).coeffs k =
        (hintWindowProduct hd w K H b u k).mask ∧
      (hintBivariatePoly (Q := Q) hd H b *
        negacyclicRev (hintWindowSlice w (fun j => (K j).body) u)).coeffs k =
        (hintWindowProduct hd w K H b u k).body := by
  rw [sum_negacyclicRev_mul_eq_hintKernel hd H b (hintWindowSlice w (fun j => (K j).mask) u) k,
    sum_negacyclicRev_mul_eq_hintKernel hd H b (hintWindowSlice w (fun j => (K j).body) u) k]
  constructor <;>
  · simp only [hintWindowProduct, hintWindowSlice]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- Summing all `d / w` windowed slices recovers the full `hintProduct` componentwise. -/
theorem sum_hintWindowProduct_eq_hintProduct {B d' d q_hint Q : ℕ} (hd : d ≠ 0) {w : ℕ}
    (hw : w ≠ 0) (hdvd : w ∣ d) (K : Fin d → Ciphertext d' Q)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    (∑ u : Fin (d / w), (hintWindowProduct hd w K H b u k).mask) = (hintProduct hd K H b k).mask ∧
      (∑ u : Fin (d / w), (hintWindowProduct hd w K H b u k).body) =
        (hintProduct hd K H b k).body := by
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  have hsum : ∀ g : Fin d → Negacyclic (ZMod Q) d',
      (∑ u : Fin (d / w), ∑ j : Fin d, if j.val / w = u.val then g j else 0) =
        ∑ j : Fin d, g j := fun g => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.val / w < d / w := by
      rw [Nat.div_lt_iff_lt_mul hwpos]
      exact lt_of_lt_of_eq j.isLt (Nat.div_mul_cancel hdvd).symm
    rw [Finset.sum_eq_single ⟨j.val / w, hj_lt⟩]
    · simp
    · intro u _ hu
      simp [show j.val / w ≠ u.val from fun h => hu (Fin.ext h.symm)]
    · exact fun hu => absurd (Finset.mem_univ _) hu
  have hlt : (∑ u : Fin (d / w), (hintWindowProduct hd w K H b u k).mask) =
      (hintProduct hd K H b k).mask := hsum _
  exact ⟨hlt, hsum _⟩

/-- Closed-form `ℓ_∞` noise bound for `hintProduct`:
`(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
@[expose] def hintProductNoiseBound (d d' q_hint Q B_s B_ϵ : ℕ) : ℕ :=
  (Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ

/-- Index bijection shifting `j : Fin d` to `(j + k) % d`, used to relate `hintKernel` sums to
`epochSecret` dot products. -/
@[expose] def shiftFinEquiv {d : ℕ} (k : Fin d) : Fin d ≃ Fin d where
  toFun j := ⟨(j.val + k.val) % d, Nat.mod_lt _ k.pos⟩
  invFun t :=
    if h : k.val ≤ t.val then ⟨t.val - k.val, by omega⟩
    else ⟨d + t.val - k.val, by have := t.isLt; omega⟩
  left_inv j := by
    ext
    dsimp only
    have hj := j.isLt
    have hk := k.isLt
    by_cases hlt : j.val + k.val < d
    · have hm : (j.val + k.val) % d = j.val + k.val := Nat.mod_eq_of_lt hlt
      rw [dite_eq_left (by omega)]
      dsimp
      omega
    · have hm : (j.val + k.val) % d = j.val + k.val - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [dite_eq_right (by omega)]
      dsimp
      omega
  right_inv t := by
    ext
    dsimp only
    have ht := t.isLt
    split_ifs with hle
    · dsimp
      rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt ht]
    · dsimp
      have hsum : d + t.val - k.val + k.val = d + t.val := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ht]

/-- Re-indexes the integer inner product of `hintKernel hd H b (j + k)` with `s_int` into the
rotated-secret inner product against `(H b i t).valMinAbs`. -/
theorem sum_hintKernel_mul_eq_dot_epochSecret {B d' d q_hint : ℕ} (hd : d ≠ 0)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (s_int : Negacyclic ℤ d)
    (k : Fin d) (i : Fin d') :
    (∑ j : Fin d, (hintKernel hd H b (j.val + k.val)).coeffs i * s_int.coeffs j) =
      ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  conv_rhs => rw [← (shiftFinEquiv k).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  have hk := k.isLt
  simp only [shiftFinEquiv, Equiv.coe_fn_mk, coeffs_hintKernel, epochSecret_eq_rotMatrix_col,
    rotMatrix, Matrix.of_apply]
  by_cases hlt : j.val + k.val < d
  · have hdiv : (j.val + k.val) / d = 0 := Nat.div_eq_of_lt hlt
    have hmod : (j.val + k.val) % d = j.val + k.val := Nat.mod_eq_of_lt hlt
    have hle : k.val ≤ (j.val + k.val) % d := by rw [hmod]; omega
    have hs_idx : (⟨(j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j :=
      Fin.ext (by dsimp; rw [hmod]; omega)
    rw [hdiv, pow_zero, one_mul, dite_eq_left hle, hs_idx, mul_comm]
  · have hsub_lt : j.val + k.val - d < d := by omega
    have hdiv : (j.val + k.val) / d = 1 := by
      have hdecomp : j.val + k.val = d * 1 + (j.val + k.val - d) := by omega
      rw [hdecomp, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hsub_lt, add_zero]
    have hmod : (j.val + k.val) % d = j.val + k.val - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
    have hnot : ¬ k.val ≤ (j.val + k.val) % d := by rw [hmod]; omega
    have hs_idx : (⟨d + (j.val + k.val) % d - k.val, by omega⟩ : Fin d) = j :=
      Fin.ext (by dsimp; rw [hmod]; omega)
    rw [hdiv, pow_one, dite_eq_right hnot, neg_one_mul, neg_mul, mul_neg, hs_idx, mul_comm]

/-- Magnitude and mod-`q_hint` quotient bound for the centered hint-secret inner product
`M_int = ∑ t, (H b i t).valMinAbs * epochSecret s_int k t`. -/
theorem hintProduct_wrapQuot_bound {B d' d q_hint B_s : ℕ} [NeZero q_hint]
    (s_int : Negacyclic ℤ d) (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) (i : Fin d') :
    let msg_i : ZMod q_hint := H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
    let M_int : ℤ := ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
    (q_hint : ℤ) ∣ M_int - (msg_i.val : ℤ) ∧
      |(M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)| ≤ (d * B_s : ℕ) := by
  dsimp only
  have hq_pos : 0 < q_hint := NeZero.pos q_hint
  set msg_i : ZMod q_hint := H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
  set M_int : ℤ := ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
  have hM_mod : (M_int : ZMod q_hint) = msg_i := by
    simp only [M_int, msg_i, dotProduct, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
    exact Finset.sum_congr rfl fun t _ =>
      congrArg (H b i t * ·) (epochSecret_mapPoly (Int.castRingHom (ZMod q_hint)) s_int k t)
  have hM_dvd : (q_hint : ℤ) ∣ M_int - (msg_i.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hM_mod, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  refine ⟨hM_dvd, ?_⟩
  have hM_bd : |M_int| ≤ (d * (q_hint / 2) * B_s : ℕ) :=
    calc |M_int|
        ≤ ∑ t : Fin d, |(H b i t).valMinAbs * epochSecret s_int k t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin d, ((q_hint / 2 : ℕ) : ℤ) * (B_s : ℤ) :=
          Finset.sum_le_sum fun t _ => by
            rw [abs_mul, ← Int.natCast_natAbs]
            exact mul_le_mul (Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _))
              (abs_epochSecret_le hs k t) (abs_nonneg _) (by positivity)
      _ = (d * (q_hint / 2) * B_s : ℕ) := by simp [Finset.sum_const]; ring
  by_cases hB0 : B_s = 0
  · have hM0 : M_int = 0 := abs_nonpos_iff.mp (by simpa [hB0] using hM_bd)
    have hm0 : msg_i = 0 := by simpa [hM0] using hM_mod.symm
    simp [hM0, hm0, hB0]
  · have hqK : (q_hint : ℤ) * |(M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)| =
        |M_int - (msg_i.val : ℤ)| := by
      conv_rhs => rw [← Int.mul_ediv_cancel' hM_dvd]
      rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hq_pos)]
    have hM2 : |M_int| ≤ ((d * B_s : ℕ) : ℤ) * (q_hint : ℤ) :=
      hM_bd.trans (Int.ofNat_le.mpr (by
        calc d * (q_hint / 2) * B_s ≤ d * q_hint * B_s :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
          _ = d * B_s * q_hint := by ring))
    have hbound : |M_int - (msg_i.val : ℤ)| < ((d * B_s + 1 : ℕ) : ℤ) * q_hint := by
      have htri := abs_sub M_int (msg_i.val : ℤ)
      rw [abs_of_nonneg (Int.natCast_nonneg _)] at htri
      have hq_lt : (msg_i.val : ℤ) < (q_hint : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt _)
      push_cast at hM2 ⊢; linarith
    have hlt_nat : q_hint * ((M_int - (msg_i.val : ℤ)) / (q_hint : ℤ)).natAbs <
        q_hint * (d * B_s + 1) := Int.ofNat_lt.mp (by
      rw [Nat.cast_mul, Int.natCast_natAbs, hqK]
      exact hbound.trans_eq (by push_cast; ring))
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt_nat))

/-- **Hint-product correctness and `ℓ_∞` noise bound**: evaluating `hintProduct hd K H b k` on
expanded BFV key ciphertexts `K` encrypting `s_int` (with `‖s_int‖_∞ ≤ B_s` and `‖ϵ_j‖_∞ ≤ B_ϵ`)
produces a BFV ciphertext encrypting `i ↦ (H b i) ⬝ᵥ epochSecret (castPoly s_int) k` with noise
bounded in `ℓ_∞` by `(Q % q_hint) * d * B_s + d * d' * (q_hint / 2) * B_ϵ`. -/
theorem hintProduct_phase_and_noise_le {B d' d q_hint Q B_s B_ϵ : ℕ}
    [NeZero q_hint] (hd : d ≠ 0)
    (z : Negacyclic (ZMod Q) d') (s_int : Negacyclic ℤ d)
    (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (K : Fin d → Ciphertext d' Q) (ϵ : Fin d → Negacyclic ℤ d')
    (hK : ∀ j : Fin d,
      (K j).phase z =
        (BFV.delta Q q_hint : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) d') (s_int.coeffs j : ZMod Q) +
          castPoly (ϵ j))
    (hϵ : ∀ (j : Fin d) (i : Fin d'), |(ϵ j).coeffs i| ≤ B_ϵ)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    let s_mod : Negacyclic (ZMod q_hint) d := castPoly (q := q_hint) s_int
    let msg : Negacyclic (ZMod q_hint) d' :=
      Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret s_mod k
    ∃ ϵ_W : Negacyclic ℤ d',
      (hintProduct hd K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) • castPoly (q := Q) (BFV.plainLift msg) + castPoly ϵ_W ∧
      ∀ i : Fin d', |ϵ_W.coeffs i| ≤ hintProductNoiseBound d d' q_hint Q B_s B_ϵ := by
  dsimp only
  let msg : Negacyclic (ZMod q_hint) d' :=
    Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret (castPoly (q := q_hint) s_int) k
  let M_int : Fin d' → ℤ := fun i => ∑ t : Fin d, (H b i t).valMinAbs * epochSecret s_int k t
  let K_wrap : Fin d' → ℤ := fun i => (M_int i - ((msg.coeffs i).val : ℤ)) / (q_hint : ℤ)
  let e_wrap : Negacyclic ℤ d' := Negacyclic.ofCoeffs fun i => -((Q % q_hint : ℕ) : ℤ) * K_wrap i
  let e_noise : Negacyclic ℤ d' := ∑ j : Fin d, hintKernel hd H b (j.val + k.val) * ϵ j
  refine ⟨e_wrap + e_noise, ?_, fun i => ?_⟩
  · have hphase : (hintProduct hd K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) •
          (∑ j : Fin d, (s_int.coeffs j : ZMod Q) •
            castPoly (q := Q) (hintKernel hd H b (j.val + k.val))) +
          castPoly (q := Q) e_noise := by
      have hterm : (hintProduct hd K H b k).phase z = ∑ j : Fin d,
          castPoly (q := Q) (hintKernel hd H b (j.val + k.val)) * (K j).phase z := by
        simp only [hintProduct, Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hterm]
      simp only [hK, mul_add, Finset.sum_add_distrib, e_noise, map_sum, map_mul]
      congr 1
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rw [hphase, map_add, ← add_assoc]
    congr 1
    ext i
    have hM_eq : M_int i = ((msg.coeffs i).val : ℤ) + (q_hint : ℤ) * K_wrap i := by
      have h := Int.mul_ediv_cancel' (hintProduct_wrapQuot_bound s_int hs H b k i).1
      dsimp only [K_wrap, M_int, msg] at h ⊢; linarith
    have hsum_cast : (∑ j : Fin d, (s_int.coeffs j : ZMod Q) *
        ((hintKernel hd H b (j.val + k.val)).coeffs i : ZMod Q)) = (M_int i : ZMod Q) := by
      dsimp only [M_int]
      rw [← sum_hintKernel_mul_eq_dot_epochSecret hd H b s_int k i, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Int.cast_mul, mul_comm]
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      Negacyclic.coeffs_sum, Finset.sum_apply, coeffs_mapPoly, Int.coe_castRingHom, smul_eq_mul,
      e_wrap]
    rw [hsum_cast, hM_eq]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, mul_add, ← mul_assoc,
      delta_mul_mod_eq_neg_rem Q q_hint, BFV.coeffs_plainLift]
    ring
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    have hw_bd : |e_wrap.coeffs i| ≤ ((Q % q_hint) * d * B_s : ℕ) := by
      simp only [e_wrap, neg_mul, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast mul_le_mul_of_nonneg_left
        (hintProduct_wrapQuot_bound s_int hs H b k i).2 (Int.natCast_nonneg _) |>.trans_eq
        (by push_cast; ring)
    have hn_bd : |e_noise.coeffs i| ≤ (d * d' * (q_hint / 2) * B_ϵ : ℕ) :=
      calc |e_noise.coeffs i|
          ≤ ∑ j : Fin d, |(hintKernel hd H b (j.val + k.val) * ϵ j).coeffs i| := by
            simp only [e_noise, Negacyclic.coeffs_sum, Finset.sum_apply]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, ((d' * (q_hint / 2) * B_ϵ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun j _ => by
              rw [Negacyclic.coeffs_mul]
              exact abs_negacyclicMul_le (abs_hintKernel_le hd H b (j.val + k.val)) (hϵ j) i
        _ = (d * d' * (q_hint / 2) * B_ϵ : ℕ) := by simp [Finset.sum_const]; ring
    simpa only [hintProductNoiseBound, Nat.cast_add] using
      (abs_add_le _ _).trans (add_le_add hw_bd hn_bd)

/-- Corollary of `hintProduct_phase_and_noise_le` when `Q ≡ 1 [MOD q_hint]` (`1 < q_hint`):
the wraparound noise term simplifies to `d * B_s`. -/
theorem hintProduct_phase_and_noise_le_of_mod_one {B d' d q_hint Q B_s B_ϵ : ℕ}
    [NeZero q_hint] (hd : d ≠ 0) (hq1 : 1 < q_hint) (hQmod : Q ≡ 1 [MOD q_hint])
    (z : Negacyclic (ZMod Q) d') (s_int : Negacyclic ℤ d)
    (hs : ∀ j : Fin d, |s_int.coeffs j| ≤ B_s)
    (K : Fin d → Ciphertext d' Q) (ϵ : Fin d → Negacyclic ℤ d')
    (hK : ∀ j : Fin d,
      (K j).phase z =
        (BFV.delta Q q_hint : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) d') (s_int.coeffs j : ZMod Q) +
          castPoly (ϵ j))
    (hϵ : ∀ (j : Fin d) (i : Fin d'), |(ϵ j).coeffs i| ≤ B_ϵ)
    (H : Fin B → Fin d' → Fin d → ZMod q_hint) (b : Fin B) (k : Fin d) :
    let s_mod : Negacyclic (ZMod q_hint) d := castPoly (q := q_hint) s_int
    let msg : Negacyclic (ZMod q_hint) d' :=
      Negacyclic.ofCoeffs fun i : Fin d' => H b i ⬝ᵥ epochSecret s_mod k
    ∃ ϵ_W : Negacyclic ℤ d',
      (hintProduct hd K H b k).phase z =
        (BFV.delta Q q_hint : ZMod Q) • castPoly (q := Q) (BFV.plainLift msg) + castPoly ϵ_W ∧
      ∀ i : Fin d', |ϵ_W.coeffs i| ≤ d * B_s + d * d' * (q_hint / 2) * B_ϵ := by
  obtain ⟨ϵ_W, hph, hbd⟩ := hintProduct_phase_and_noise_le hd z s_int hs K ϵ hK hϵ H b k
  have hmod : Q % q_hint = 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq1] using hQmod
  refine ⟨ϵ_W, hph, fun i => ?_⟩
  simpa [hintProductNoiseBound, hmod] using hbd i

/-! ## Section 3: Hint Rounding and Column Selector `Col` -/

/-- Round the hint matrix `H` from modulus `q` to modulus `q' = q / 2^r` using
`ZMod.modulusSwitch`. -/
@[expose] def roundHint {B d' d : ℕ} (r q : ℕ)
    (H : Fin B → Fin d' → Fin d → ZMod q) : Fin B → Fin d' → Fin d → ZMod (q / 2 ^ r) :=
  fun b i t => ZMod.modulusSwitch (q / 2 ^ r) (H b i t)

/-- Round the SimplePIR answer vector `ans` from modulus `q` to modulus `q' = q / 2^r` using
`ZMod.modulusSwitch`. -/
@[expose] def roundAns {B d' : ℕ} (r q : ℕ) (ans : Fin B → Fin d' → ZMod q) :
    Fin B → Fin d' → ZMod (q / 2 ^ r) :=
  fun b i => ZMod.modulusSwitch (q / 2 ^ r) (ans b i)

/-- Integer noise bound for `hintRounding_error_le`:
`⌊(B_De + 2^(r-1) * (1 + s_l1)) / 2^r⌋` for `r ≥ 1` (and `B_De` for `r = 0`). -/
@[expose] def hintRoundingNoiseBound (r B_De s_l1 : ℕ) : ℕ :=
  if r = 0 then B_De else (B_De + 2 ^ (r - 1) * (1 + s_l1)) / 2 ^ r

/-- Integer lift of `ZMod.modulusSwitch (q / 2 ^ r) x` when `2 ^ r ∣ q` (`[NeZero q]`), with
rounding remainder bounded by `2 ^ (r - 1)` (`2 * |x.val - 2^r * x'| ≤ 2^r`). -/
theorem two_mul_abs_two_pow_modulusSwitch_error_le {r q : ℕ} [NeZero q] (hr : 2 ^ r ∣ q)
    (x : ZMod q) :
    let x' : ℤ := round (((1 : ℚ) / (2 ^ r : ℕ)) * (x.val : ℤ))
    (x' : ZMod (q / 2 ^ r)) = ZMod.modulusSwitch (q / 2 ^ r) x ∧
      2 * |(x.val : ℤ) - (2 ^ r : ℤ) * x'| ≤ (2 ^ r : ℤ) := by
  dsimp only
  have h2r_pos : (0 : ℚ) < (2 ^ r : ℕ) := by positivity
  have hq_pos : 0 < q := NeZero.pos q
  have hq_eq : q = 2 ^ r * (q / 2 ^ r) := (Nat.mul_div_cancel' hr).symm
  have hratio : ((q / 2 ^ r : ℕ) : ℚ) / (q : ℚ) = (1 : ℚ) / (2 ^ r : ℕ) := by
    have hq_q : (q : ℚ) = ((2 ^ r : ℕ) : ℚ) * ((q / 2 ^ r : ℕ) : ℚ) := by exact_mod_cast hq_eq
    have hqp_pos : (0 : ℚ) < (q / 2 ^ r : ℕ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq_pos hr) (by positivity)
    rw [hq_q]
    field_simp [h2r_pos.ne', hqp_pos.ne']
  constructor
  · conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast x.val]
    rw [ZMod.modulusSwitch_intCast hq_pos.ne', hratio]
  · set x' : ℤ := round (((1 : ℚ) / (2 ^ r : ℕ)) * (x.val : ℤ))
    have h1 := mul_le_mul_of_nonneg_left
      (abs_sub_round (((1 : ℚ) / (2 ^ r : ℕ)) * (x.val : ℤ))) (show (0 : ℚ) ≤ 2 * (2 ^ r : ℕ) by
        positivity)
    have h2 : ((2 ^ r : ℕ) : ℚ) * |((1 : ℚ) / (2 ^ r : ℕ)) * (x.val : ℤ) - (x' : ℚ)| =
        |((x.val : ℤ) - (2 ^ r : ℤ) * x' : ℚ)| := by
      rw [← abs_of_pos h2r_pos, ← abs_mul]
      congr 1
      rw [abs_of_pos h2r_pos]
      field_simp [h2r_pos.ne']
      push_cast
      ring
    exact_mod_cast (show 2 * |((x.val : ℤ) - (2 ^ r : ℤ) * x' : ℚ)| ≤ ((2 ^ r : ℕ) : ℚ) by
      linarith)

/-- Combined SimplePIR answer expression `H *ᵥ epochSecret s k + D *ᵥ e_k + (q / p) • D[:, j]`
evaluated prior to `2^r` rounding. -/
@[expose] def roundedAnsExpr {B d' d : ℕ} (q p : ℕ) (s_int : Negacyclic ℤ d)
    (D : Fin B → Fin d' → Fin d → ZMod p) (H : Fin B → Fin d' → Fin d → ZMod q)
    (e_k : Fin d → ℤ) (j k : Fin d) : Fin B → Fin d' → ZMod q := fun b i =>
  H b i ⬝ᵥ epochSecret (castPoly (q := q) s_int) k +
    ∑ t : Fin d, ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
    ((q / p : ℕ) : ZMod q) * ((D b i j).val : ZMod q)

/-- Scaled integer remainder identity for rounding both `H` and `ans`: constructs `η` such that
`ans' - H' *ᵥ s' ≡ Δ' * D[:, j] + η [ZMOD q']` and
`2^r * η b i = (D *ᵥ e_k) b i + ∑ t, δ_H b i t * (epochSecret s_int k t) - δ_a b i` with
`2 * |δ_H| ≤ 2^r` and `2 * |δ_a| ≤ 2^r`. -/
theorem hintRounding_scaled_identity {B d' d r q p : ℕ} [NeZero q] [NeZero p]
    (hr : 2 ^ r ∣ q) (hp : p ∣ q / 2 ^ r)
    (s_int : Negacyclic ℤ d) (D : Fin B → Fin d' → Fin d → ZMod p)
    (H : Fin B → Fin d' → Fin d → ZMod q) (e_k : Fin d → ℤ) (j k : Fin d) :
    let q' := q / 2 ^ r
    let h'_int (b : Fin B) (i : Fin d') (t : Fin d) : ℤ :=
      round (((1 : ℚ) / (2 ^ r : ℕ)) * ((H b i t).val : ℤ))
    let a'_int (b : Fin B) (i : Fin d') : ℤ :=
      round (((1 : ℚ) / (2 ^ r : ℕ)) * ((roundedAnsExpr q p s_int D H e_k j k b i).val : ℤ))
    let δ_H (b : Fin B) (i : Fin d') (t : Fin d) : ℤ :=
      ((H b i t).val : ℤ) - (2 ^ r : ℤ) * h'_int b i t
    let δ_a (b : Fin B) (i : Fin d') : ℤ :=
      ((roundedAnsExpr q p s_int D H e_k j k b i).val : ℤ) - (2 ^ r : ℤ) * a'_int b i
    ∃ η : Fin B → Fin d' → ℤ,
      (∀ b i, roundAns r q (roundedAnsExpr q p s_int D H e_k j k) b i -
          roundHint r q H b i ⬝ᵥ epochSecret (castPoly (q := q') s_int) k =
        ((q' / p : ℕ) : ZMod q') * ((D b i j).val : ZMod q') + (η b i : ZMod q')) ∧
      (∀ b i, (2 ^ r : ℤ) * η b i = ∑ t : Fin d, ((D b i t).val : ℤ) * e_k t +
        ∑ t : Fin d, δ_H b i t * epochSecret s_int k t - δ_a b i) ∧
      (∀ b i t, 2 * |δ_H b i t| ≤ (2 ^ r : ℤ)) ∧
      (∀ b i, 2 * |δ_a b i| ≤ (2 ^ r : ℤ)) := by
  dsimp only
  set q' := q / 2 ^ r
  set Δ' := q' / p
  set ans := roundedAnsExpr q p s_int D H e_k j k
  have hq_eq : q = 2 ^ r * q' := (Nat.mul_div_cancel' hr).symm
  have hqp_eq : q / p = 2 ^ r * Δ' := by
    have hq_p : q = 2 ^ r * (p * Δ') := by rw [hq_eq, Nat.mul_div_cancel' hp]
    rw [hq_p, show 2 ^ r * (p * Δ') = p * (2 ^ r * Δ') by ring, Nat.mul_div_right _ (NeZero.pos p)]
  let h'_int (b : Fin B) (i : Fin d') (t : Fin d) : ℤ :=
    round (((1 : ℚ) / (2 ^ r : ℕ)) * ((H b i t).val : ℤ))
  let a'_int (b : Fin B) (i : Fin d') : ℤ :=
    round (((1 : ℚ) / (2 ^ r : ℕ)) * ((ans b i).val : ℤ))
  let rawSum (b : Fin B) (i : Fin d') : ℤ :=
    ∑ t : Fin d, ((H b i t).val : ℤ) * epochSecret s_int k t +
      ∑ t : Fin d, ((D b i t).val : ℤ) * e_k t + (2 ^ r * Δ' : ℤ) * ((D b i j).val : ℤ)
  have hraw_mod : ∀ b i, (rawSum b i : ZMod q) = ans b i := fun b i => by
    simp only [rawSum, ans, roundedAnsExpr, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val, hqp_eq]
    push_cast
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    exact epochSecret_mapPoly (Int.castRingHom (ZMod q)) s_int k t
  have hdvd_q : ∀ b i, (q : ℤ) ∣ ((ans b i).val : ℤ) - rawSum b i := fun b i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, hraw_mod b i, sub_self]
  let m_q (b : Fin B) (i : Fin d') : ℤ := (((ans b i).val : ℤ) - rawSum b i) / (q : ℤ)
  let η : Fin B → Fin d' → ℤ := fun b i =>
    a'_int b i - ∑ t : Fin d, h'_int b i t * epochSecret s_int k t -
      (Δ' : ℤ) * ((D b i j).val : ℤ) - (q' : ℤ) * m_q b i
  refine ⟨η, fun b i => ?_, fun b i => ?_,
    fun b i t => (two_mul_abs_two_pow_modulusSwitch_error_le hr (H b i t)).2,
    fun b i => (two_mul_abs_two_pow_modulusSwitch_error_le hr (ans b i)).2⟩
  · have hH_cast : ∀ t, roundHint r q H b i t = (h'_int b i t : ZMod q') :=
      fun t => (two_mul_abs_two_pow_modulusSwitch_error_le hr (H b i t)).1.symm
    have ha_cast : roundAns r q ans b i = (a'_int b i : ZMod q') :=
      (two_mul_abs_two_pow_modulusSwitch_error_le hr (ans b i)).1.symm
    have hs_eq : ∀ t, epochSecret (castPoly (q := q') s_int) k t =
        ((epochSecret s_int k t : ℤ) : ZMod q') :=
      fun t => (epochSecret_mapPoly (Int.castRingHom (ZMod q')) s_int k t).symm
    have hsum_cast : (∑ t : Fin d, (roundHint r q H b i t) *
        epochSecret (castPoly (q := q') s_int) k t) =
        ∑ t : Fin d, (h'_int b i t : ZMod q') * ((epochSecret s_int k t : ℤ) : ZMod q') :=
      Finset.sum_congr rfl fun t _ => by rw [hH_cast t, hs_eq t]
    rw [ha_cast, dotProduct, hsum_cast]
    simp only [η, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero]
    ring
  · have ha : ((ans b i).val : ℤ) = rawSum b i + (q : ℤ) * m_q b i := by
      have h := Int.mul_ediv_cancel' (hdvd_q b i); dsimp only [m_q]; linarith
    have hsum_H : (∑ t : Fin d, ((H b i t).val : ℤ) * epochSecret s_int k t) =
        (2 ^ r : ℤ) * (∑ t : Fin d, h'_int b i t * epochSecret s_int k t) +
          ∑ t : Fin d, (((H b i t).val : ℤ) - (2 ^ r : ℤ) * h'_int b i t) *
            epochSecret s_int k t := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hq_z : (q : ℤ) = (2 ^ r : ℤ) * (q' : ℤ) := by exact_mod_cast hq_eq
    dsimp only [rawSum, η] at ha ⊢; rw [hsum_H, hq_z] at ha; linarith

/-- Rational `ℓ_∞` bound on the hint-rounding remainder `η`:
`|(η b i : ℚ)| ≤ |(D *ᵥ e_k) b i| / 2^r + (1 + ‖s_int‖₁) / 2`. -/
theorem hintRounding_rat_error_le {d r : ℕ} (s_int : Negacyclic ℤ d) (k : Fin d)
    {de_int η_int δ_a : ℤ} {δ_H : Fin d → ℤ}
    (h2r : (2 ^ r : ℤ) * η_int = de_int + ∑ t : Fin d, δ_H t * epochSecret s_int k t - δ_a)
    (hδ_H : ∀ t, 2 * |δ_H t| ≤ (2 ^ r : ℤ)) (hδ_a : 2 * |δ_a| ≤ (2 ^ r : ℤ)) :
    |(η_int : ℚ)| ≤
      |(de_int : ℚ)| / (2 ^ r : ℚ) + (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2 := by
  have hq_2r : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
  have hsum_s : (∑ t : Fin d, |epochSecret s_int k t|) = ∑ t : Fin d, |s_int.coeffs t| :=
    sum_abs_epochSecret_eq s_int k
  have htri : (2 ^ r : ℤ) * |η_int| ≤
      |de_int| + (∑ t : Fin d, |δ_H t| * |epochSecret s_int k t| + |δ_a|) := by
    rw [← abs_of_pos (show (0 : ℤ) < 2 ^ r by positivity), ← abs_mul, h2r]
    have hsum_abs : |∑ t : Fin d, δ_H t * epochSecret s_int k t| ≤
        ∑ t : Fin d, |δ_H t| * |epochSecret s_int k t| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ => abs_mul _ _)
    linarith [abs_sub (de_int + ∑ t : Fin d, δ_H t * epochSecret s_int k t) δ_a,
      abs_add_le de_int (∑ t : Fin d, δ_H t * epochSecret s_int k t)]
  have hsum_q : ∑ t : Fin d, |(δ_H t : ℚ)| * |((epochSecret s_int k t : ℤ) : ℚ)| ≤
      ((2 ^ r : ℚ) / 2) * ∑ t : Fin d, (|s_int.coeffs t| : ℚ) := by
    have hsum_eq_q : (∑ t : Fin d, |((epochSecret s_int k t : ℤ) : ℚ)|) =
        ∑ t : Fin d, (|s_int.coeffs t| : ℚ) := by exact_mod_cast hsum_s
    calc ∑ t : Fin d, |(δ_H t : ℚ)| * |((epochSecret s_int k t : ℤ) : ℚ)|
        ≤ ∑ t : Fin d, ((2 ^ r : ℚ) / 2) * |((epochSecret s_int k t : ℤ) : ℚ)| :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
            (by have := hδ_H t; cast_linarith) (abs_nonneg _)
      _ = ((2 ^ r : ℚ) / 2) * ∑ t : Fin d, (|s_int.coeffs t| : ℚ) := by
          rw [← Finset.mul_sum, hsum_eq_q]
  have ha_q : |(δ_a : ℚ)| ≤ (2 ^ r : ℚ) / 2 := by cast_linarith [hδ_a]
  have hrat_mul : (2 ^ r : ℚ) * |(η_int : ℚ)| ≤
      |(de_int : ℚ)| + ((2 ^ r : ℚ) / 2) * (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) := by
    cast_linarith [htri, hsum_q, ha_q]
  calc |(η_int : ℚ)|
      = ((2 ^ r : ℚ) * |(η_int : ℚ)|) / (2 ^ r : ℚ) := by field_simp
    _ ≤ (|(de_int : ℚ)| +
          ((2 ^ r : ℚ) / 2) * (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ))) / (2 ^ r : ℚ) :=
        div_le_div_of_nonneg_right hrat_mul hq_2r.le
    _ = |(de_int : ℚ)| / (2 ^ r : ℚ) + (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2 := by
        field_simp

/-- Closed-form integer `ℓ_∞` bound `hintRoundingNoiseBound r B_De ‖s_int‖₁` for `η`. -/
theorem hintRounding_int_error_le {d r B_De : ℕ} (s_int : Negacyclic ℤ d) (k : Fin d)
    {de_int η_int δ_a : ℤ} {δ_H : Fin d → ℤ} (hde : |de_int| ≤ B_De)
    (h2r : (2 ^ r : ℤ) * η_int = de_int + ∑ t : Fin d, δ_H t * epochSecret s_int k t - δ_a)
    (hδ_H : ∀ t, 2 * |δ_H t| ≤ (2 ^ r : ℤ)) (hδ_a : 2 * |δ_a| ≤ (2 ^ r : ℤ)) :
    |η_int| ≤ hintRoundingNoiseBound r B_De (∑ t : Fin d, (s_int.coeffs t).natAbs) := by
  unfold hintRoundingNoiseBound
  have hsum_s : (∑ t : Fin d, |epochSecret s_int k t|) = ∑ t : Fin d, |s_int.coeffs t| :=
    sum_abs_epochSecret_eq s_int k
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0]
    have h2r0 : (2 ^ r : ℤ) = 1 := by simp [hr0]
    have hH0 : ∀ t, δ_H t = 0 := fun t => by
      have := hδ_H t; rw [h2r0] at this; exact abs_nonpos_iff.mp (by linarith)
    have ha0 : δ_a = 0 := by
      have := hδ_a; rw [h2r0] at this; exact abs_nonpos_iff.mp (by linarith)
    simp only [h2r0, one_mul, hH0, zero_mul, Finset.sum_const_zero, add_zero, ha0, sub_zero] at h2r
    rw [h2r]; exact hde
  · rw [ite_eq_right hr0]
    have h2r_split : (2 ^ r : ℤ) = 2 * (2 ^ (r - 1) : ℤ) := by
      exact_mod_cast (show 2 ^ r = 2 * 2 ^ (r - 1) by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ'])
    have hH_le : ∀ t, |δ_H t| ≤ (2 ^ (r - 1) : ℤ) := fun t => by have := hδ_H t; omega
    have ha_le : |δ_a| ≤ (2 ^ (r - 1) : ℤ) := by have := hδ_a; omega
    have hsum_bd : ∑ t : Fin d, |δ_H t * epochSecret s_int k t| ≤
        ∑ t : Fin d, (2 ^ (r - 1) : ℤ) * |epochSecret s_int k t| :=
      Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hH_le t) (abs_nonneg _)
    have hsum_nat : (∑ t : Fin d, (2 ^ (r - 1) : ℤ) * |epochSecret s_int k t|) =
        (2 ^ (r - 1) : ℤ) * ((∑ t : Fin d, (s_int.coeffs t).natAbs : ℕ) : ℤ) := by
      rw [← Finset.mul_sum, hsum_s, Nat.cast_sum]
      congr 1; exact Finset.sum_congr rfl fun t _ => (Int.natCast_natAbs _).symm
    have htri : (2 ^ r : ℤ) * |η_int| ≤
        ((B_De + 2 ^ (r - 1) * (1 + ∑ t : Fin d, (s_int.coeffs t).natAbs) : ℕ) : ℤ) := by
      rw [← abs_of_pos (show (0 : ℤ) < 2 ^ r by positivity), ← abs_mul, h2r]
      have h1 := (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hde ((Finset.abs_sum_le_sum_abs _ _).trans hsum_bd)))
        ha_le)
      rw [hsum_nat] at h1
      exact h1.trans_eq (by push_cast; ring)
    have hnat : η_int.natAbs * 2 ^ r ≤
        B_De + 2 ^ (r - 1) * (1 + ∑ t : Fin d, (s_int.coeffs t).natAbs) := by
      rw [← Int.ofNat_le, Nat.cast_mul, mul_comm, Int.natCast_natAbs]; exact htri
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le (by positivity)).mpr hnat)

/-- **Hint-rounding error bound**: for `2^r ∣ q` (`q' = q / 2^r`) and `p ∣ q'` (`Δ' = q' / p`),
rounding `H` and `ans_k = H *ᵥ epochSecret s k + D *ᵥ e_k + (q / p) • D[:, j]` gives
`ans'_k - H' *ᵥ epochSecret s' k ≡ Δ' • D[:, j] + η_k [ZMOD q']` with
`‖η_k‖_∞ ≤ ‖D *ᵥ e_k‖_∞ / 2^r + (1 + ‖s‖₁) / 2` (and integer bound `hintRoundingNoiseBound`). -/
theorem hintRounding_error_le {B d' d r q p B_De : ℕ} [NeZero q] [NeZero p]
    (hr : 2 ^ r ∣ q) (hp : p ∣ q / 2 ^ r)
    (s_int : Negacyclic ℤ d) (D : Fin B → Fin d' → Fin d → ZMod p)
    (H : Fin B → Fin d' → Fin d → ZMod q) (e_k : Fin d → ℤ)
    (he_De : ∀ b i, |∑ t : Fin d, ((D b i t).val : ℤ) * e_k t| ≤ B_De) (j k : Fin d) :
    let q' := q / 2 ^ r
    let Δ' := q' / p
    let s_q : Negacyclic (ZMod q) d := castPoly (q := q) s_int
    let s_q' : Negacyclic (ZMod q') d := castPoly (q := q') s_int
    let ans : Fin B → Fin d' → ZMod q := fun b i =>
      H b i ⬝ᵥ epochSecret s_q k + ∑ t : Fin d, ((D b i t).val : ZMod q) * (e_k t : ZMod q) +
        ((q / p : ℕ) : ZMod q) * ((D b i j).val : ZMod q)
    let H' := roundHint r q H
    let ans' := roundAns r q ans
    ∃ η : Fin B → Fin d' → ℤ,
      (∀ b i, ans' b i - H' b i ⬝ᵥ epochSecret s_q' k =
        (Δ' : ZMod q') * ((D b i j).val : ZMod q') + (η b i : ZMod q')) ∧
      (∀ b i, |(η b i : ℚ)| ≤
        |(∑ t : Fin d, ((D b i t).val : ℤ) * e_k t : ℚ)| / (2 ^ r : ℚ) +
          (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2) ∧
      (∀ b i, |η b i| ≤ hintRoundingNoiseBound r B_De (∑ t : Fin d, (s_int.coeffs t).natAbs)) := by
  let ans : Fin B → Fin d' → ZMod q := roundedAnsExpr q p s_int D H e_k j k
  change ∃ η : Fin B → Fin d' → ℤ,
    (∀ b i, roundAns r q ans b i - roundHint r q H b i ⬝ᵥ epochSecret (castPoly (q := q / 2 ^ r)
        s_int) k =
      ((q / 2 ^ r / p : ℕ) : ZMod (q / 2 ^ r)) * ((D b i j).val : ZMod (q / 2 ^ r)) +
        (η b i : ZMod (q / 2 ^ r))) ∧
    (∀ b i, |(η b i : ℚ)| ≤
      |(∑ t : Fin d, ((D b i t).val : ℤ) * e_k t : ℚ)| / (2 ^ r : ℚ) +
        (1 + ∑ t : Fin d, (|s_int.coeffs t| : ℚ)) / 2) ∧
    (∀ b i, |η b i| ≤ hintRoundingNoiseBound r B_De (∑ t : Fin d, (s_int.coeffs t).natAbs))
  obtain ⟨η, hmod, h2r, hδ_H, hδ_a⟩ := hintRounding_scaled_identity hr hp s_int D H e_k j k
  refine ⟨η, hmod, fun b i => ?_, fun b i => ?_⟩
  · have h := hintRounding_rat_error_le s_int k (h2r b i) (hδ_H b i) (hδ_a b i)
    simpa only [Int.cast_sum, Int.cast_mul] using h
  · exact hintRounding_int_error_le s_int k (he_De b i) (h2r b i) (hδ_H b i) (hδ_a b i)

/-- **Column selector `Col`**: subtracts the precomputed homomorphic hint product `W_{b, k}` from
`(0, Δ_{q'} • ans'^{(b)}_k)` in `Ciphertext d' Q`. -/
@[expose] def colSelect {d' q' Q : ℕ} (ans'_b : Fin d' → ZMod q') (W_bk : Ciphertext d' Q) :
    Ciphertext d' Q :=
  ⟨0, (BFV.delta Q q' : ZMod Q) • Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q)⟩ - W_bk

/-- Closed-form `ℓ_∞` column-selector noise bound: `Δ_{q'} * B_η + B_W + (Q % q')`. -/
@[expose] def colSelectNoiseBound (q' Q B_η B_W : ℕ) : ℕ :=
  BFV.delta Q q' * B_η + B_W + Q % q'

/-- Modulo-`q'` wraparound quotient `K' i` for column selection satisfies `|K' i| ≤ 1` when
`2 ≤ p`, `p ∣ q'`, and `‖η_b‖_∞ ≤ q' / p`. -/
theorem colSelect_wrapQuot_bound {p q' : ℕ} [NeZero p] [NeZero q']
    (hp2 : 2 ≤ p) (hp_dvd : p ∣ q') (h_dot a'_b : ZMod q') (D_col : ZMod p) (η_b : ℤ)
    {B_η : ℕ} (hη : |η_b| ≤ B_η) (hη_le : B_η ≤ q' / p)
    (h_ans : a'_b - h_dot = ((q' / p : ℕ) : ZMod q') * (D_col.val : ZMod q') + (η_b : ZMod q')) :
    let Δ' := q' / p
    let num : ℤ := (a'_b.val : ℤ) - (h_dot.val : ℤ) - (Δ' : ℤ) * (D_col.val : ℤ) - η_b
    (q' : ℤ) ∣ num ∧ |num / (q' : ℤ)| ≤ 1 := by
  dsimp only
  set Δ' := q' / p
  set num : ℤ := (a'_b.val : ℤ) - (h_dot.val : ℤ) - (Δ' : ℤ) * (D_col.val : ℤ) - η_b
  have hq'_pos : 0 < q' := NeZero.pos q'
  have hq'_eq : q' = p * Δ' := (Nat.mul_div_cancel' hp_dvd).symm
  have hdvd : (q' : ℤ) ∣ num := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [num]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h_ans]
    ring
  refine ⟨hdvd, ?_⟩
  have ha_lt : (a'_b.val : ℤ) < q' := Int.ofNat_lt.mpr (ZMod.val_lt _)
  have ha_nn : (0 : ℤ) ≤ a'_b.val := Int.natCast_nonneg _
  have hh_lt : (h_dot.val : ℤ) < q' := Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hh_nn : (0 : ℤ) ≤ h_dot.val := Int.natCast_nonneg _
  have hD_le : (Δ' : ℤ) * (D_col.val : ℤ) ≤ (q' : ℤ) - Δ' := by
    have hm : Δ' * D_col.val ≤ Δ' * (p - 1) :=
      Nat.mul_le_mul_left Δ' (Nat.le_sub_one_of_lt (ZMod.val_lt _))
    have hmul : Δ' * (p - 1) + Δ' = q' := by
      calc Δ' * (p - 1) + Δ' = Δ' * ((p - 1) + 1) := by ring
        _ = p * Δ' := by rw [Nat.sub_add_cancel (by omega)]; ring
        _ = q' := hq'_eq.symm
    omega
  have hD_nn : (0 : ℤ) ≤ (Δ' : ℤ) * (D_col.val : ℤ) := by positivity
  have hη_bd : |η_b| ≤ Δ' := hη.trans (Int.ofNat_le.mpr hη_le)
  have hη_lo : -(Δ' : ℤ) ≤ η_b := (abs_le.mp hη_bd).1
  have hη_hi : η_b ≤ Δ' := (abs_le.mp hη_bd).2
  have hΔ_le : 2 * Δ' ≤ q' := by rw [hq'_eq]; exact Nat.mul_le_mul_right Δ' hp2
  have hnum_abs : |num| < 2 * (q' : ℤ) := by
    rw [abs_lt]; constructor <;> dsimp [num] <;> linarith
  have hqK : (q' : ℤ) * |num / (q' : ℤ)| < 2 * (q' : ℤ) := by
    calc (q' : ℤ) * |num / (q' : ℤ)|
        = |num| := by
          conv_rhs => rw [← Int.mul_ediv_cancel' hdvd]
          rw [abs_mul, abs_of_pos (show (0 : ℤ) < q' by exact_mod_cast hq'_pos)]
      _ < 2 * (q' : ℤ) := hnum_abs
  nlinarith

/-- **Column-selector BFV correctness and `ℓ_∞` noise bound**: whenever `p ∣ q'`, `2 ≤ p`,
`Q % q' < p`, `W_{b, k}` encrypts `Δ_{q'} • h_dot` with noise `≤ B_W`, and
`ans'_b - h_dot ≡ (q' / p) • D_col + η_b [ZMOD q']` with `‖η_b‖_∞ ≤ B_η ≤ q' / p`,
`colSelect ans'_b W_{b, k}` is a BFV encryption of `D_col` under `z` with
`‖e_Col‖_∞ ≤ Δ_{q'} * B_η + B_W + (Q % q')`. -/
theorem colSelect_phase_and_noise_le {d' p q' Q B_η B_W : ℕ}
    [NeZero p] [NeZero q'] (hp2 : 2 ≤ p) (hp_dvd : p ∣ q') (hQ_rem : Q % q' < p)
    (z : Negacyclic (ZMod Q) d') (W_bk : Ciphertext d' Q) (h_dot : Fin d' → ZMod q')
    (ϵ_W : Negacyclic ℤ d')
    (hW : W_bk.phase z =
      (BFV.delta Q q' : ZMod Q) • castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs h_dot)) +
        castPoly ϵ_W)
    (hϵ_W : ∀ i : Fin d', |ϵ_W.coeffs i| ≤ B_W)
    (ans'_b : Fin d' → ZMod q') (D_col : Fin d' → ZMod p) (η_b : Fin d' → ℤ)
    (h_ans : ∀ i : Fin d',
      ans'_b i - h_dot i = ((q' / p : ℕ) : ZMod q') * ((D_col i).val : ZMod q') + (η_b i : ZMod q'))
    (hη : ∀ i : Fin d', |η_b i| ≤ B_η) (hη_le : B_η ≤ q' / p) :
    ∃ e_Col : Negacyclic ℤ d',
      (colSelect ans'_b W_bk).phase z =
        (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs D_col)) +
          castPoly e_Col ∧
      ∀ i : Fin d', |e_Col.coeffs i| ≤ colSelectNoiseBound q' Q B_η B_W := by
  have hp_pos : 0 < p := by omega
  set Δ' := q' / p
  have hΔ_eq : BFV.delta Q p = Δ' * BFV.delta Q q' := by
    have hQ : Q = p * (Δ' * BFV.delta Q q') + Q % q' := by
      have h := Nat.div_add_mod Q q'
      dsimp only [BFV.delta]
      calc Q = q' * (Q / q') + Q % q' := h.symm
        _ = (p * Δ') * (Q / q') + Q % q' := by rw [(Nat.mul_div_cancel' hp_dvd).symm]
        _ = p * (Δ' * (Q / q')) + Q % q' := by ring
    have hdiv : Q / p = (p * (Δ' * BFV.delta Q q') + Q % q') / p := congrArg (· / p) hQ
    rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hQ_rem, add_zero] at hdiv
    exact hdiv
  let K' : Fin d' → ℤ := fun i =>
    (((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) -
      (Δ' : ℤ) * ((D_col i).val : ℤ) - η_b i) / (q' : ℤ)
  let e_Col : Negacyclic ℤ d' :=
    Negacyclic.ofCoeffs (fun i =>
      (BFV.delta Q q' : ℤ) * η_b i - ((Q % q' : ℕ) : ℤ) * K' i) - ϵ_W
  refine ⟨e_Col, ?_, fun i => ?_⟩
  · rw [colSelect, Ciphertext.phase_sub, hW]
    have h0 : Ciphertext.phase z ⟨0, (BFV.delta Q q' : ZMod Q) •
        Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q)⟩ =
        (BFV.delta Q q' : ZMod Q) • Negacyclic.ofCoeffs fun i => ((ans'_b i).val : ZMod Q) := by
      simp [Ciphertext.phase]
    rw [h0]
    ext i
    have hdvd_i := (colSelect_wrapQuot_bound hp2 hp_dvd (h_dot i) (ans'_b i) (D_col i) (η_b i)
      (hη i) hη_le (h_ans i)).1
    have hdiff_i : ((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) =
        (Δ' : ℤ) * ((D_col i).val : ℤ) + η_b i + (q' : ℤ) * K' i := by
      have h := Int.mul_ediv_cancel' hdvd_i
      dsimp only [K'] at h ⊢
      linarith
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffs_mapPoly, Int.coe_castRingHom,
      BFV.coeffs_plainLift, e_Col, Int.cast_natCast]
    have hlhs : (BFV.delta Q q' : ZMod Q) * ((ans'_b i).val : ZMod Q) -
        ((BFV.delta Q q' : ZMod Q) * ((h_dot i).val : ZMod Q) + (ϵ_W.coeffs i : ZMod Q)) =
        (BFV.delta Q q' : ZMod Q) *
          ((((ans'_b i).val : ℤ) - ((h_dot i).val : ℤ) : ℤ) : ZMod Q) -
          (ϵ_W.coeffs i : ZMod Q) := by push_cast; ring
    rw [hlhs, hdiff_i]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, mul_add, ← mul_assoc (BFV.delta Q q' : ZMod Q) (q' : ZMod Q),
      delta_mul_mod_eq_neg_rem Q q', ← mul_assoc (BFV.delta Q q' : ZMod Q) (Δ' : ZMod Q),
      mul_comm (BFV.delta Q q' : ZMod Q) Δ', ← Nat.cast_mul Δ' (BFV.delta Q q'), ← hΔ_eq]
    ring
  · simp only [e_Col, Negacyclic.coeffs_sub, Pi.sub_apply, colSelectNoiseBound]
    have hK'_bd : |K' i| ≤ 1 := (colSelect_wrapQuot_bound hp2 hp_dvd (h_dot i) (ans'_b i)
      (D_col i) (η_b i) (hη i) hη_le (h_ans i)).2
    have h1 : |(BFV.delta Q q' : ℤ) * η_b i| ≤ (BFV.delta Q q' : ℤ) * (B_η : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hη i) (Int.natCast_nonneg _)
    have h2 : |((Q % q' : ℕ) : ℤ) * K' i| ≤ ((Q % q' : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      simpa using mul_le_mul_of_nonneg_left hK'_bd (Int.natCast_nonneg (Q % q'))
    have htri := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) (hϵ_W i))
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    linarith

/-! ## Section 4: Pluggable `RowSelector` Interface and `cmuxRowSelector` -/

/-- Pluggable row-selector interface abstracting any scheme mapping `B` column-selected RLWE
ciphertexts in `Ciphertext d' Q` (encrypting `B * d'` rows of `D[:, j]`) to a compressed response
decoding `D[i*, j]`. -/
structure RowSelector (d' Q p B : ℕ) where
  /-- Row-selector secret key type. -/
  SecretKey : Type
  /-- Public / evaluation key type. -/
  EvalKey : Type
  /-- Per-query row-selection query message type. -/
  Query : Type
  /-- Server response type. -/
  Resp : Type
  /-- Underlying RLWE secret key in `Negacyclic (ZMod Q) d'` shared with `Col`. -/
  rlweSecret : SecretKey → Negacyclic (ZMod Q) d'
  /-- Randomized key generation sampling `(sk, ek)`. -/
  keyGen : ProbComp (SecretKey × EvalKey)
  /-- Randomized query generation for target row `(bStar, lStar) : Fin B × Fin d'`. -/
  query : SecretKey → EvalKey → (Fin B × Fin d') → ProbComp Query
  /-- Deterministic server row selection over `B` column-selected RLWE ciphertexts. -/
  select : EvalKey → Query → (Fin B → Ciphertext d' Q) → Resp
  /-- Deterministic client response decoding returning the database entry in `ZMod p`. -/
  decode : SecretKey → (Fin B × Fin d') → Resp → ZMod p

/-- Noise-tolerance correctness predicate for a `RowSelector`: whenever every block `C b` is a BFV
encryption of `cols b` under `Row.rlweSecret sk` with `ℓ_∞` noise at most `B_in`, every supported
key/query execution recovers `(cols bStar).coeffs lStar` exactly. -/
@[expose] def RowSelector.CorrectWithNoiseBound {d' Q p B : ℕ}
    (Row : RowSelector d' Q p B) (B_in : ℕ) : Prop :=
  ∀ (sk : Row.SecretKey) (ek : Row.EvalKey),
    (sk, ek) ∈ (ProbComp.eval Row.keyGen).support →
    ∀ (bStar : Fin B) (lStar : Fin d') (q_row : Row.Query),
      q_row ∈ (ProbComp.eval (Row.query sk ek (bStar, lStar))).support →
      ∀ (cols : Fin B → Negacyclic (ZMod p) d') (C : Fin B → Ciphertext d' Q)
        (e_in : Fin B → Negacyclic ℤ d'),
        (∀ b : Fin B,
          (C b).phase (Row.rlweSecret sk) =
            (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift (cols b)) +
              castPoly (e_in b)) →
        (∀ (b : Fin B) (l : Fin d'), |(e_in b).coeffs l| ≤ B_in) →
        Row.decode sk (bStar, lStar) (Row.select ek q_row C) = (cols bStar).coeffs lStar

/-- Concrete server selection for `cmuxRowSelector`: runs `cmuxTree` (`2^v → 1`),
`rgswExternalProduct` monomial folding (slot `lStar → 0`), and `asymModSwitch qA qB`. -/
@[expose] def cmuxRowSelect {d' Q : ℕ} (v bDec ℓ qA qB : ℕ)
    (sel : Fin v → RGSWCiphertext d' Q ℓ) (C_mono : RGSWCiphertext d' Q ℓ)
    (C : Fin (2 ^ v) → Ciphertext d' Q) : AsymRLWECt d' qA qB :=
  asymModSwitch qA qB (rgswExternalProduct bDec ℓ C_mono (cmuxTree bDec ℓ v sel C))

/-- Concrete client decoding for `cmuxRowSelector`: rescales `AsymRLWECt d' qA qB` back to `Q`,
computes `Ciphertext.phase z`, reads slot `0`, and runs `ZMod.modulusSwitch p`. -/
@[expose] def cmuxRowDecode {d' Q p qA qB : ℕ} (hd' : d' ≠ 0) (z : Negacyclic (ZMod Q) d')
    (resp : AsymRLWECt d' qA qB) : ZMod p :=
  ZMod.modulusSwitch p
    (((asymModRescale Q resp).phase z).coeffs ⟨0, Nat.pos_of_ne_zero hd'⟩)

/-- Closed-form `ℓ_∞` noise added by `cmuxRowSelect`: `(v + 1)` RGSW external products plus
asymmetric `(qA, qB)` modulus switching. -/
@[expose] def cmuxRowNoiseBound (d' v bDec ℓ B_rgsw Q qA qB B_z : ℕ) : ℕ :=
  (v + 1) * (2 * ℓ * d' * (2 ^ bDec - 1 : ℕ) * B_rgsw) +
    asymModSwitchNoiseBound Q qA qB d' B_z

/-- Extracts the `d' / d' = 1` strided phase expansion for a `cmuxTree` output so
`rgswExternalProduct_monomialFold_correct` rotates slot `lStar` to coefficient `0`. -/
theorem cmuxTree_slot_phase_for_monomialFold {d' Q p : ℕ} (hd' : d' ≠ 0)
    (z : Negacyclic (ZMod Q) d') (col : Negacyclic (ZMod p) d') (ct : Ciphertext d' Q)
    (e_cmux : Negacyclic ℤ d')
    (hct : ct.phase z =
      (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift col) + castPoly e_cmux) :
    let μ : Negacyclic (ZMod Q) d' :=
      (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift col)
    ct.phase z = (∑ r : Fin d', ∑ w : Fin (d' / d'),
      μ.coeffs r • negacyclicMonomial (r.val * (d' / d') + w.val)) + castPoly e_cmux := by
  have h1 : d' / d' = 1 := Nat.div_self (Nat.pos_of_ne_zero hd')
  let zero1 : Fin (d' / d') := ⟨0, by rw [h1]; exact Nat.zero_lt_one⟩
  rw [hct]
  congr 1
  conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial ((BFV.delta Q p : ZMod Q) •
    castPoly (q := Q) (BFV.plainLift col))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single zero1]
  · simp [zero1, h1]
  · intro w _ hw
    exfalso; apply hw; ext; have := w.isLt; omega
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

/-- Deterministic correctness of `cmuxRowSelect` + `cmuxRowDecode` for arbitrary valid RGSW
selectors `sel`, `C_mono` and secret `z = castPoly z_int` (`‖z_int‖_∞ ≤ B_z`). -/
theorem cmuxRowSelector_deterministic_correct {d' Q p v bDec ℓ qA qB B_rgsw B_z B_in : ℕ}
    [NeZero Q] [NeZero p] (hd' : d' ≠ 0) (hQ_dec : Q ≤ 2 ^ (ℓ * bDec))
    (hqA : 0 < qA) (hqB : 0 < qB) (z_int : Negacyclic ℤ d')
    (hz : ∀ i : Fin d', |z_int.coeffs i| ≤ B_z) (bStar : Fin (2 ^ v)) (lStar : Fin d')
    (sel : Fin v → RGSWCiphertext d' Q ℓ) (e0_sel e1_sel : Fin v → Fin ℓ → Negacyclic ℤ d')
    (hsel : ∀ lvl : Fin v, IsRGSW bDec (castPoly (q := Q) z_int)
      (if bStar.val.testBit lvl.val then 1 else 0) (sel lvl) (e0_sel lvl) (e1_sel lvl))
    (he0_sel : ∀ lvl j i, |(e0_sel lvl j).coeffs i| ≤ B_rgsw)
    (he1_sel : ∀ lvl j i, |(e1_sel lvl j).coeffs i| ≤ B_rgsw)
    (C_mono : RGSWCiphertext d' Q ℓ) (e0_m e1_m : Fin ℓ → Negacyclic ℤ d')
    (hmono : IsRGSW bDec (castPoly (q := Q) z_int)
      (negacyclicMonomial (2 * d' - lStar.val)) C_mono e0_m e1_m)
    (he0_m : ∀ j i, |(e0_m j).coeffs i| ≤ B_rgsw)
    (he1_m : ∀ j i, |(e1_m j).coeffs i| ≤ B_rgsw)
    (cols : Fin (2 ^ v) → Negacyclic (ZMod p) d') (C : Fin (2 ^ v) → Ciphertext d' Q)
    (e_in : Fin (2 ^ v) → Negacyclic ℤ d')
    (hC : ∀ b : Fin (2 ^ v),
      (C b).phase (castPoly (q := Q) z_int) =
        (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift (cols b)) + castPoly (e_in b))
    (hein : ∀ (b : Fin (2 ^ v)) (l : Fin d'), |(e_in b).coeffs l| ≤ B_in)
    (hnoise : 2 * p * (B_in + cmuxRowNoiseBound d' v bDec ℓ B_rgsw Q qA qB B_z) +
      2 * (p - 1) * (Q % p) < Q) :
    cmuxRowDecode hd' (castPoly (q := Q) z_int) (cmuxRowSelect v bDec ℓ qA qB sel C_mono C) =
      (cols bStar).coeffs lStar := by
  let z := castPoly (q := Q) z_int
  let μ : Negacyclic (ZMod Q) d' :=
    (BFV.delta Q p : ZMod Q) • castPoly (q := Q) (BFV.plainLift (cols bStar))
  obtain ⟨e_cmux, hcmux_ph, hcmux_bd⟩ := cmuxTree_correct_and_noise_le bDec ℓ B_rgsw v hQ_dec z
    bStar sel e0_sel e1_sel hsel he0_sel he1_sel C
  have hcmux_in : (cmuxTree bDec ℓ v sel C).phase z =
      μ + castPoly (e_in bStar + e_cmux) := by
    rw [hcmux_ph, hC bStar, map_add]
    ring
  have hcmux_bd' : ∀ l : Fin d', |(e_in bStar + e_cmux).coeffs l| ≤
      B_in + v * (2 * ℓ * d' * (2 ^ bDec - 1 : ℕ) * B_rgsw) := fun l => by
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hein bStar l) (hcmux_bd l))
  have hcmux_slot := cmuxTree_slot_phase_for_monomialFold hd' z (cols bStar)
    (cmuxTree bDec ℓ v sel C) (e_in bStar + e_cmux) hcmux_in
  have h1 : d' / d' = 1 := Nat.div_self (Nat.pos_of_ne_zero hd')
  let zero1 : Fin (d' / d') := ⟨0, by rw [h1]; exact Nat.zero_lt_one⟩
  obtain ⟨hfold_ph, hfold_bd⟩ := rgswExternalProduct_monomialFold_correct bDec ℓ B_rgsw
    (B_in + v * (2 * ℓ * d' * (2 ^ bDec - 1 : ℕ) * B_rgsw)) hQ_dec z lStar C_mono e0_m e1_m
    (by simpa [h1] using hmono) he0_m he1_m (cmuxTree bDec ℓ v sel C) (fun r _ => μ.coeffs r)
    (e_in bStar + e_cmux) hcmux_slot hcmux_bd'
  let ct_fold := rgswExternalProduct bDec ℓ C_mono (cmuxTree bDec ℓ v sel C)
  obtain ⟨hms_ph, hms_bd⟩ := asymModSwitch_phase_error_le (qA := qA) (qB := qB)
    (NeZero.pos Q) hqA hqB z_int hz ct_fold
  let zeroD : Fin d' := ⟨0, Nat.pos_of_ne_zero hd'⟩
  have hfold_0 : (ct_fold.phase (castPoly (q := Q) z_int)).coeffs zeroD = μ.coeffs lStar +
      (castPoly (q := Q) (negacyclicMonomial (2 * d' - lStar.val * (d' / d')) *
        (e_in bStar + e_cmux) + rgswExtNoise bDec ℓ (cmuxTree bDec ℓ v sel C) e0_m e1_m)).coeffs
          zeroD := hfold_ph zero1
  have hms_0 := congrArg (fun p : Negacyclic (ZMod Q) d' => p.coeffs zeroD) hms_ph
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom] at hms_0
  have hmu_lstar : μ.coeffs lStar =
      ((((cols bStar).coeffs lStar).val : ℤ) * ((Q / p : ℕ) : ℤ) : ZMod Q) := by
    simp only [μ, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, coeffs_mapPoly,
      Int.coe_castRingHom, BFV.coeffs_plainLift, BFV.delta, Int.cast_natCast]
    ring
  rw [cmuxRowDecode, cmuxRowSelect]
  change ZMod.modulusSwitch p (((asymModRescale Q (asymModSwitch qA qB ct_fold)).phase z).coeffs
    zeroD) = _
  rw [hms_0, hfold_0, coeffs_mapPoly, Int.coe_castRingHom, hmu_lstar, add_assoc,
    ← Int.cast_add, ← Int.cast_mul, ← Int.cast_add]
  have hsum_natAbs :
      ((negacyclicMonomial (2 * d' - lStar.val * (d' / d')) * (e_in bStar + e_cmux) +
          rgswExtNoise bDec ℓ (cmuxTree bDec ℓ v sel C) e0_m e1_m).coeffs zeroD +
        (asymModSwitchPhaseError qA qB z_int ct_fold).coeffs zeroD).natAbs ≤
      B_in + cmuxRowNoiseBound d' v bDec ℓ B_rgsw Q qA qB B_z := by
    apply Int.ofNat_le.mp; rw [Int.natCast_natAbs]
    have htri := abs_add_le
      ((negacyclicMonomial (2 * d' - lStar.val * (d' / d')) * (e_in bStar + e_cmux) +
        rgswExtNoise bDec ℓ (cmuxTree bDec ℓ v sel C) e0_m e1_m).coeffs zeroD)
      ((asymModSwitchPhaseError qA qB z_int ct_fold).coeffs zeroD)
    have hf := hfold_bd zeroD
    have hm := hms_bd zeroD
    dsimp only [cmuxRowNoiseBound]; push_cast at hf hm ⊢; linarith
  exact modulusSwitch_scaled_add_eq ((cols bStar).coeffs lStar) _
    ((Nat.add_le_add_right (Nat.mul_le_mul_left (2 * p) hsum_natAbs) _).trans_lt hnoise)

/-- Concrete `RowSelector` instantiation (`cmuxRowSelector`) using `cmuxTree` (`B = 2^v`),
`rgswExternalProduct` monomial folding, and `asymModSwitch` (`qA, qB`). -/
@[expose] noncomputable def cmuxRowSelector (m' v Q p bDec ℓ qA qB : ℕ) [NeZero Q]
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m'))) :
    RowSelector (2 ^ m') Q p (2 ^ v) where
  SecretKey := Negacyclic ℤ (2 ^ m')
  EvalKey := Unit
  Query := (Fin v → RGSWCiphertext (2 ^ m') Q ℓ) × RGSWCiphertext (2 ^ m') Q ℓ
  Resp := AsymRLWECt (2 ^ m') qA qB
  rlweSecret z_int := castPoly (q := Q) z_int
  keyGen := do
    let z_int ← zSamp
    return (z_int, ())
  query z_int _ idx := do
    let z : Negacyclic (ZMod Q) (2 ^ m') := castPoly (q := Q) z_int
    let sel ← OracleComp.pi fun lvl : Fin v => do
      let a0 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let a1 ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
      let e0 ← OracleComp.replicateFin ℓ eSamp
      let e1 ← OracleComp.replicateFin ℓ eSamp
      return rgswEncrypt bDec z (if idx.1.val.testBit lvl.val then 1 else 0) a0 a1 e0 e1
    let a0_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let a1_m ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod Q) (2 ^ m'))
    let e0_m ← OracleComp.replicateFin ℓ eSamp
    let e1_m ← OracleComp.replicateFin ℓ eSamp
    let C_mono := rgswEncrypt bDec z
      (negacyclicMonomial (2 * 2 ^ m' - idx.2.val)) a0_m a1_m e0_m e1_m
    return (sel, C_mono)
  select _ q_row C := cmuxRowSelect v bDec ℓ qA qB q_row.1 q_row.2 C
  decode z_int _ resp := cmuxRowDecode (pow_ne_zero m' (by decide)) (castPoly (q := Q) z_int) resp

/-- Any query in the support of `(cmuxRowSelector ...).query` carries valid bounded RGSW
ciphertexts for the selector tree and monomial fold. -/
theorem cmuxRowSelector_query_support_valid {m' v Q p bDec ℓ qA qB B_rgsw : ℕ} [NeZero Q]
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (z_int : Negacyclic ℤ (2 ^ m')) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m'))
    (q_row : (cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).Query)
    (hq : q_row ∈
      (ProbComp.eval ((cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).query
        z_int () (bStar, lStar))).support) :
    (∃ e0_s e1_s : Fin v → Fin ℓ → Negacyclic ℤ (2 ^ m'),
      (∀ lvl : Fin v, IsRGSW bDec (castPoly (q := Q) z_int)
        (if bStar.val.testBit lvl.val then 1 else 0) (q_row.1 lvl) (e0_s lvl) (e1_s lvl)) ∧
      (∀ lvl j i, |(e0_s lvl j).coeffs i| ≤ B_rgsw) ∧
      (∀ lvl j i, |(e1_s lvl j).coeffs i| ≤ B_rgsw)) ∧
    (∃ e0_m e1_m : Fin ℓ → Negacyclic ℤ (2 ^ m'),
      IsRGSW bDec (castPoly (q := Q) z_int)
        (negacyclicMonomial (2 * 2 ^ m' - lStar.val)) q_row.2 e0_m e1_m ∧
      (∀ j i, |(e0_m j).coeffs i| ≤ B_rgsw) ∧
      (∀ j i, |(e1_m j).coeffs i| ≤ B_rgsw)) := by
  dsimp only [cmuxRowSelector] at hq
  supp_cases hq with ⟨sel, hsel_supp, a0_m, a1_m, e0_m, he0m, e1_m, ⟨he1m, rfl⟩⟩
  rw [ProbComp.mem_support_pi_iff] at hsel_supp
  rw [ProbComp.mem_support_replicateFin_iff] at he0m he1m
  have hsel_ex : ∀ lvl : Fin v, ∃ e0 e1 : Fin ℓ → Negacyclic ℤ (2 ^ m'),
      IsRGSW bDec (castPoly (q := Q) z_int)
        (if bStar.val.testBit lvl.val then 1 else 0) (sel lvl) e0 e1 ∧
      (∀ j i, |(e0 j).coeffs i| ≤ B_rgsw) ∧ (∀ j i, |(e1 j).coeffs i| ≤ B_rgsw) := fun lvl => by
    have hlvl := hsel_supp lvl
    supp_cases hlvl with ⟨a0, a1, e0, he0, e1, ⟨he1, heq⟩⟩
    rw [ProbComp.mem_support_replicateFin_iff] at he0 he1
    exact ⟨e0, e1, heq ▸ isRGSW_rgswEncrypt _ _ _ _ _ _ _,
      fun j i => he _ (he0 j) i, fun j i => he _ (he1 j) i⟩
  choose e0_s e1_s hvalid_s he0_s he1_s using hsel_ex
  exact ⟨⟨e0_s, e1_s, hvalid_s, he0_s, he1_s⟩,
    ⟨e0_m, e1_m, isRGSW_rgswEncrypt _ _ _ _ _ _ _,
      fun j i => he _ (he0m j) i, fun j i => he _ (he1m j) i⟩⟩

/-- **Correctness of `cmuxRowSelector`**: under bounded secret `zSamp` (`‖z_int‖_∞ ≤ B_z`), bounded
RGSW error `eSamp` (`‖e‖_∞ ≤ B_rgsw`), `Q ≤ 2 ^ (ℓ * bDec)`, and noise threshold
`2 * p * (B_in + cmuxRowNoiseBound ...) + 2 * (p - 1) * (Q % p) < Q`,
`cmuxRowSelector` satisfies `RowSelector.CorrectWithNoiseBound B_in`. -/
theorem cmuxRowSelector_correct (m' v Q p bDec ℓ qA qB B_z B_rgsw B_in : ℕ)
    [NeZero Q] [NeZero p] (hQ_dec : Q ≤ 2 ^ (ℓ * bDec)) (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (hnoise : 2 * p * (B_in + cmuxRowNoiseBound (2 ^ m') v bDec ℓ B_rgsw Q qA qB B_z) +
      2 * (p - 1) * (Q % p) < Q) :
    (cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp).CorrectWithNoiseBound B_in := by
  intro z_int ek hsk bStar lStar q_row hq cols C e_in hC hein
  dsimp only [cmuxRowSelector] at hsk
  supp_cases hsk
  rename_i hz0
  obtain ⟨⟨e0_s, e1_s, hvalid_s, he0_s, he1_s⟩, ⟨e0_m, e1_m, hvalid_m, he0_m, he1_m⟩⟩ :=
    cmuxRowSelector_query_support_valid zSamp eSamp he z_int bStar lStar q_row hq
  exact cmuxRowSelector_deterministic_correct (pow_ne_zero m' (by decide)) hQ_dec hqA hqB z_int
    (hz z_int hz0) bStar lStar q_row.1 e0_s e1_s hvalid_s he0_s he1_s q_row.2 e0_m e1_m hvalid_m
    he0_m he1_m cols C e_in hC hein hnoise

end Cslib.Crypto.Protocols.PIR.Computational
