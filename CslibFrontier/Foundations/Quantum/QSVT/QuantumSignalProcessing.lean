/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quantum Signal Processing (QSP) over `SU(2)` and Reflections

This module formalizes single-qubit Quantum Signal Processing over `Matrix Bool Bool ℂ`
following Gilyén–Su–Low–Wiebe ([GilyenSuLowWiebe2019], §3.1, pp. 7–14):

1. **Signal and phase operators (`expIZ`, `qspW`, `qspR`, `qspUnitary`, `qspReflect`):**
   single-qubit `z`-rotations `exp(i φ σ_z)`, the `W(x)` signal unitary, the reflection signal
   `R(x)` ([GilyenSuLowWiebe2019], Definition 7), and the alternating products `U_Φ(x)` and
   `∏_{j=1}^d exp(i φ_j σ_z) R(x)`.
2. **Chebyshev recovery (`qspUnitary_zero`, `qspReflect_chebyshev`):** evaluating `qspUnitary` at
   zero phases and `qspReflect` at `(1 - d) π / 2, π / 2, …, π / 2` yields the Chebyshev
   polynomials `T_d` and `U_{d-1}` ([GilyenSuLowWiebe2019], Lemma 9, p. 13).
3. **Full `SU(2)` QSP characterization (`qspUnitary_iff_polynomials`):** `U_Φ(x)` implements a pair
   `(P, Q)` on `x ∈ [-1, 1]` iff `deg P ≤ k`, `deg Q < k`, `P` has parity `k mod 2`, `Q` has
   parity `(k + 1) mod 2`, and `‖P(x)‖^2 + (1 - x^2) ‖Q(x)‖^2 = 1` on `[-1, 1]`
   ([GilyenSuLowWiebe2019], Theorem 3, pp. 8–9).
4. **Polynomial completion and real QSP (`exists_Q_of_P`, `exists_P_of_Q`,
   `even_nonneg_eq_sq_add_one_sub_sq`, `exists_complex_qsp_of_real`,
   `qspReflect_of_qspUnitary`, `exists_qspReflect_of_real`):** exact constructive characterizations
   of achievable complex and real QSP polynomials ([GilyenSuLowWiebe2019], Theorems 4–5, Lemma 6,
   and Corollaries 8 and 10, pp. 10–14).

## Main definitions

* `Cslib.Quantum.QSVT.expIZ`: diagonal phase rotation `diag(exp(i φ), exp(-i φ))`.
* `Cslib.Quantum.QSVT.qspW`: `W(x)` signal unitary `[[x, i√(1-x²)], [i√(1-x²), x]]`.
* `Cslib.Quantum.QSVT.qspR`: reflection signal unitary `[[x, √(1-x²)], [√(1-x²), -x]]`.
* `Cslib.Quantum.QSVT.qspUnitary`: `U_Φ(x)` alternating product over `W(x)`.
* `Cslib.Quantum.QSVT.qspReflect`: reflection QSP product `∏_{j} exp(i φ_j σ_z) R(x)`.
* `Cslib.Quantum.QSVT.HasParity`, `Cslib.Quantum.QSVT.starPoly`, `Cslib.Quantum.QSVT.rePoly`,
  `Cslib.Quantum.QSVT.qspMatrix`: coefficient parity, complex conjugation, real-part polynomial,
  and QSP target matrix.

## Main results

* `Cslib.Quantum.QSVT.qspUnitary_iff_polynomials`: QSP characterization
  ([GilyenSuLowWiebe2019], Theorem 3).
* `Cslib.Quantum.QSVT.exists_Q_of_P`, `Cslib.Quantum.QSVT.exists_P_of_Q`: single-polynomial QSP
  completion ([GilyenSuLowWiebe2019], Theorem 4).
* `Cslib.Quantum.QSVT.even_nonneg_eq_sq_add_one_sub_sq`: real sum-of-squares decomposition on
  `[-1, 1]` ([GilyenSuLowWiebe2019], Lemma 6).
* `Cslib.Quantum.QSVT.exists_complex_qsp_of_real`: real QSP completion
  ([GilyenSuLowWiebe2019], Theorem 5).
* `Cslib.Quantum.QSVT.qspReflect_of_qspUnitary`, `Cslib.Quantum.QSVT.qspReflect_chebyshev`,
  `Cslib.Quantum.QSVT.exists_qspReflect_of_real`: reflection QSP, Chebyshev phases, and real QSP
  ([GilyenSuLowWiebe2019], Corollaries 8 and 10, Lemma 9).

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §3.1.
-/

public section

namespace Cslib.Quantum.QSVT

open Matrix Polynomial Finset
open scoped BigOperators ComplexOrder

/-! ### QSP Signal Unitaries and Alternating Phase Products -/

section QSPMatrices

/-- Diagonal `σ_z`-rotation `exp(i φ σ_z) = diag(exp(i φ), exp(-i φ))` on `Bool`. -/
@[expose] noncomputable def expIZ (φ : ℝ) : Matrix Bool Bool ℂ :=
  diagonal fun b => if b then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ)

/-- Coordinate evaluation of `expIZ`. -/
@[simp]
theorem expIZ_apply (φ : ℝ) (a b : Bool) :
    expIZ φ a b = if a = b then
      (if a then Complex.exp (-Complex.I * φ) else Complex.exp (Complex.I * φ)) else 0 := by
  simp [expIZ, diagonal_apply]

/-- `expIZ 0 = 1`. -/
@[simp]
theorem expIZ_zero : expIZ 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp

/-- Multiplication law `expIZ φ₁ * expIZ φ₂ = expIZ (φ₁ + φ₂)`. -/
theorem expIZ_mul_expIZ (φ₁ φ₂ : ℝ) : expIZ φ₁ * expIZ φ₂ = expIZ (φ₁ + φ₂) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, ← Complex.exp_add] <;> ring_nf

/-- Conjugate transpose `(expIZ φ)ᴴ = expIZ (-φ)`. -/
@[simp]
theorem expIZ_conjTranspose (φ : ℝ) : (expIZ φ)ᴴ = expIZ (-φ) := by
  ext a b
  cases a <;> cases b <;>
    simp [conjTranspose_apply, ← Complex.exp_conj]

/-- `expIZ φ` is unitary for every `φ : ℝ`. -/
theorem expIZ_mem_unitaryGroup (φ : ℝ) : expIZ φ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  change expIZ φ * (expIZ φ)ᴴ = 1
  rw [expIZ_conjTranspose, expIZ_mul_expIZ, add_neg_cancel, expIZ_zero]

/-- Signal-processing rotation `W(x) = [[x, i √(1 - x²)], [i √(1 - x²), x]]` on `Bool`. -/
@[expose] noncomputable def qspW (x : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b => if a = b then (x : ℂ) else Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)

/-- Coordinate evaluation of `qspW`. -/
@[simp]
theorem qspW_apply (x : ℝ) (a b : Bool) :
    qspW x a b = if a = b then (x : ℂ) else Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) :=
  rfl

/-- Conjugate transpose `(qspW x)ᴴ` negates the off-diagonal `i` factors. -/
@[simp]
theorem qspW_conjTranspose (x : ℝ) :
    (qspW x)ᴴ =
      of fun a b => if a = b then (x : ℂ) else -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) := by
  ext a b
  cases a <;> cases b <;> simp [conjTranspose_apply]

/-- `qspW x` is unitary whenever `x ∈ [-1, 1]`. -/
theorem qspW_mem_unitaryGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspW x ∈ unitaryGroup Bool ℂ := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1x]
    push_cast
    ring
  rw [mem_unitaryGroup_iff]
  change qspW x * (qspW x)ᴴ = 1
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspW_apply, qspW_conjTranspose, Matrix.of_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination
      -(Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq + hsqrt
  · ring
  · ring
  · linear_combination
      -(Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq + hsqrt

/-- Reflection signal operator `R(x) = [[x, √(1 - x²)], [√(1 - x²), -x]]`
([GilyenSuLowWiebe2019], Definition 7, p. 12). -/
@[expose] noncomputable def qspR (x : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b =>
    if a = b then (if a then -(x : ℂ) else (x : ℂ)) else (Real.sqrt (1 - x ^ 2) : ℂ)

/-- Coordinate evaluation of `qspR`. -/
@[simp]
theorem qspR_apply (x : ℝ) (a b : Bool) :
    qspR x a b =
      if a = b then (if a then -(x : ℂ) else (x : ℂ)) else (Real.sqrt (1 - x ^ 2) : ℂ) :=
  rfl

/-- `qspR x` is Hermitian for every `x : ℝ`. -/
theorem qspR_isHermitian (x : ℝ) : (qspR x).IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [conjTranspose_apply]

/-- `qspR x` squares to `1` whenever `x ∈ [-1, 1]`. -/
theorem qspR_mul_self {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : qspR x * qspR x = 1 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1x]
    push_cast
    ring
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspR_apply, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination hsqrt
  · ring
  · ring
  · linear_combination hsqrt

/-- `qspR x` is unitary whenever `x ∈ [-1, 1]`. -/
theorem qspR_mem_unitaryGroup {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspR x ∈ unitaryGroup Bool ℂ :=
  Matrix.IsHermitian.mem_unitaryGroup_of_mul_self (qspR_isHermitian x) (qspR_mul_self hx)

/-- Exact relation between `qspW x` and `qspR x`:
`W(x) = i exp(-i (π/4) σ_z) R(x) exp(-i (π/4) σ_z)`.
(Note: [GilyenSuLowWiebe2019], Eq. (16) prints `+i (π/4) σ_z` on the right, whereas `-i (π/4) σ_z`
matches Eq. (14) and `φ_1 = φ'_0 + φ'_d + (d - 1) π / 2`.) -/
theorem qspW_eq_I_smul_expIZ_mul_qspR (x : ℝ) :
    qspW x = Complex.I • (expIZ (-Real.pi / 4) * qspR x * expIZ (-Real.pi / 4)) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  set e1 : ℂ := ((1 : ℂ) - Complex.I) * Real.sqrt 2 / 2
  set e2 : ℂ := ((1 : ℂ) + Complex.I) * Real.sqrt 2 / 2
  have hexp1 : Complex.exp (Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) = e1 := by
    rw [show Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    dsimp [e1]
    push_cast
    ring
  have hexp2 : Complex.exp (-Complex.I * ((-Real.pi / 4 : ℝ) : ℂ)) = e2 := by
    rw [show -Complex.I * ((-Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast
      ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    dsimp [e2]
    push_cast
    ring
  have he12 : e1 * e2 = 1 := by
    calc (((1 : ℂ) - Complex.I) * Real.sqrt 2 / 2) *
          (((1 : ℂ) + Complex.I) * Real.sqrt 2 / 2)
        = (1 - Complex.I ^ 2) * (Real.sqrt 2 : ℂ) ^ 2 / 4 := by ring
      _ = 1 := by
          rw [Complex.I_sq, hsq]
          norm_num
  have he11 : e1 * e1 = -Complex.I := by
    calc (((1 : ℂ) - Complex.I) * Real.sqrt 2 / 2) *
          (((1 : ℂ) - Complex.I) * Real.sqrt 2 / 2)
        = (1 - 2 * Complex.I + Complex.I ^ 2) * (Real.sqrt 2 : ℂ) ^ 2 / 4 := by ring
      _ = -Complex.I := by
          rw [Complex.I_sq, hsq]
          ring
  have he22 : e2 * e2 = Complex.I := by
    calc (((1 : ℂ) + Complex.I) * Real.sqrt 2 / 2) *
          (((1 : ℂ) + Complex.I) * Real.sqrt 2 / 2)
        = (1 + 2 * Complex.I + Complex.I ^ 2) * (Real.sqrt 2 : ℂ) ^ 2 / 4 := by ring
      _ = Complex.I := by
          rw [Complex.I_sq, hsq]
          ring
  ext a b
  cases a <;> cases b <;>
    simp only [qspW_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_bool,
      expIZ_apply, qspR_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero,
      zero_mul, add_zero, zero_add, hexp1, hexp2]
  · calc (x : ℂ) = -(Complex.I ^ 2) * x := by
          rw [Complex.I_sq]
          ring
      _ = Complex.I * (e1 * x * e1) := by
          rw [show Complex.I * (e1 * x * e1) = Complex.I * (e1 * e1) * x by ring, he11]
          ring
  · rw [show Complex.I * (e1 * (Real.sqrt (1 - x ^ 2) : ℂ) * e2) =
        Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (e1 * e2) by ring, he12, mul_one]
  · rw [show Complex.I * (e2 * (Real.sqrt (1 - x ^ 2) : ℂ) * e1) =
        Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * (e1 * e2) by ring, he12, mul_one]
  · calc (x : ℂ) = -(Complex.I ^ 2) * x := by
          rw [Complex.I_sq]
          ring
      _ = Complex.I * (e2 * -x * e2) := by
          rw [show Complex.I * (e2 * -x * e2) = -Complex.I * (e2 * e2) * x by ring, he22]
          ring

/-- Alternating QSP product `U_Φ(x) = e^{i φ_0 σ_z} ∏_{j=1}^k W(x) e^{i φ_j σ_z}`
([GilyenSuLowWiebe2019], Eq. (3), p. 8). Defined recursively by right-peeling `Fin.init Φ`. -/
@[expose] noncomputable def qspUnitary : ∀ {k : ℕ}, (Fin (k + 1) → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, Φ, _ => expIZ (Φ 0)
  | k + 1, Φ, x => qspUnitary (Fin.init Φ) x * qspW x * expIZ (Φ (Fin.last (k + 1)))

@[simp]
theorem qspUnitary_zero_len (Φ : Fin 1 → ℝ) (x : ℝ) : qspUnitary Φ x = expIZ (Φ 0) :=
  rfl

theorem qspUnitary_succ_right {k : ℕ} (Φ : Fin (k + 2) → ℝ) (x : ℝ) :
    qspUnitary Φ x = qspUnitary (Fin.init Φ) x * qspW x * expIZ (Φ (Fin.last (k + 1))) :=
  rfl

/-- Left-peeling recurrence `U_Φ(x) = exp(i Φ₀ σ_z) * W(x) * U_{tail Φ}(x)`. -/
theorem qspUnitary_succ_left :
    ∀ {k : ℕ} (Φ : Fin (k + 2) → ℝ) (x : ℝ),
      qspUnitary Φ x = expIZ (Φ 0) * qspW x * qspUnitary (Fin.tail Φ) x
  | 0, Φ, x => by
      simp [qspUnitary_succ_right, Fin.init, Fin.tail]
  | k + 1, Φ, x => by
      have ih := qspUnitary_succ_left (Fin.init Φ) x
      have hcomm : Fin.init (Fin.tail Φ) = Fin.tail (Fin.init Φ) := by
        ext i
        rfl
      have hlast : Fin.tail Φ (Fin.last (k + 1)) = Φ (Fin.last (k + 2)) := rfl
      have h0 : Fin.init Φ 0 = Φ 0 := rfl
      rw [qspUnitary_succ_right, ih, h0, qspUnitary_succ_right (Fin.tail Φ), ← hcomm, ← hlast]
      simp only [Matrix.mul_assoc]

/-- Unitarity of `qspUnitary Φ x` for `x ∈ [-1, 1]`. -/
theorem qspUnitary_mem_unitaryGroup :
    ∀ {k : ℕ} (Φ : Fin (k + 1) → ℝ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      qspUnitary Φ x ∈ unitaryGroup Bool ℂ
  | 0, Φ, _, _ => expIZ_mem_unitaryGroup (Φ 0)
  | _ + 1, Φ, _, hx =>
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (qspUnitary_mem_unitaryGroup (Fin.init Φ) hx)
          (qspW_mem_unitaryGroup hx))
        (expIZ_mem_unitaryGroup (Φ _))

/-- Reflection-based QSP product `∏_{j=0}^{d-1} e^{i φ_j σ_z} R(x)`
([GilyenSuLowWiebe2019], Eq. (14), p. 13). -/
@[expose] noncomputable def qspReflect : ∀ {d : ℕ}, (Fin d → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, _, _ => 1
  | _ + 1, Φ, x => expIZ (Φ 0) * qspR x * qspReflect (Fin.tail Φ) x

@[simp]
theorem qspReflect_zero (Φ : Fin 0 → ℝ) (x : ℝ) : qspReflect Φ x = 1 :=
  rfl

@[simp]
theorem qspReflect_succ {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspReflect Φ x = expIZ (Φ 0) * qspR x * qspReflect (Fin.tail Φ) x :=
  rfl

/-- Unitarity of `qspReflect Φ x` for `x ∈ [-1, 1]`. -/
theorem qspReflect_mem_unitaryGroup :
    ∀ {d : ℕ} (Φ : Fin d → ℝ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
      qspReflect Φ x ∈ unitaryGroup Bool ℂ
  | 0, _, _, _ => by simp
  | _ + 1, Φ, x, hx =>
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (expIZ_mem_unitaryGroup (Φ 0)) (qspR_mem_unitaryGroup hx))
        (qspReflect_mem_unitaryGroup (Fin.tail Φ) hx)

/-- Negating phases entrywise conjugates the reflection QSP product. -/
theorem qspReflect_neg :
    ∀ {d : ℕ} (Φ : Fin d → ℝ) (x : ℝ) (a b : Bool),
      qspReflect (-Φ) x a b = star (qspReflect Φ x a b)
  | 0, _, _, a, b => by
      cases a <;> cases b <;> simp
  | d + 1, Φ, x, a, b => by
      have ih := fun a' b' => qspReflect_neg (Fin.tail Φ) x a' b'
      have htail : Fin.tail (-Φ) = -Fin.tail Φ := rfl
      rw [qspReflect_succ, qspReflect_succ, htail]
      cases a <;> cases b <;>
        simp [Matrix.mul_apply, Pi.neg_apply, expIZ_apply, qspR_apply,
          ← Complex.exp_conj, ih, mul_neg, neg_mul]

end QSPMatrices

/-! ### Chebyshev Polynomial Recovery in QSP and Reflection QSP -/

section ChebyshevQSP

private lemma qspW_pow (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (qspW x) ^ d = of fun a b => match a, b with
      | false, false => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ)
      | false, true  =>
          Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
            (Real.sqrt (1 - x ^ 2) : ℂ)
      | true,  false =>
          Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
            (Real.sqrt (1 - x ^ 2) : ℂ)
      | true,  true  => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ) := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_sq : (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) *
      (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) = -(1 - (x : ℂ) ^ 2) := by
    calc (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) *
          (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))
        = Complex.I ^ 2 * ((Real.sqrt (1 - x ^ 2) : ℂ) ^ 2) := by ring
      _ = -1 * (1 - (x : ℂ) ^ 2) := by
          rw [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt h1x]
          push_cast; ring
      _ = -(1 - (x : ℂ) ^ 2) := by ring
  induction d with
  | zero =>
      ext a b
      cases a <;> cases b <;>
        simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.U_neg_one]
  | succ d ih =>
      rw [pow_succ, ih]
      have hT := congrArg (Polynomial.eval (x : ℂ))
        (Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U ℂ ((d : ℤ) - 1))
      have hcast1 : ((d : ℤ) - 1 + 2 : ℤ) = ((d + 1 : ℕ) : ℤ) := by omega
      have hcast2 : ((d : ℤ) - 1 + 1 : ℤ) = (d : ℤ) := by omega
      rw [hcast1, hcast2] at hT
      simp only [eval_sub, eval_mul, eval_X, eval_one, eval_pow] at hT
      have hU := congrArg (Polynomial.eval (x : ℂ))
        (Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℂ ((d : ℤ) - 1))
      rw [hcast2] at hU
      simp only [eval_add, eval_mul, eval_X] at hU
      ext a b
      cases a <;> cases b <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply, qspW_apply,
          ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      · rw [hT]
        linear_combination
          (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) * hsqrt_sq
      · rw [show (((d + 1 : ℕ) : ℤ) - 1 : ℤ) = (d : ℤ) by omega, hU]; ring
      · rw [show (((d + 1 : ℕ) : ℤ) - 1 : ℤ) = (d : ℤ) by omega, hU]; ring
      · rw [hT]
        linear_combination
          (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) * hsqrt_sq

/-- Evaluating `qspUnitary 0 x` equals `(qspW x) ^ d` and produces the Chebyshev polynomials
`T_d` on the diagonal and `i U_{d-1} √(1 - x²)` off the diagonal for `x ∈ [-1, 1]`. -/
theorem qspUnitary_zero (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspUnitary (fun _ : Fin (d + 1) => (0 : ℝ)) x =
      of fun a b => match a, b with
        | false, false => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ)
        | false, true  =>
            Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
              (Real.sqrt (1 - x ^ 2) : ℂ)
        | true,  false =>
            Complex.I * (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
              (Real.sqrt (1 - x ^ 2) : ℂ)
        | true,  true  => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ) := by
  have hpow : ∀ m : ℕ, qspUnitary (fun _ : Fin (m + 1) => (0 : ℝ)) x = (qspW x) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [qspUnitary_succ_right, show Fin.init (fun _ : Fin (m + 2) => (0 : ℝ)) =
          fun _ => 0 from rfl, ih, expIZ_zero, Matrix.mul_one, pow_succ]
  rw [hpow d, qspW_pow d hx]
  ext a b
  cases a <;> cases b <;> rfl

private noncomputable def chebRot (x : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b => match a, b with
    | false, false => (x : ℂ)
    | false, true  => (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  false => -(Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  true  => (x : ℂ)

private lemma expIZ_pi_div_two_mul_qspR (x : ℝ) :
    expIZ (Real.pi / 2) * qspR x = Complex.I • chebRot x := by
  have hpos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hneg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by
      ring, Complex.exp_neg, hpos, Complex.inv_I]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, expIZ_apply, qspR_apply, chebRot,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, zero_mul, add_zero, zero_add, hpos, hneg] <;> ring

private lemma chebRot_pow (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebRot x) ^ d = of fun a b => match a, b with
      | false, false => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ)
      | false, true  =>
          (Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
            (Real.sqrt (1 - x ^ 2) : ℂ)
      | true,  false =>
          -(Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) *
            (Real.sqrt (1 - x ^ 2) : ℂ)
      | true,  true  => (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ) := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_sq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) = 1 - (x : ℂ) ^ 2 := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt h1x]
    push_cast; ring
  induction d with
  | zero =>
      ext a b
      cases a <;> cases b <;>
        simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.U_neg_one]
  | succ d ih =>
      rw [pow_succ, ih]
      have hT := congrArg (Polynomial.eval (x : ℂ))
        (Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U ℂ ((d : ℤ) - 1))
      have hcast1 : ((d : ℤ) - 1 + 2 : ℤ) = ((d + 1 : ℕ) : ℤ) := by omega
      have hcast2 : ((d : ℤ) - 1 + 1 : ℤ) = (d : ℤ) := by omega
      rw [hcast1, hcast2] at hT
      simp only [eval_sub, eval_mul, eval_X, eval_one, eval_pow] at hT
      have hU := congrArg (Polynomial.eval (x : ℂ))
        (Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℂ ((d : ℤ) - 1))
      rw [hcast2] at hU
      simp only [eval_add, eval_mul, eval_X] at hU
      ext a b
      cases a <;> cases b <;>
        simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply, chebRot]
      · rw [hT]
        linear_combination
          -((Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) * hsqrt_sq)
      · rw [show (((d + 1 : ℕ) : ℤ) - 1 : ℤ) = (d : ℤ) by omega, hU]; ring
      · rw [show (((d + 1 : ℕ) : ℤ) - 1 : ℤ) = (d : ℤ) by omega, hU]; ring
      · rw [hT]
        linear_combination
          -((Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1)).eval (x : ℂ) * hsqrt_sq)

private lemma qspReflect_const_pi_div_two (m : ℕ) (x : ℝ) :
    qspReflect (fun _ : Fin m => Real.pi / 2) x = (Complex.I ^ m) • (chebRot x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [qspReflect_succ, show Fin.tail (fun _ : Fin (m + 1) => Real.pi / 2) =
        fun _ => Real.pi / 2 from rfl, ih, expIZ_pi_div_two_mul_qspR, smul_mul_assoc,
        mul_smul_comm, smul_smul, ← pow_succ' Complex.I m, ← pow_succ' (chebRot x) m]

/-- **Chebyshev polynomial QSP phases** ([GilyenSuLowWiebe2019], Lemma 9, p. 13):
for `d ≥ 1`, setting `φ 0 = (1 - d) π / 2` and `φ j = π / 2` (`j ≠ 0`) yields
`(qspReflect φ x) false false = (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ)` for all
`x ∈ [-1, 1]` (with off-diagonal `U_{d-1}(x) √(1 - x²)`). -/
theorem qspReflect_chebyshev {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let φ : Fin d → ℝ := fun i => if (i : ℕ) = 0 then (1 - (d : ℝ)) * Real.pi / 2 else Real.pi / 2
    qspReflect φ x false false = (Polynomial.Chebyshev.T ℂ d).eval (x : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  intro φ
  have htail : Fin.tail φ = fun _ : Fin m => Real.pi / 2 := by
    ext i
    simp [Fin.tail, φ]
  have h0 : φ 0 = -((m + 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi / 2 := by
    simp only [φ, Fin.val_zero, ↓reduceIte]
    push_cast
    ring
  rw [qspReflect_succ, htail, qspReflect_const_pi_div_two m x, h0, ← expIZ_mul_expIZ,
    Matrix.mul_assoc (expIZ _) (expIZ _) (qspR x), expIZ_pi_div_two_mul_qspR,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← pow_succ Complex.I m, Matrix.mul_assoc (expIZ _), ← pow_succ' (chebRot x) m,
    chebRot_pow (m + 1) hx]
  have hI : Complex.exp (Complex.I * ((-((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) =
      (-Complex.I) ^ (m + 1) := by
    have h1 : Complex.I * ((-((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_natCast_mul]
    congr 1
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by
      ring, Complex.exp_neg]
    have hpi : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    rw [hpi, Complex.inv_I]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_bool, expIZ_apply, Matrix.of_apply,
    ↓reduceIte, Bool.false_eq_true, zero_mul, zero_add, smul_eq_mul, hI]
  rw [← mul_assoc, ← mul_pow, mul_neg, ← sq, Complex.I_sq, neg_neg, one_pow, one_mul]

private lemma expIZ_mul_expIZ_mul (a b : ℝ) (M : Matrix Bool Bool ℂ) :
    expIZ a * (expIZ b * M) = expIZ (a + b) * M := by
  rw [← Matrix.mul_assoc, expIZ_mul_expIZ]

/-- Lifting `qspUnitary` phases to `qspReflect` phases ([GilyenSuLowWiebe2019], Corollary 8,
Eq. (14)–(16), pp. 12–13): for `d = m + 1 ≥ 1` and any `Φ₀ : Fin (d + 1) → ℝ`, the phases
`φ 0 := Φ₀ 0 + Φ₀ (Fin.last d) + (d - 1) π / 2`, `φ (j+1) := Φ₀ (j+1) - π / 2` satisfy
`(qspReflect φ x) false false = (qspUnitary Φ₀ x) false false` for every `x : ℝ`. -/
private lemma qspUnitary_eq_I_smul_midReflect :
    ∀ (m : ℕ) (Φ₀ : Fin (m + 2) → ℝ) (x : ℝ),
      qspUnitary Φ₀ x =
        (Complex.I ^ (m + 1)) •
          (expIZ (Φ₀ 0 - Real.pi / 4) * qspR x *
            qspReflect (fun j : Fin m => Φ₀ j.succ.castSucc - Real.pi / 2) x *
            expIZ (Φ₀ (Fin.last (m + 1)) - Real.pi / 4))
  | 0, Φ₀, x => by
      simp only [qspUnitary_succ_left, qspUnitary_zero_len, qspW_eq_I_smul_expIZ_mul_qspR,
        qspReflect_zero, Matrix.mul_smul, Matrix.smul_mul]
      rw [pow_one]
      congr 1
      have htail : (Fin.tail Φ₀) 0 = Φ₀ (Fin.last 1) := rfl
      rw [htail, Matrix.mul_one]
      simp only [Matrix.mul_assoc, expIZ_mul_expIZ_mul, expIZ_mul_expIZ]
      rw [show Φ₀ 0 + -Real.pi / 4 = Φ₀ 0 - Real.pi / 4 by ring,
        show -Real.pi / 4 + Φ₀ (Fin.last 1) = Φ₀ (Fin.last 1) - Real.pi / 4 by ring]
  | m + 1, Φ₀, x => by
      have ih := qspUnitary_eq_I_smul_midReflect m (Fin.tail Φ₀) x
      rw [qspUnitary_succ_left, ih, qspW_eq_I_smul_expIZ_mul_qspR]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [← pow_succ Complex.I (m + 1)]
      congr 1
      have h0 : (Fin.tail Φ₀) 0 = Φ₀ 1 := rfl
      have hlast : (Fin.tail Φ₀) (Fin.last (m + 1)) = Φ₀ (Fin.last (m + 2)) := rfl
      have hsucc : (fun j : Fin m => (Fin.tail Φ₀) j.succ.castSucc - Real.pi / 2) =
          Fin.tail (fun j : Fin (m + 1) => Φ₀ j.succ.castSucc - Real.pi / 2) := rfl
      rw [h0, hlast, hsucc,
        qspReflect_succ (fun j : Fin (m + 1) => Φ₀ j.succ.castSucc - Real.pi / 2) x]
      simp only [Matrix.mul_assoc, expIZ_mul_expIZ_mul]
      rw [show Φ₀ 0 + -Real.pi / 4 = Φ₀ 0 - Real.pi / 4 by ring,
        show -Real.pi / 4 + (Φ₀ 1 - Real.pi / 4) = Φ₀ 1 - Real.pi / 2 by ring]
      rfl

theorem qspReflect_of_qspUnitary {d : ℕ} (hd : 1 ≤ d) (Φ₀ : Fin (d + 1) → ℝ) (x : ℝ) :
    let φ : Fin d → ℝ := fun i =>
      if h : (i : ℕ) = 0 then Φ₀ 0 + Φ₀ (Fin.last d) + ((d : ℝ) - 1) * Real.pi / 2
      else Φ₀ ⟨i, by omega⟩ - Real.pi / 2
    qspReflect φ x false false = qspUnitary Φ₀ x false false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  intro φ
  have hU := qspUnitary_eq_I_smul_midReflect m Φ₀ x
  rw [hU]
  have htail : Fin.tail φ = fun j : Fin m => Φ₀ j.succ.castSucc - Real.pi / 2 := by
    ext j
    simp [Fin.tail, φ, Fin.succ]
  have h0 : φ 0 = Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + (m : ℝ) * Real.pi / 2 := by
    change (if h : ((0 : Fin (m + 1)) : ℕ) = 0 then
      Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + ((m + 1 : ℕ) - 1 : ℝ) * Real.pi / 2
      else Φ₀ ⟨0, by omega⟩ - Real.pi / 2) = _
    split_ifs with h
    · push_cast
      ring
    · exact absurd rfl h
  rw [qspReflect_succ, htail, h0]
  set M := qspR x * qspReflect (fun j : Fin m => Φ₀ j.succ.castSucc - Real.pi / 2) x
  have hM1 : (expIZ (Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + (m : ℝ) * Real.pi / 2) * M) false false =
      Complex.exp (Complex.I * ((Φ₀ 0 + Φ₀ (Fin.last (m + 1)) + (m : ℝ) * Real.pi / 2 : ℝ) : ℂ)) *
        M false false := by
    simp [Matrix.mul_apply, expIZ_apply]
  have hM2 : (expIZ (Φ₀ 0 - Real.pi / 4) * M * expIZ (Φ₀ (Fin.last (m + 1)) - Real.pi / 4))
      false false =
      Complex.exp (Complex.I * ((Φ₀ 0 - Real.pi / 4 : ℝ) : ℂ)) * M false false *
        Complex.exp (Complex.I * ((Φ₀ (Fin.last (m + 1)) - Real.pi / 4 : ℝ) : ℂ)) := by
    simp [Matrix.mul_apply, expIZ_apply]
  have hI : Complex.I ^ (m + 1) =
      Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) := by
    have h1 : Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_natCast_mul]
    congr 1
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc (expIZ _),
    Matrix.mul_assoc (expIZ (Φ₀ 0 - Real.pi / 4))]
  change (expIZ _ * M) false false =
    Complex.I ^ (m + 1) * (expIZ (Φ₀ 0 - Real.pi / 4) * M * expIZ _) false false
  rw [hM1, hM2, hI,
    show Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((Φ₀ 0 - Real.pi / 4 : ℝ) : ℂ)) * M false false *
          Complex.exp (Complex.I * ((Φ₀ (Fin.last (m + 1)) - Real.pi / 4 : ℝ) : ℂ))) =
        (Complex.exp (Complex.I * ((((m + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Φ₀ 0 - Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Φ₀ (Fin.last (m + 1)) - Real.pi / 4 : ℝ) : ℂ))) *
          M false false by ring,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Boundary evaluation at `x ∈ {-1, 1}` of `qspReflect Φ x` ([GilyenSuLowWiebe2019],
Corollary 8, p. 13): `qspReflect Φ x false false = x ^ d * exp (i ∑ j, Φ j)`. -/
theorem qspReflect_boundary_pm_one :
    ∀ {d : ℕ} (Φ : Fin d → ℝ) {x : ℝ}, (x = 1 ∨ x = -1) →
      qspReflect Φ x false false = (x : ℂ) ^ d * Complex.exp (Complex.I * ∑ j, (Φ j : ℂ))
  | 0, _, _, _ => by simp
  | d + 1, Φ, x, hx => by
      have ih := qspReflect_boundary_pm_one (Fin.tail Φ) hx
      have hsq : Real.sqrt (1 - x ^ 2) = 0 := by
        rcases hx with rfl | rfl <;> norm_num
      have hR : qspR x = diagonal fun b => if b then -(x : ℂ) else (x : ℂ) := by
        ext a b; cases a <;> cases b <;> simp [qspR_apply, hsq]
      rw [qspReflect_succ, hR, Fin.sum_univ_succ]
      simp only [Matrix.mul_apply, Fintype.sum_bool, expIZ_apply, diagonal_apply, ↓reduceIte,
        Bool.false_eq_true, zero_mul, zero_add]
      rw [ih, pow_succ', mul_add, Complex.exp_add]
      rw [show (∑ j, (Fin.tail Φ j : ℂ)) = ∑ i : Fin d, (Φ i.succ : ℂ) from rfl]
      ring

/-- Boundary evaluation at `x = 0` for even `d` ([GilyenSuLowWiebe2019], Corollary 8, p. 13). -/
theorem qspReflect_boundary_zero_even :
    ∀ (m : ℕ) (Φ : Fin (2 * m) → ℝ),
      qspReflect Φ 0 false false =
        Complex.exp (-Complex.I * ∑ j : Fin (2 * m), ((-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j : ℂ))
  | 0, _ => by simp
  | m + 1, Φ => by
      let ψ : Fin (2 * m) → ℝ := fun j => Φ j.succ.succ
      have ih := qspReflect_boundary_zero_even m ψ
      have hstep : qspReflect Φ 0 =
          expIZ (Φ 0 - Φ 1) * qspReflect ψ 0 := by
        have htail1 : (Fin.tail Φ) 0 = Φ 1 := rfl
        have htail2 : Fin.tail (Fin.tail Φ) = ψ := rfl
        rw [qspReflect_succ, qspReflect_succ, htail2, htail1]
        have hblk : expIZ (Φ 0) * qspR 0 * expIZ (Φ 1) * qspR 0 = expIZ (Φ 0 - Φ 1) := by
          ext a b
          cases a <;> cases b <;>
            simp [Matrix.mul_apply, expIZ_apply, qspR_apply, ← Complex.exp_add] <;> ring_nf
        simp only [← Matrix.mul_assoc] at hblk ⊢
        rw [hblk]
      rw [hstep]
      have h00 : (expIZ (Φ 0 - Φ 1) * qspReflect ψ 0) false false =
          Complex.exp (Complex.I * ((Φ 0 - Φ 1 : ℝ) : ℂ)) * qspReflect ψ 0 false false := by
        simp [Matrix.mul_apply]
      rw [h00, ih, ← Complex.exp_add]
      congr 1
      have hsum : ∑ j : Fin (2 * (m + 1)), ((-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j : ℂ) =
          -((Φ 0 : ℂ) - Φ 1) + ∑ j : Fin (2 * m), ((-1 : ℝ) ^ ((j : ℕ) + 1) * ψ j : ℂ) := by
        let he : Fin ((2 * m + 1) + 1) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
        rw [← he.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have hshift : (∑ j : Fin (2 * m),
            ((-1 : ℝ) ^ ((((he j.succ.succ) : Fin (2 * (m + 1))) : ℕ) + 1) *
              Φ (he j.succ.succ) : ℂ)) =
            ∑ j : Fin (2 * m), ((-1 : ℝ) ^ ((j : ℕ) + 1) * ψ j : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hidx : he j.succ.succ = j.succ.succ := by
            ext
            dsimp [he]
          simp [hidx, ψ, pow_add]
        have h0' : (he 0 : Fin (2 * (m + 1))) = 0 := by ext; simp [he]
        have h1' : (he (Fin.succ 0) : Fin (2 * (m + 1))) = 1 := by
          ext; dsimp [he]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
        rw [hshift, h0', h1']
        have hmod1 : (1 : Fin (2 * (m + 1))).val = 1 :=
          Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))
        rw [Fin.val_zero, hmod1]
        simp
        ring
      rw [hsum]
      push_cast
      ring

/-- Boundary evaluation at `x = 0` for any even `d` ([GilyenSuLowWiebe2019], Corollary 8). -/
theorem qspReflect_boundary_zero_of_even {d : ℕ} (hd : Even d) (Φ : Fin d → ℝ) :
    qspReflect Φ 0 false false =
      Complex.exp (-Complex.I * ∑ j : Fin d, ((-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j : ℂ)) := by
  obtain ⟨m, hm⟩ := hd
  have hdm : d = 2 * m := by omega
  subst hdm
  exact qspReflect_boundary_zero_even m Φ

end ChebyshevQSP

/-! ### Full `SU(2)` QSP Characterization (Theorem 3) -/

section Theorem3

private lemma poly_eq_of_Icc {P Q : Polynomial ℂ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, P.eval (x : ℂ) = Q.eval (x : ℂ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : (Complex.ofReal '' Set.Icc (-1 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  refine hinf.mono ?_
  rintro z ⟨x, hx, rfl⟩
  exact h x hx

/-- Target `SU(2)` matrix `[[P(x), i Q(x) √(1-x²)], [i Q*(x) √(1-x²), P*(x)]]`
([GilyenSuLowWiebe2019], Eq. (2), p. 8). -/
@[expose] noncomputable def qspMatrix (P Q : Polynomial ℂ) (x : ℝ) : Matrix Bool Bool ℂ :=
  of fun a b => match a, b with
    | false, false => P.eval (x : ℂ)
    | false, true  => Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  false => Complex.I * (starPoly Q).eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  true  => (starPoly P).eval (x : ℂ)

private lemma qspMatrix_step_eq (P Q : Polynomial ℂ) (φ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let z := Complex.exp (Complex.I * φ)
    let P₁ : Polynomial ℂ := C z * (X * P - (1 - X ^ 2) * Q)
    let Q₁ : Polynomial ℂ := C (star z) * (P + X * Q)
    qspMatrix P Q x * qspW x * expIZ φ = qspMatrix P₁ Q₁ x := by
  intro z P₁ Q₁
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1x]; push_cast; ring
  ext a b
  cases a <;> cases b <;>
    simp only [P₁, Q₁, z, qspMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply,
      qspW_apply, expIZ_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero,
      add_zero, zero_add, eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one,
      eval_pow, starPoly_eval_ofReal, Complex.star_def, map_mul, map_add, map_sub,
      map_one, map_pow, map_neg, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
      neg_mul, neg_neg]
  · linear_combination Q.eval (x : ℂ) * Complex.exp (Complex.I * φ) *
      ((Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq - hsqrt)
  · ring
  · ring
  · linear_combination (starRingEnd ℂ) (Q.eval (x : ℂ)) * Complex.exp (-(Complex.I * φ)) *
      ((Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 * Complex.I_sq - hsqrt)

private lemma eq_zero_of_degree_lt_zero {R : Type*} [Semiring R] {Q : Polynomial R}
    (hQ : Q.degree < (0 : WithBot ℕ)) : Q = 0 := by
  ext m
  exact (Polynomial.degree_lt_iff_coeff_zero Q 0).mp hQ m (Nat.zero_le m)

private lemma degree_C_mul_le' {R : Type*} [Semiring R] [NoZeroDivisors R]
    (c : R) (p : Polynomial R) : (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]

private lemma deg_step_le_of_le_lt {P Q : Polynomial ℂ} {k : ℕ} (z : ℂ)
    (hP : P.degree ≤ (k : ℕ)) (hQ : Q.degree < (k : ℕ)) :
    (C z * (X * P - (1 - X ^ 2) * Q)).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) ∧
      (C (star z) * (P + X * Q)).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  have h1 : (X * P).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans (by
      rw [Polynomial.degree_X]
      exact add_le_add_right hP 1 |>.trans_eq (by rw [add_comm]; push_cast; rfl))
  have h2 : ((1 - X ^ 2) * Q).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hk : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        exact hQ0 (eq_zero_of_degree_lt_zero (by simpa using hQ))
      have hQdeg : Q.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_le_iff_coeff_zero Q ((k - 1 : ℕ) : WithBot ℕ)]
        intro m hm
        have hm' : k - 1 < m := WithBot.coe_lt_coe.mp hm
        exact (Polynomial.degree_lt_iff_coeff_zero Q k).mp hQ m (by omega)
      have h1X : (1 - X ^ 2 : Polynomial ℂ).degree ≤ (2 : WithBot ℕ) := by compute_degree!
      refine (Polynomial.degree_mul_le _ _).trans ?_
      exact (add_le_add h1X hQdeg).trans_eq (by
        rw [show (2 : WithBot ℕ) + ((k - 1 : ℕ) : WithBot ℕ) = ((k + 1 : ℕ) : WithBot ℕ) by
          norm_cast; omega])
  have h3 : (X * Q).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hQn : Q.natDegree < k := by
        rw [Polynomial.degree_eq_natDegree hQ0] at hQ
        exact WithBot.coe_lt_coe.mp hQ
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hQ0]
      exact_mod_cast (by omega : 1 + Q.natDegree < k + 1)
  refine ⟨(degree_C_mul_le' z (X * P - (1 - X ^ 2) * Q)).trans
      ((Polynomial.degree_sub_le _ _).trans (max_le h1 h2)),
    (degree_C_mul_le' (star z) (P + X * Q)).trans_lt
      ((Polynomial.degree_add_le _ _).trans_lt
        (max_lt (lt_of_le_of_lt hP (by exact_mod_cast Nat.lt_succ_self k)) h3))⟩

/-- Forward direction of [GilyenSuLowWiebe2019], Theorem 3 (pp. 8–9): every `qspUnitary Φ`
has the polynomial form `(P, Q)` satisfying conditions `(i)–(iii)`. -/
theorem exists_polynomials_of_qspUnitary :
    ∀ {k : ℕ} (Φ : Fin (k + 1) → ℝ),
      ∃ P Q : Polynomial ℂ,
        P.degree ≤ (k : ℕ) ∧ Q.degree < (k : ℕ) ∧
        HasParity P k ∧ HasParity Q (k + 1) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspUnitary Φ x = qspMatrix P Q x)
  | 0, Φ => by
      refine ⟨C (Complex.exp (Complex.I * Φ 0)), 0, by simp, by simp, HasParity.const _,
        HasParity.zero _, fun x _ => ?_, fun x _ => ?_⟩
      · simp
      · ext a b
        cases a <;> cases b <;>
          simp [qspMatrix, expIZ_apply, ← Complex.exp_conj]
  | k + 1, Φ => by
      obtain ⟨P₀, Q₀, hP₀, hQ₀, hparP₀, hparQ₀, _, hmat₀⟩ :=
        exists_polynomials_of_qspUnitary (Fin.init Φ)
      set φ := Φ (Fin.last (k + 1))
      set z := Complex.exp (Complex.I * φ)
      set P₁ : Polynomial ℂ := C z * (X * P₀ - (1 - X ^ 2) * Q₀)
      set Q₁ : Polynomial ℂ := C (star z) * (P₀ + X * Q₀)
      obtain ⟨hdegP₁, hdegQ₁⟩ := deg_step_le_of_le_lt z hP₀ hQ₀
      have hpar1X2 : HasParity (1 - X ^ 2 : Polynomial ℂ) 0 :=
        HasParity.one.sub hasParity_X_sq
      have hparP₁ : HasParity P₁ (k + 1) :=
        HasParity.C_mul z ((HasParity.X.mul hparP₀).mod_two (by omega) |>.sub
          ((hpar1X2.mul hparQ₀).mod_two (by omega)))
      have hparQ₁ : HasParity Q₁ (k + 2) :=
        HasParity.C_mul (star z) (hparP₀.mod_two (by omega) |>.add
          ((HasParity.X.mul hparQ₀).mod_two (by omega)))
      refine ⟨P₁, Q₁, hdegP₁, hdegQ₁, hparP₁, hparQ₁, fun x hx => ?_, fun x hx => ?_⟩
      · have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hmat := hmat₀ x hx
        have hstep := qspMatrix_step_eq P₀ Q₀ φ hx
        have hunit := qspUnitary_mem_unitaryGroup Φ hx
        rw [qspUnitary_succ_right, hmat, hstep] at hunit
        have hcol := congrFun (congrFun (mem_unitaryGroup_iff.mp hunit) false) false
        change (qspMatrix P₁ Q₁ x * (qspMatrix P₁ Q₁ x)ᴴ) false false =
          (1 : Matrix Bool Bool ℂ) false false at hcol
        simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, Matrix.one_apply,
          ↓reduceIte, qspMatrix, Matrix.of_apply, starPoly_eval_ofReal] at hcol
        have hre := congrArg Complex.re hcol
        simp only [Complex.one_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im] at hre
        have hsq1 : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x
        nlinarith [Complex.normSq_eq_norm_sq (P₁.eval (x : ℂ)),
          Complex.normSq_eq_norm_sq (Q₁.eval (x : ℂ)),
          Complex.normSq_apply (P₁.eval (x : ℂ)),
          Complex.normSq_apply (Q₁.eval (x : ℂ)), hsq1]
      · rw [qspUnitary_succ_right, hmat₀ x hx, qspMatrix_step_eq P₀ Q₀ φ hx]

private lemma coeff_two_mul_mul_starPoly {A : Polynomial ℂ} {m : ℕ} (hA : A.degree ≤ (m : ℕ)) :
    (A * starPoly A).coeff (2 * m) = ((‖A.coeff m‖ ^ 2 : ℝ) : ℂ) := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, m)]
  · rw [starPoly_coeff, Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hcoeff : ∀ c, m < c → A.coeff c = 0 := fun c hc =>
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hA (by exact_mod_cast hc))
    rcases Nat.lt_trichotomy a m with ha | rfl | ha
    · have hb : m < b := by omega
      rw [starPoly_coeff, hcoeff b hb, star_zero, mul_zero]
    · have hb : b = a := by omega
      subst hb
      exact False.elim (hne rfl)
    · rw [hcoeff a ha, zero_mul]
  · intro hm
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm

private lemma poly_unitary_of_Icc {P Q : Polynomial ℂ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    P * starPoly P + (1 - X ^ 2) * Q * starPoly Q = 1 := by
  refine poly_eq_of_Icc fun x hx => ?_
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, starPoly_eval_ofReal]
  have h1 : P.eval (x : ℂ) * star (P.eval (x : ℂ)) = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : Q.eval (x : ℂ) * star (Q.eval (x : ℂ)) = ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc (1 - (x : ℂ) ^ 2), h1, h2]
  exact_mod_cast h x hx

private lemma qspMatrix_peel_right_poly {P Q : Polynomial ℂ} (φ : ℝ) :
    let z := Complex.exp (Complex.I * φ)
    let P' : Polynomial ℂ := C (star z) * (X * P) + C z * ((1 - X ^ 2) * Q)
    let Q' : Polynomial ℂ := C z * (X * Q) - C (star z) * P
    C z * (X * P' - (1 - X ^ 2) * Q') = P ∧ C (star z) * (P' + X * Q') = Q := by
  have hzz : Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hCzz : C (Complex.exp (Complex.I * (φ : ℂ))) *
      C (star (Complex.exp (Complex.I * (φ : ℂ)))) = 1 := by
    rw [← map_mul, hzz, map_one]
  refine ⟨?_, ?_⟩
  · calc C (Complex.exp (Complex.I * φ)) *
          (X * (C (star (Complex.exp (Complex.I * φ))) * (X * P) +
            C (Complex.exp (Complex.I * φ)) * ((1 - X ^ 2) * Q)) -
            (1 - X ^ 2) * (C (Complex.exp (Complex.I * φ)) * (X * Q) -
              C (star (Complex.exp (Complex.I * φ))) * P))
        = (C (Complex.exp (Complex.I * φ)) * C (star (Complex.exp (Complex.I * φ)))) *
            ((X ^ 2 + (1 - X ^ 2)) * P) +
            C (Complex.exp (Complex.I * φ)) ^ 2 *
              (X * (1 - X ^ 2) * Q - (1 - X ^ 2) * (X * Q)) := by ring
      _ = P := by rw [hCzz]; ring
  · calc C (star (Complex.exp (Complex.I * φ))) *
          ((C (star (Complex.exp (Complex.I * φ))) * (X * P) +
            C (Complex.exp (Complex.I * φ)) * ((1 - X ^ 2) * Q)) +
            X * (C (Complex.exp (Complex.I * φ)) * (X * Q) -
              C (star (Complex.exp (Complex.I * φ))) * P))
        = (C (Complex.exp (Complex.I * φ)) * C (star (Complex.exp (Complex.I * φ)))) *
            (((1 - X ^ 2) + X ^ 2) * Q) +
            C (star (Complex.exp (Complex.I * φ))) ^ 2 * (X * P - X * P) := by ring
      _ = Q := by rw [hCzz]; ring

/-- Backward direction of [GilyenSuLowWiebe2019], Theorem 3 (pp. 8–9): every `(P, Q)` satisfying
`(i)–(iii)` is realized by some `Φ : Fin (k + 1) → ℝ`. -/
theorem exists_qspUnitary_of_polynomials :
    ∀ {k : ℕ} {P Q : Polynomial ℂ},
      P.degree ≤ (k : ℕ) → Q.degree < (k : ℕ) →
      HasParity P k → HasParity Q (k + 1) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) →
      ∃ Φ : Fin (k + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspUnitary Φ x = qspMatrix P Q x
  | 0, P, Q, hP, hQ, _, _, hnorm => by
      have hQ0 : Q = 0 := eq_zero_of_degree_lt_zero (by simpa using hQ)
      have hP0 : P = C (P.coeff 0) :=
        Polynomial.eq_C_of_degree_le_zero (by simpa using hP)
      have hc_norm : ‖P.coeff 0‖ = 1 := by
        have h1 := hnorm 1 ⟨by norm_num, by norm_num⟩
        rw [hQ0, hP0] at h1
        simp only [eval_zero, eval_C, Complex.ofReal_one, one_pow, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h1
        nlinarith [norm_nonneg (P.coeff 0)]
      set φ₀ := Complex.arg (P.coeff 0)
      have hc_eq : Complex.exp (Complex.I * φ₀) = P.coeff 0 := by
        have h := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
        rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h
      have hc_star : Complex.exp (-Complex.I * φ₀) = star (P.coeff 0) := by
        rw [← hc_eq, Complex.star_def, ← Complex.exp_conj]
        simp
      refine ⟨fun _ => φ₀, fun x _ => ?_⟩
      ext a b
      rw [hP0, hQ0]
      cases a <;> cases b <;>
        simp only [qspUnitary_zero_len, qspMatrix, expIZ_apply, Matrix.of_apply, eval_C,
          eval_zero, starPoly_C, starPoly_zero, mul_zero, zero_mul, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false, hc_eq, hc_star]
  | d + 1, P, Q, hP, hQ, hparP, hparQ, hnorm => by
      have hid := poly_unitary_of_Icc hnorm
      have hQdeg : Q.degree ≤ (d : ℕ) := by
        rw [Polynomial.degree_le_iff_coeff_zero Q (d : WithBot ℕ)]
        intro m hm
        have hm' : d < m := WithBot.coe_lt_coe.mp hm
        exact (Polynomial.degree_lt_iff_coeff_zero Q (d + 1)).mp hQ m (by omega)
      have hPcoeff : (P * starPoly P).coeff (2 * (d + 1)) = ((‖P.coeff (d + 1)‖ ^ 2 : ℝ) : ℂ) :=
        coeff_two_mul_mul_starPoly hP
      have hQcoeff : ((1 - X ^ 2) * Q * starPoly Q).coeff (2 * (d + 1)) =
          -((‖Q.coeff d‖ ^ 2 : ℝ) : ℂ) := by
        have hmul : (1 - X ^ 2) * Q * starPoly Q = (Q * starPoly Q) - X ^ 2 * (Q * starPoly Q) := by
          ring
        rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
        have hdegQQ : (Q * starPoly Q).degree ≤ (2 * d : ℕ) := by
          refine (Polynomial.degree_mul_le _ _).trans ?_
          rw [starPoly_degree]
          exact (add_le_add hQdeg hQdeg).trans_eq (by norm_cast; omega)
        have hzero : (Q * starPoly Q).coeff (2 * (d + 1)) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt hdegQQ (by exact_mod_cast (by omega : 2 * d < 2 * (d + 1))))
        have hle2 : 2 ≤ 2 * (d + 1) := by omega
        simp only [hle2, ↓reduceIte, hzero, zero_sub, show 2 * (d + 1) - 2 = 2 * d by omega,
          coeff_two_mul_mul_starPoly hQdeg]
      have hcoeff_eq := congrArg (fun R : Polynomial ℂ => R.coeff (2 * (d + 1))) hid
      rw [Polynomial.coeff_add, hPcoeff, hQcoeff, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hcoeff_eq
      have hnorm_eq : ‖P.coeff (d + 1)‖ = ‖Q.coeff d‖ := by
        have hre := congrArg Complex.re hcoeff_eq
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
        nlinarith [norm_nonneg (P.coeff (d + 1)), norm_nonneg (Q.coeff d)]
      set φ : ℝ := if Q.coeff d = 0 then 0 else Complex.arg (P.coeff (d + 1) / Q.coeff d) / 2
      set z := Complex.exp (Complex.I * φ)
      have htop : star z * P.coeff (d + 1) = z * Q.coeff d := by
        by_cases hq0 : Q.coeff d = 0
        · have hp0 : P.coeff (d + 1) = 0 := norm_eq_zero.mp (hnorm_eq.trans (by simp [hq0]))
          simp [hq0, hp0]
        · have hdiv_norm : ‖P.coeff (d + 1) / Q.coeff d‖ = 1 := by
            rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hq0)]
          have harg := Complex.norm_mul_exp_arg_mul_I (P.coeff (d + 1) / Q.coeff d)
          rw [hdiv_norm, Complex.ofReal_one, one_mul, mul_comm] at harg
          have h2φ : z * z = P.coeff (d + 1) / Q.coeff d := by
            rw [show z * z = Complex.exp (Complex.I * φ + Complex.I * φ) by
              simp [z, ← Complex.exp_add]]
            have : Complex.I * φ + Complex.I * φ =
                Complex.I * Complex.arg (P.coeff (d + 1) / Q.coeff d) := by
              simp only [φ, hq0, ↓reduceIte]; push_cast; ring
            rw [this, harg]
          have hzz : z * star z = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              show z = Complex.exp ((φ : ℂ) * Complex.I) by simp [z, mul_comm],
              Complex.norm_exp_ofReal_mul_I]
            norm_num
          calc star z * P.coeff (d + 1)
              = star z * (z * z * Q.coeff d) := by rw [h2φ, div_mul_cancel₀ _ hq0]
            _ = (z * star z) * (z * Q.coeff d) := by ring
            _ = z * Q.coeff d := by rw [hzz, one_mul]
      set P' : Polynomial ℂ := C (star z) * (X * P) + C z * ((1 - X ^ 2) * Q)
      set Q' : Polynomial ℂ := C z * (X * Q) - C (star z) * P
      have hpar1X2 : HasParity (1 - X ^ 2 : Polynomial ℂ) 0 :=
        HasParity.one.sub hasParity_X_sq
      have hparP' : HasParity P' d :=
        (HasParity.C_mul (star z) ((HasParity.X.mul hparP).mod_two (by omega))).add
          (HasParity.C_mul z ((hpar1X2.mul hparQ).mod_two (by omega)))
      have hparQ' : HasParity Q' (d + 1) :=
        (HasParity.C_mul z ((HasParity.X.mul hparQ).mod_two (by omega))).sub
          (HasParity.C_mul (star z) (hparP.mod_two (by omega)))
      have hdegP' : P'.degree ≤ (d : ℕ) := by
        rw [Polynomial.degree_le_iff_coeff_zero P' (d : WithBot ℕ)]
        intro m hm
        have hm' : d < m := WithBot.coe_lt_coe.mp hm
        have hP_zero : ∀ j, d + 1 < j → P.coeff j = 0 := fun j hj =>
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hP (by exact_mod_cast hj))
        have hQ_zero : ∀ j, d < j → Q.coeff j = 0 := fun j hj =>
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hQdeg (by exact_mod_cast hj))
        by_cases hmpar : m % 2 ≠ d % 2
        · exact hparP' m hmpar
        · have hm2 : m = d + 2 ∨ d + 3 ≤ m := by omega
          rcases hm2 with rfl | hm3
          · have hP'eq : P' = C (star z) * (X * P) + C z * (Q - X ^ 2 * Q) := by
              simp only [P']; ring
            rw [hP'eq, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_sub,
              coeff_X_pow_mul']
            have hQ1 : Q.coeff (d + 2) = 0 := hQ_zero (d + 2) (by omega)
            simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, hQ1, zero_sub]
            linear_combination htop
          · obtain ⟨m'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m'' ≠ 0)
            have hP'eq : P' = C (star z) * (X * P) + C z * (Q - X ^ 2 * Q) := by
              simp only [P']; ring
            rw [hP'eq, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_sub,
              coeff_X_pow_mul']
            have h1 : P.coeff (m' + 1) = 0 := hP_zero (m' + 1) (by omega)
            have h2 : Q.coeff (m' + 2) = 0 := hQ_zero (m' + 2) (by omega)
            have h3 : Q.coeff m' = 0 := hQ_zero m' (by omega)
            simp [h1, h2, h3]
      have hdegQ' : Q'.degree < (d : ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero Q' d]
        intro m hm
        have hP_zero : ∀ j, d + 1 < j → P.coeff j = 0 := fun j hj =>
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hP (by exact_mod_cast hj))
        have hQ_zero : ∀ j, d < j → Q.coeff j = 0 := fun j hj =>
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hQdeg (by exact_mod_cast hj))
        by_cases hmpar : m % 2 ≠ (d + 1) % 2
        · exact hparQ' m hmpar
        · have hm1 : m = d + 1 ∨ d + 2 ≤ m := by omega
          rcases hm1 with rfl | hm2
          · simp only [Q', coeff_sub, coeff_C_mul, coeff_X_mul]
            linear_combination -htop
          · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            have h1 : Q.coeff m' = 0 := hQ_zero m' (by omega)
            have h2 : P.coeff (m' + 1) = 0 := hP_zero (m' + 1) (by omega)
            simp [Q', h1, h2]
      have hid' : P' * starPoly P' + (1 - X ^ 2) * Q' * starPoly Q' = 1 := by
        have hzz : C z * C (star z) = 1 := by
          rw [← map_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            show z = Complex.exp ((φ : ℂ) * Complex.I) by simp [z, mul_comm],
            Complex.norm_exp_ofReal_mul_I]
          simp
        have hs : starPoly P' = C z * (X * starPoly P) + C (star z) * ((1 - X ^ 2) * starPoly Q) ∧
            starPoly Q' = C (star z) * (X * starPoly Q) - C z * starPoly P := by
          constructor <;> simp [P', Q']
        rw [hs.1, hs.2]
        calc (C (star z) * (X * P) + C z * ((1 - X ^ 2) * Q)) *
              (C z * (X * starPoly P) + C (star z) * ((1 - X ^ 2) * starPoly Q)) +
              (1 - X ^ 2) * (C z * (X * Q) - C (star z) * P) *
                (C (star z) * (X * starPoly Q) - C z * starPoly P)
            = (C z * C (star z)) *
                ((X ^ 2 + (1 - X ^ 2)) * (P * starPoly P) +
                  ((1 - X ^ 2) + X ^ 2) * ((1 - X ^ 2) * Q * starPoly Q)) := by ring
          _ = P * starPoly P + (1 - X ^ 2) * Q * starPoly Q := by rw [hzz]; ring
          _ = 1 := hid
      have hnorm' : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 = 1 := fun x hx => by
        have hev := congrArg (Polynomial.eval (x : ℂ)) hid'
        simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
          starPoly_eval_ofReal] at hev
        have h1 : P'.eval (x : ℂ) * star (P'.eval (x : ℂ)) = ((‖P'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : Q'.eval (x : ℂ) * star (Q'.eval (x : ℂ)) = ((‖Q'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [mul_assoc (1 - (x : ℂ) ^ 2), h1, h2] at hev
        exact_mod_cast hev
      obtain ⟨Φ', hΦ'⟩ := exists_qspUnitary_of_polynomials hdegP' hdegQ' hparP' hparQ' hnorm'
      refine ⟨Fin.snoc Φ' φ, fun x hx => ?_⟩
      have hsnoc : qspUnitary (Fin.snoc Φ' φ) x = qspUnitary Φ' x * qspW x * expIZ φ := by
        rw [qspUnitary_succ_right]
        congr 2
        · congr 1
          ext i
          simp
        · simp
      rw [hsnoc, hΦ' x hx, qspMatrix_step_eq P' Q' φ hx]
      obtain ⟨hPP', hQQ'⟩ := qspMatrix_peel_right_poly (P := P) (Q := Q) φ
      rw [hPP', hQQ']

/-- **Full `SU(2)` QSP characterization** ([GilyenSuLowWiebe2019], Theorem 3, pp. 8–9):
there exists `Φ : Fin (k + 1) → ℝ` with `qspUnitary Φ x = qspMatrix P Q x` for all `x ∈ [-1, 1]`
iff `P.degree ≤ k`, `Q.degree < k`, `HasParity P k`, `HasParity Q (k + 1)`, and
`‖P(x)‖^2 + (1 - x^2) ‖Q(x)‖^2 = 1` on `[-1, 1]`. -/
theorem qspUnitary_iff_polynomials {k : ℕ} (P Q : Polynomial ℂ) :
    (∃ Φ : Fin (k + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspUnitary Φ x = qspMatrix P Q x) ↔
      P.degree ≤ (k : ℕ) ∧ Q.degree < (k : ℕ) ∧
      HasParity P k ∧ HasParity Q (k + 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1 := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨P', Q', hP', hQ', hparP', hparQ', hnorm', hmat'⟩ :=
      exists_polynomials_of_qspUnitary Φ
    have hPeq : P' = P := poly_eq_of_Icc fun x hx => by
      have h := congrFun (congrFun ((hmat' x hx).symm.trans (hΦ x hx)) false) false
      simpa [qspMatrix] using h
    have hQeq : Q' = Q := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : (Complex.ofReal '' Set.Ioo (-1 : ℝ) 1).Infinite :=
        (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
      refine hinf.mono ?_
      rintro z ⟨x, hx, rfl⟩
      have hx_cc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      have h := congrFun (congrFun ((hmat' x hx_cc).symm.trans (hΦ x hx_cc)) false) true
      simp only [qspMatrix, Matrix.of_apply] at h
      have hpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      have hne1 : Complex.I ≠ 0 := Complex.I_ne_zero
      have hne2 : (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      exact mul_left_cancel₀ hne1 (mul_right_cancel₀ hne2 h)
    subst hPeq; subst hQeq
    exact ⟨hP', hQ', hparP', hparQ', hnorm'⟩
  · rintro ⟨hP, hQ, hparP, hparQ, hnorm⟩
    exact exists_qspUnitary_of_polynomials hP hQ hparP hparQ hnorm

end Theorem3

/-! ### Reflection QSP Realization and Real QSP (Corollaries 8 and 10) -/

section Corollaries8And10

/-- Single-polynomial reflection QSP ([GilyenSuLowWiebe2019], Corollary 8, pp. 12–13):
every polynomial `P ∈ ℂ[X]` of degree `≤ d` (`1 ≤ d`) satisfying the Theorem 4 conditions is
realized as the `(false, false)` entry of `qspReflect Φ x` on `[-1, 1]` for some phase sequence
`Φ : Fin d → ℝ`, with explicit boundary phases at `±1` and `0`. -/
theorem exists_qspReflect_of_P {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℂ) (hP_deg : P.natDegree ≤ d)
    (hP_par : HasParity P d) (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : Even d → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) :
    ∃ Φ : Fin d → ℝ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) ∧
      (∀ x : ℝ, (x = 1 ∨ x = -1) →
        P.eval (x : ℂ) = (x : ℂ) ^ d * Complex.exp (Complex.I * ∑ j, (Φ j : ℂ))) ∧
      (Even d → P.eval 0 =
        Complex.exp (-Complex.I * ∑ j : Fin d, ((-1 : ℝ) ^ ((j : ℕ) + 1) * Φ j : ℂ))) := by
  obtain ⟨Q, hQ_deg, hQ_par, hid⟩ := exists_Q_of_P d P hP_deg hP_par hP_le hP_ge hP_imag
  have hnorm : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1 := fun x hx => by
    have hev := congrArg (Polynomial.eval (x : ℂ)) hid
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
      starPoly_eval_ofReal] at hev
    have h1 : P.eval (x : ℂ) * star (P.eval (x : ℂ)) = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : Q.eval (x : ℂ) * star (Q.eval (x : ℂ)) = ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2] at hev
    exact_mod_cast hev
  have hP_deg' : P.degree ≤ (d : ℕ) :=
    Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hP_deg)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_qspUnitary_of_polynomials hP_deg' hQ_deg hP_par hQ_par hnorm
  let φ : Fin d → ℝ := fun i =>
    if h : (i : ℕ) = 0 then Φ₀ 0 + Φ₀ (Fin.last d) + ((d : ℝ) - 1) * Real.pi / 2
    else Φ₀ ⟨i, by omega⟩ - Real.pi / 2
  have hrealize : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect φ x false false = P.eval (x : ℂ) :=
    fun x hx => by
      have hlift := qspReflect_of_qspUnitary hd Φ₀ x
      have hU := congrFun (congrFun (hΦ₀ x hx) false) false
      dsimp only [φ]
      dsimp only at hlift
      simpa [qspMatrix] using hlift.trans hU
  refine ⟨φ, hrealize, fun x hx => ?_, fun hd_ev => ?_⟩
  · have hx_cc : x ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hx with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    rw [← hrealize x hx_cc, qspReflect_boundary_pm_one φ hx]
  · have h0_cc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h0 := hrealize 0 h0_cc
    simp only [Complex.ofReal_zero] at h0
    rw [← h0, qspReflect_boundary_zero_of_even hd_ev φ]

/-- Real reflection QSP ([GilyenSuLowWiebe2019], Corollary 10, p. 14): every real polynomial
`P_R ∈ ℝ[X]` of degree `≤ d` (`1 ≤ d`) with parity `d mod 2` and `|P_R(x)| ≤ 1` on `[-1, 1]`
equals `rePoly P` for a Corollary 8 complex QSP polynomial `P` realized by some `Φ : Fin d → ℝ`
on `[-1, 1]`. -/
theorem exists_qspReflect_of_real {d : ℕ} (hd : 1 ≤ d) (P_R : Polynomial ℝ)
    (hP_deg : P_R.natDegree ≤ d) (hP_par : HasParity P_R d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ P : Polynomial ℂ, ∃ Φ : Fin d → ℝ,
      P.natDegree ≤ d ∧ HasParity P d ∧ rePoly P = P_R ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, (qspReflect Φ x false false).re = P_R.eval x) := by
  have hQ0_deg : (0 : Polynomial ℝ).degree < (d : WithBot ℕ) :=
    WithBot.bot_lt_coe d
  have hle : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      P_R.eval x ^ 2 + (1 - x ^ 2) * (0 : Polynomial ℝ).eval x ^ 2 ≤ 1 := fun x hx => by
    have h1 := hP_le x hx
    simp only [eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    nlinarith [abs_le.mp h1]
  obtain ⟨P, Q, hP_c_deg, hQ_c_deg, hP_c_par, hQ_c_par, hid, hreP, _⟩ :=
    exists_complex_qsp_of_real d P_R 0 hP_deg hQ0_deg hP_par (HasParity.zero (d + 1)) hle
  obtain ⟨_, _, hP_cond1, hP_cond2, hP_cond3⟩ :=
    (exists_Q_iff_of_P d P).mp ⟨hP_c_deg, hP_c_par, Q, hQ_c_deg, hQ_c_par, hid⟩
  obtain ⟨Φ, hΦ, _, _⟩ :=
    exists_qspReflect_of_P hd P hP_c_deg hP_c_par hP_cond1 hP_cond2 hP_cond3
  refine ⟨P, Φ, hP_c_deg, hP_c_par, hreP, hΦ, fun x hx => ?_⟩
  rw [hΦ x hx, rePoly_eq_iff_re_eval.mp hreP x]

end Corollaries8And10

end Cslib.Quantum.QSVT
