/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.QSVT.BlockEncoding
public import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
public import CslibFrontier.Foundations.Quantum.QSVT.QuantumSignalProcessing
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.Ring

/-!
# Quantum Singular Value Transformation

This module formalizes the **Quantum Singular Value Transformation (QSVT)** of Gilyén, Su, Low,
and Wiebe ([GilyenSuLowWiebe2019], §3.2, pp. 17–20) over finite-dimensional complex matrix
algebras, together with polynomial contraction bounds and Corollary 18 real-polynomial QSVT:

1. **Orthogonal projectors and alternating phase modulation (`OrthogonalProj`, `projPhase`,
   `altPhaseSeq`):** a bundled orthogonal projector `Π` (`Πᴴ = Π`, `Π * Π = Π`) has `L2Operator`
   norm at most `1`; the reflection phase unitary `projPhase Π φ = exp(i φ (2 Π - I))` is unitary
   and maps `+1` and `0` eigenspaces to `exp(±i φ)`. Iterating `projPhase` with alternating `U`
   and `Uᴴ` gives `altPhaseSeq` (`U_Φ`, Definition 15, Eq. (31), p. 17), which is unitary and
   satisfies `‖U_Φ - U'_Φ‖ ≤ d * ‖U - U'‖`.
2. **Singular value transformation (`svTransformEven`, `svTransformOdd`):** defined canonically via
   the positive semidefinite eigenbasis of `Aᴴ * A` (Definition 16, p. 18), agreeing with any
   singular value decomposition (`svTransformEven_mulVec`, `svTransformOdd_mulVec`) and with matrix
   polynomials `aeval (Aᴴ * A) Q` / `A * aeval (Aᴴ * A) Q` (`svTransformEven_polynomial`,
   `svTransformOdd_polynomial`). Both satisfy sharp `L2Operator` contraction and singular-value-gap
   approximation bounds (`l2_opNorm_svTransformEven_le`, `l2_opNorm_svTransformOdd_le`,
   `l2_opNorm_svTransformOdd_sub_le_of_singular_values`).
3. **QSVT by alternating phase modulation (Theorem 17, Corollary 18, pp. 18–19):** decomposing
   `ℂ^ι` along the eigenbasis of `Aᴴ * A + Π` separates `ker Π`, `σ = 0`, `σ = 1`, and `2D`
   Jordan–SVD subspaces (`qspR σ`), proving `Π' U_Φ Π = P^{(SV)}(Π̃ U Π)`
   (`proj_altPhaseSeq_odd_of_qspReflect`, `proj_altPhaseSeq_even_of_qspReflect`), its `1`-ancilla
   LCU extension for real polynomials (`qspRealCtrlU`, `exists_altPhaseSeq_of_real`), and ancilla
   block-encoding QSVT extraction (`blockExtract_altPhaseSeq_odd`, `blockExtract_altPhaseSeq_even`).

## Main definitions

* `Cslib.Quantum.QSVT.OrthogonalProj`: orthogonal projector on `ι` (`hermitian` and `idem`).
* `Cslib.Quantum.QSVT.projPhase`: projector-controlled phase unitary `e^{i φ (2Π - I)}`.
* `Cslib.Quantum.QSVT.altPhaseSeq`: alternating phase modulation sequence `U_Φ`
  ([GilyenSuLowWiebe2019], Definition 15, Eq. (31), p. 17).
* `Cslib.Quantum.QSVT.svTransformEven`, `Cslib.Quantum.QSVT.svTransformOdd`: even and odd
  singular value transformations `f^{(SV)}(A)` ([GilyenSuLowWiebe2019], Definition 16, p. 18).
* `Cslib.Quantum.QSVT.qspRealCtrlU`: ancilla-controlled unitary `|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ}`
  for real-polynomial QSVT ([GilyenSuLowWiebe2019], Corollary 18, Eq. (33), p. 19).

## Main results

* `Cslib.Quantum.QSVT.projPhase_mem_unitaryGroup`,
  `Cslib.Quantum.QSVT.altPhaseSeq_mem_unitaryGroup`: unitarity of `projPhase` and `altPhaseSeq`.
* `Cslib.Quantum.QSVT.svTransformEven_polynomial`, `Cslib.Quantum.QSVT.svTransformOdd_polynomial`:
  polynomial formulas `aeval (Aᴴ * A) Q` and `A * aeval (Aᴴ * A) Q`.
* `Cslib.Quantum.QSVT.l2_opNorm_svTransformEven_le`,
  `Cslib.Quantum.QSVT.l2_opNorm_svTransformOdd_le`: operator-norm bounds on `svTransformEven` and
  `svTransformOdd`.
* `Cslib.Quantum.QSVT.exists_altPhaseSeq_odd`, `Cslib.Quantum.QSVT.exists_altPhaseSeq_even`:
  complex polynomial QSVT ([GilyenSuLowWiebe2019], Theorem 17, Eq. (32), pp. 18–19).
* `Cslib.Quantum.QSVT.exists_altPhaseSeq_of_real`: real polynomial QSVT
  ([GilyenSuLowWiebe2019], Corollary 18, Eq. (33), p. 19).

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §3.2.
-/

public section

namespace Cslib.Quantum.QSVT

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace

/-! ### Orthogonal Projectors and Alternating Phase Sequences -/

section ProjectorsAndPhases

/-- Orthogonal projector on `ι` (`Πᴴ = Π` and `Π * Π = Π`). -/
@[ext]
structure OrthogonalProj (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Underlying Hermitian idempotent matrix. -/
  proj : Matrix ι ι ℂ
  /-- Self-adjointness `Πᴴ = Π`. -/
  hermitian : proj.IsHermitian
  /-- Idempotence `Π * Π = Π`. -/
  idem : proj * proj = proj

namespace OrthogonalProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Identity projector `1`. -/
@[expose] def one (ι : Type*) [Fintype ι] [DecidableEq ι] : OrthogonalProj ι where
  proj := 1
  hermitian := isHermitian_one
  idem := Matrix.one_mul 1

/-- Zero projector `0`. -/
@[expose] def zero (ι : Type*) [Fintype ι] [DecidableEq ι] : OrthogonalProj ι where
  proj := 0
  hermitian := isHermitian_zero
  idem := Matrix.zero_mul 0

/-- Orthogonal complement projector `1 - Π`. -/
@[expose] def comp (P₀ : OrthogonalProj ι) : OrthogonalProj ι where
  proj := 1 - P₀.proj
  hermitian := isHermitian_one.sub P₀.hermitian
  idem := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, P₀.idem,
      sub_self, sub_zero]

/-- Ancilla projector `|k₀⟩⟨k₀| ⊗ I` bundled as an `OrthogonalProj`. -/
@[expose] noncomputable def ancilla {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ) :
    OrthogonalProj (κ × ι) where
  proj := ancillaProj k₀
  hermitian := ancillaProj_isHermitian k₀
  idem := ancillaProj_mul_self k₀

@[simp]
theorem one_proj : (one ι).proj = 1 :=
  rfl

@[simp]
theorem zero_proj : (zero ι).proj = 0 :=
  rfl

@[simp]
theorem comp_proj (P₀ : OrthogonalProj ι) : P₀.comp.proj = 1 - P₀.proj :=
  rfl

@[simp]
theorem ancilla_proj {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ) :
    (ancilla (ι := ι) k₀).proj = ancillaProj k₀ :=
  rfl

theorem mulVec_idem (P₀ : OrthogonalProj ι) (v : ι → ℂ) :
    P₀.proj *ᵥ (P₀.proj *ᵥ v) = P₀.proj *ᵥ v := by
  rw [mulVec_mulVec, P₀.idem]

theorem mulVec_comp_mulVec_eq_zero (P₀ : OrthogonalProj ι) (v : ι → ℂ) :
    P₀.proj *ᵥ ((1 - P₀.proj) *ᵥ v) = 0 := by
  rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, P₀.idem, sub_self, zero_mulVec]

/-- For an orthogonal projector `Π`, `∑ i, ‖(Π *ᵥ v) i‖ ^ 2 = Re (star v ⬝ᵥ (Π *ᵥ v))`. -/
theorem sum_norm_sq_mulVec_eq_re (P₀ : OrthogonalProj ι) (v : ι → ℂ) :
    ∑ i : ι, ‖(P₀.proj *ᵥ v) i‖ ^ 2 = Complex.re (star v ⬝ᵥ (P₀.proj *ᵥ v)) := by
  rw [Matrix.sum_norm_sq_mulVec_eq_re_dotProduct P₀.proj v, P₀.hermitian.eq, P₀.idem]
  rfl

/-- Orthogonal projectors have `L2Operator` norm at most `1`. -/
theorem l2_opNorm_le_one (P₀ : OrthogonalProj ι) : ‖P₀.proj‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg v), EuclideanSpace.norm_sq_eq]
  change ∑ i : ι, ‖(P₀.proj *ᵥ v.ofLp) i‖ ^ 2 ≤ ‖v‖ ^ 2
  have hcomp : ∑ i : ι, ‖((1 - P₀.proj) *ᵥ v.ofLp) i‖ ^ 2 =
      Complex.re (star v.ofLp ⬝ᵥ ((1 - P₀.proj) *ᵥ v.ofLp)) := by
    simpa only [comp_proj] using P₀.comp.sum_norm_sq_mulVec_eq_re v.ofLp
  have hpos : 0 ≤ ∑ i : ι, ‖(v.ofLp - P₀.proj *ᵥ v.ofLp) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re,
    show (star v.ofLp ⬝ᵥ v.ofLp).re = RCLike.re (star v.ofLp ⬝ᵥ v.ofLp) from rfl,
    Matrix.re_star_dotProduct_self, ← P₀.sum_norm_sq_mulVec_eq_re,
    ← EuclideanSpace.norm_sq_eq] at hcomp
  linarith

end OrthogonalProj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Projector-controlled phase operator `e^{i φ (2 Π - I)} = e^{-i φ} I + (e^{i φ} - e^{-i φ}) Π`
([GilyenSuLowWiebe2019], §3.2, p. 17). -/
@[expose] noncomputable def projPhase (P₀ : OrthogonalProj ι) (φ : ℝ) : Matrix ι ι ℂ :=
  Complex.exp (-Complex.I * φ) • (1 : Matrix ι ι ℂ) +
    (Complex.exp (Complex.I * φ) - Complex.exp (-Complex.I * φ)) • P₀.proj

@[simp]
theorem projPhase_zero (P₀ : OrthogonalProj ι) : projPhase P₀ 0 = 1 := by
  simp [projPhase]

theorem projPhase_mul_projPhase (P₀ : OrthogonalProj ι) (φ₁ φ₂ : ℝ) :
    projPhase P₀ φ₁ * projPhase P₀ φ₂ = projPhase P₀ (φ₁ + φ₂) := by
  simp only [projPhase, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, P₀.idem]
  set p1 := Complex.exp (Complex.I * (φ₁ : ℂ))
  set m1 := Complex.exp (-Complex.I * (φ₁ : ℂ))
  set p2 := Complex.exp (Complex.I * (φ₂ : ℂ))
  set m2 := Complex.exp (-Complex.I * (φ₂ : ℂ))
  have hp : p1 * p2 = Complex.exp (Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) := by
    simp only [p1, p2, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hm : m1 * m2 = Complex.exp (-Complex.I * ((φ₁ + φ₂ : ℝ) : ℂ)) := by
    simp only [m1, m2, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hp, ← hm]
  ring

@[simp]
theorem projPhase_conjTranspose (P₀ : OrthogonalProj ι) (φ : ℝ) :
    (projPhase P₀ φ)ᴴ = projPhase P₀ (-φ) := by
  have h1 : star (Complex.exp (-Complex.I * (φ : ℂ))) =
      Complex.exp (-Complex.I * ((-φ : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_neg]
  have h2 : star (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_neg]
  simp only [projPhase, conjTranspose_add, conjTranspose_smul, conjTranspose_one, P₀.hermitian.eq,
    star_sub, h1, h2]

theorem projPhase_mem_unitaryGroup (P₀ : OrthogonalProj ι) (φ : ℝ) :
    projPhase P₀ φ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  change projPhase P₀ φ * (projPhase P₀ φ)ᴴ = 1
  rw [projPhase_conjTranspose, projPhase_mul_projPhase, add_neg_cancel, projPhase_zero]

theorem projPhase_mulVec_of_eq (P₀ : OrthogonalProj ι) (φ : ℝ) {v : ι → ℂ}
    (hv : P₀.proj *ᵥ v = v) :
    projPhase P₀ φ *ᵥ v = Complex.exp (Complex.I * (φ : ℂ)) • v := by
  simp only [projPhase, add_mulVec, smul_mulVec, one_mulVec, hv]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem projPhase_mulVec_of_zero (P₀ : OrthogonalProj ι) (φ : ℝ) {v : ι → ℂ}
    (hv : P₀.proj *ᵥ v = 0) :
    projPhase P₀ φ *ᵥ v = Complex.exp (-Complex.I * (φ : ℂ)) • v := by
  simp only [projPhase, add_mulVec, smul_mulVec, one_mulVec, hv, smul_zero, add_zero]

/-- **Alternating phase modulation sequence** `U_Φ` ([GilyenSuLowWiebe2019], Definition 15,
Eq. (31), p. 17): prepends `e^{i φ_0 (2 Π̃ - I)} U` when `d` is even (`d + 1` odd) and
`e^{i φ_0 (2 Π - I)} Uᴴ` when `d` is odd (`d + 1` even), matching 1-indexed `U_Φ` from the right. -/
@[expose] noncomputable def altPhaseSeq (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) :
    ∀ {d : ℕ}, (Fin d → ℝ) → Matrix ι ι ℂ
  | 0, _ => 1
  | d + 1, Φ =>
      let P := if Even d then P₁ else P₀
      let V := if Even d then U else Uᴴ
      projPhase P (Φ 0) * V * altPhaseSeq U P₀ P₁ (Fin.tail Φ)

@[simp]
theorem altPhaseSeq_zero (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) (Φ : Fin 0 → ℝ) :
    altPhaseSeq U P₀ P₁ Φ = 1 :=
  rfl

theorem altPhaseSeq_succ (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι) {d : ℕ}
    (Φ : Fin (d + 1) → ℝ) :
    altPhaseSeq U P₀ P₁ Φ =
      projPhase (if Even d then P₁ else P₀) (Φ 0) *
        (if Even d then U else Uᴴ) * altPhaseSeq U P₀ P₁ (Fin.tail Φ) :=
  rfl

/-- `altPhaseSeq U Π Πtilde Φ` is unitary whenever `U` is unitary. -/
theorem altPhaseSeq_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) :
    ∀ {d : ℕ} (Φ : Fin d → ℝ), altPhaseSeq U P₀ P₁ Φ ∈ unitaryGroup ι ℂ
  | 0, _ => by simp
  | d + 1, Φ => by
      have hV : (if Even d then U else Uᴴ) ∈ unitaryGroup ι ℂ := by
        split_ifs
        · exact hU
        · rw [← star_eq_conjTranspose]
          exact Unitary.star_mem hU
      rw [altPhaseSeq_succ]
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ (projPhase_mem_unitaryGroup _ _) hV)
        (altPhaseSeq_mem_unitaryGroup hU P₀ P₁ (Fin.tail Φ))

/-- Sensitivity of `altPhaseSeq` to perturbation of `U`:
`‖U_Φ - U'_Φ‖ ≤ d * ‖U - U'‖` when `U, U'` are unitary ([GilyenSuLowWiebe2019], Lemma 22). -/
theorem l2_opNorm_altPhaseSeq_sub_le {U U' : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hU' : U' ∈ unitaryGroup ι ℂ) (P₀ P₁ : OrthogonalProj ι) :
    ∀ {d : ℕ} (Φ : Fin d → ℝ),
      ‖altPhaseSeq U P₀ P₁ Φ - altPhaseSeq U' P₀ P₁ Φ‖ ≤ (d : ℝ) * ‖U - U'‖
  | 0, _ => by simp
  | d + 1, Φ => by
      have ih := l2_opNorm_altPhaseSeq_sub_le hU hU' P₀ P₁ (Fin.tail Φ)
      set P := if Even d then P₁ else P₀
      set V := if Even d then U else Uᴴ
      set V' := if Even d then U' else U'ᴴ
      set R := altPhaseSeq U P₀ P₁ (Fin.tail Φ)
      set R' := altPhaseSeq U' P₀ P₁ (Fin.tail Φ)
      have hV : ‖V‖ ≤ 1 := by
        dsimp [V]
        split_ifs
        · exact l2_opNorm_le_one_of_mem_unitaryGroup hU
        · rw [l2_opNorm_conjTranspose]
          exact l2_opNorm_le_one_of_mem_unitaryGroup hU
      have hV_sub : ‖V - V'‖ = ‖U - U'‖ := by
        dsimp [V, V']
        split_ifs
        · rfl
        · rw [← conjTranspose_sub, l2_opNorm_conjTranspose]
      have hP : ‖projPhase P (Φ 0)‖ ≤ 1 :=
        l2_opNorm_le_one_of_mem_unitaryGroup (projPhase_mem_unitaryGroup P (Φ 0))
      have hR' : ‖R'‖ ≤ 1 :=
        l2_opNorm_le_one_of_mem_unitaryGroup
          (altPhaseSeq_mem_unitaryGroup hU' P₀ P₁ (Fin.tail Φ))
      have hsplit : altPhaseSeq U P₀ P₁ Φ - altPhaseSeq U' P₀ P₁ Φ =
          projPhase P (Φ 0) * ((V - V') * R' + V * (R - R')) := by
        rw [altPhaseSeq_succ, altPhaseSeq_succ]
        change projPhase P (Φ 0) * V * R - projPhase P (Φ 0) * V' * R' = _
        noncomm_ring
      rw [hsplit]
      calc ‖projPhase P (Φ 0) * ((V - V') * R' + V * (R - R'))‖
          ≤ ‖projPhase P (Φ 0)‖ * ‖(V - V') * R' + V * (R - R')‖ := l2_opNorm_mul _ _
        _ ≤ 1 * (‖(V - V') * R'‖ + ‖V * (R - R')‖) :=
            mul_le_mul hP (norm_add_le ((V - V') * R') (V * (R - R'))) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖V - V'‖ * ‖R'‖ + ‖V‖ * ‖R - R'‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (l2_opNorm_mul (V - V') R') (l2_opNorm_mul V (R - R'))) zero_le_one
        _ ≤ 1 * (‖U - U'‖ * 1 + 1 * ((d : ℝ) * ‖U - U'‖)) := by
            rw [hV_sub]
            exact mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hR' (norm_nonneg _))
              (mul_le_mul hV ih (norm_nonneg _) zero_le_one)) zero_le_one
        _ = ((d + 1 : ℕ) : ℝ) * ‖U - U'‖ := by push_cast; ring

end ProjectorsAndPhases

/-! ### Singular Value Transformations (`svTransformEven`, `svTransformOdd`) -/

section SVTransform

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Even singular value transformation** `f^{(SV)}(A)` ([GilyenSuLowWiebe2019], Definition 16,
p. 18): applies `f(σ_i)` in the orthonormal eigenbasis of `Aᴴ * A` (`σ_i = √(λ_i(Aᴴ * A))`). -/
@[expose] noncomputable def svTransformEven (f : ℝ → ℂ) (A : Matrix m n ℂ) : Matrix n n ℂ :=
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  (Matrix.IsHermitian.eigenvectorUnitary hH : Matrix n n ℂ) *
    diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i))) *
    (Matrix.IsHermitian.eigenvectorUnitary hH : Matrix n n ℂ)ᴴ

/-- **Odd singular value transformation** `f^{(SV)}(A)` ([GilyenSuLowWiebe2019], Definition 16,
p. 18): `A * svTransformEven (fun σ => if σ = 0 then 0 else f σ / σ) A`. -/
@[expose] noncomputable def svTransformOdd (f : ℝ → ℂ) (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A * svTransformEven (fun x => if x = 0 then 0 else f x / x) A

private lemma eigenvalues_conjTranspose_mul_self_nonneg (A : Matrix m n ℂ) (i : n) :
    0 ≤ Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i :=
  (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i

private lemma eigenvalues_conjTranspose_mul_self_le_opNorm_sq (A : Matrix m n ℂ) (i : n) :
    Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i ≤ ‖A‖ ^ 2 := by
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  let v : EuclideanSpace ℂ n := Matrix.IsHermitian.eigenvectorBasis hH i
  have hv_norm : ‖v‖ = 1 := (Matrix.IsHermitian.eigenvectorBasis hH).orthonormal.1 i
  have heig : Matrix.IsHermitian.eigenvalues hH i =
      Complex.re (star v.ofLp ⬝ᵥ ((Aᴴ * A) *ᵥ v.ofLp)) :=
    Matrix.IsHermitian.eigenvalues_eq hH i
  have hnorm_sq : Complex.re (star v.ofLp ⬝ᵥ ((Aᴴ * A) *ᵥ v.ofLp)) =
      ∑ k : m, ‖(A *ᵥ v.ofLp) k‖ ^ 2 :=
    (Matrix.sum_norm_sq_mulVec_eq_re_dotProduct A v.ofLp).symm
  have hop := Matrix.l2_opNorm_mulVec A v
  have hsq : ∑ k : m, ‖(A *ᵥ v.ofLp) k‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rwa [EuclideanSpace.norm_sq_eq] at hpow
  rw [heig, hnorm_sq]
  simpa only [hv_norm, mul_one] using hsq

private lemma singularValue_mem_Icc (A : Matrix m n ℂ) {R : ℝ} (hA : ‖A‖ ≤ R) (i : n) :
    Real.sqrt (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i) ∈
      Set.Icc 0 R := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hR : 0 ≤ R := (norm_nonneg A).trans hA
  calc Real.sqrt (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i)
      ≤ Real.sqrt (‖A‖ ^ 2) :=
          Real.sqrt_le_sqrt (eigenvalues_conjTranspose_mul_self_le_opNorm_sq A i)
    _ = ‖A‖ := Real.sqrt_sq (norm_nonneg A)
    _ ≤ R := hA

@[simp]
theorem svTransformEven_eigenvectorBasis (f : ℝ → ℂ) (A : Matrix m n ℂ) (i : n) :
    svTransformEven f A *ᵥ
        ⇑(Matrix.IsHermitian.eigenvectorBasis (Matrix.isHermitian_conjTranspose_mul_self A) i) =
      f (Real.sqrt (Matrix.IsHermitian.eigenvalues
          (Matrix.isHermitian_conjTranspose_mul_self A) i)) •
        ⇑(Matrix.IsHermitian.eigenvectorBasis (Matrix.isHermitian_conjTranspose_mul_self A) i) := by
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  have hstar : (Matrix.IsHermitian.eigenvectorUnitary hH : Matrix n n ℂ)ᴴ *ᵥ
      ⇑(Matrix.IsHermitian.eigenvectorBasis hH i) = Pi.single i 1 := by
    simpa only [← star_eq_conjTranspose] using
      Matrix.IsHermitian.star_eigenvectorUnitary_mulVec hH i
  rw [svTransformEven, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hstar,
    Matrix.diagonal_mulVec_single]
  simp only [mul_one]
  rw [show Pi.single i (f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i))) =
      f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i)) • Pi.single i (1 : ℂ) by
        ext j; by_cases hj : j = i <;> simp [hj],
    mulVec_smul, Matrix.IsHermitian.eigenvectorUnitary_mulVec hH i]

/-- Action of `svTransformEven f A` on any right singular eigenvector of `Aᴴ * A`. -/
theorem svTransformEven_mulVec (f : ℝ → ℂ) (A : Matrix m n ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    {v : n → ℂ} (hv : (Aᴴ * A) *ᵥ v = ((σ ^ 2 : ℝ) : ℂ) • v) :
    svTransformEven f A *ᵥ v = f σ • v := by
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := ↑(Matrix.IsHermitian.eigenvectorUnitary hH)
  let w : n → ℂ := Uᴴ *ᵥ v
  have hU_mul : Uᴴ * U = 1 :=
    Unitary.coe_star_mul_self (Matrix.IsHermitian.eigenvectorUnitary hH)
  have hU_mul' : U * Uᴴ = 1 :=
    Unitary.coe_mul_star_self (Matrix.IsHermitian.eigenvectorUnitary hH)
  have hspec : Uᴴ * (Aᴴ * A) =
      diagonal (fun i => (Matrix.IsHermitian.eigenvalues hH i : ℂ)) * Uᴴ := by
    conv_lhs =>
      rw [Matrix.IsHermitian.spectral_theorem hH, Unitary.conjStarAlgAut_apply,
        star_eq_conjTranspose]
    change Uᴴ * (U * diagonal (fun i => (Matrix.IsHermitian.eigenvalues hH i : ℂ)) * Uᴴ) = _
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU_mul, Matrix.one_mul]
  have hw_eq : diagonal (fun i => (Matrix.IsHermitian.eigenvalues hH i : ℂ)) *ᵥ w =
      ((σ ^ 2 : ℝ) : ℂ) • w := by
    dsimp [w]
    rw [mulVec_mulVec, ← hspec, ← mulVec_mulVec, hv, mulVec_smul]
    norm_cast
  have hdiag_eq : diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i))) *ᵥ w =
      f σ • w := by
    ext i
    have hi := congrFun hw_eq i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases hwi : w i = 0
    · simp [hwi]
    · have heig : (Matrix.IsHermitian.eigenvalues hH i : ℂ) = ((σ ^ 2 : ℝ) : ℂ) :=
        mul_right_cancel₀ hwi hi
      have heigR : Matrix.IsHermitian.eigenvalues hH i = σ ^ 2 := Complex.ofReal_injective heig
      rw [heigR, Real.sqrt_sq hσ]
  calc svTransformEven f A *ᵥ v
      = U *ᵥ (diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i))) *ᵥ w) := by
          simp only [svTransformEven, U, w, Matrix.mul_assoc, ← mulVec_mulVec]
    _ = U *ᵥ (f σ • w) := by rw [hdiag_eq]
    _ = f σ • (U *ᵥ (Uᴴ *ᵥ v)) := by rw [mulVec_smul]
    _ = f σ • v := by rw [mulVec_mulVec, hU_mul', one_mulVec]

/-- Action of `svTransformOdd f A` on any right singular eigenvector of `Aᴴ * A`. -/
theorem svTransformOdd_mulVec (f : ℝ → ℂ) (A : Matrix m n ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    {v : n → ℂ} (hv : (Aᴴ * A) *ᵥ v = ((σ ^ 2 : ℝ) : ℂ) • v) :
    svTransformOdd f A *ᵥ v = if σ = 0 then 0 else (f σ / σ) • (A *ᵥ v) := by
  rw [svTransformOdd, ← mulVec_mulVec,
    svTransformEven_mulVec (fun x => if x = 0 then 0 else f x / x) A hσ hv]
  split_ifs with h0
  · simp
  · rw [mulVec_smul]

theorem svTransformEven_congr {f g : ℝ → ℂ} (A : Matrix m n ℂ)
    (h : ∀ i, f (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i)) =
      g (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i))) :
    svTransformEven f A = svTransformEven g A := by
  simp only [svTransformEven]
  congr 2
  ext i j
  simp only [diagonal_apply]
  split_ifs with hij
  · exact h i
  · rfl

theorem svTransformEven_add (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformEven (fun x => f x + g x) A = svTransformEven f A + svTransformEven g A := by
  have hd : diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i)) + g (Real.sqrt
        (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i))) =
      diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i))) +
      diagonal (fun i => g (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i))) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp only [svTransformEven, hd, Matrix.mul_add, Matrix.add_mul]

theorem svTransformEven_sub (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformEven (fun x => f x - g x) A = svTransformEven f A - svTransformEven g A := by
  have hd : diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i)) - g (Real.sqrt
        (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i))) =
      diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i))) -
      diagonal (fun i => g (Real.sqrt (Matrix.IsHermitian.eigenvalues
        (Matrix.isHermitian_conjTranspose_mul_self A) i))) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp only [svTransformEven, hd, Matrix.mul_sub, Matrix.sub_mul]

theorem svTransformEven_smul (c : ℂ) (f : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformEven (fun x => c * f x) A = c • svTransformEven f A := by
  have hd : diagonal (fun i => c * f (Real.sqrt
      (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i))) =
      c • diagonal (fun i => f (Real.sqrt
        (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i))) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp only [svTransformEven, hd, Matrix.mul_smul, Matrix.smul_mul]

theorem svTransformOdd_add (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => f x + g x) A = svTransformOdd f A + svTransformOdd g A := by
  have hfn : (fun x => if x = 0 then (0 : ℂ) else (f x + g x) / x) =
      fun x => (if x = 0 then (0 : ℂ) else f x / x) +
        (if x = 0 then (0 : ℂ) else g x / x) := by
    ext x
    split_ifs <;> simp [add_div]
  simp only [svTransformOdd, hfn, svTransformEven_add, Matrix.mul_add]

theorem svTransformOdd_sub (f g : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => f x - g x) A = svTransformOdd f A - svTransformOdd g A := by
  have hfn : (fun x => if x = 0 then (0 : ℂ) else (f x - g x) / x) =
      fun x => (if x = 0 then (0 : ℂ) else f x / x) -
        (if x = 0 then (0 : ℂ) else g x / x) := by
    ext x
    split_ifs <;> simp [sub_div]
  simp only [svTransformOdd, hfn, svTransformEven_sub, Matrix.mul_sub]

theorem svTransformOdd_smul (c : ℂ) (f : ℝ → ℂ) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => c * f x) A = c • svTransformOdd f A := by
  have hfn : (fun x => if x = 0 then (0 : ℂ) else (c * f x) / x) =
      fun x => c * (if x = 0 then (0 : ℂ) else f x / x) := by
    ext x
    split_ifs <;> simp [mul_div_assoc]
  simp only [svTransformOdd, hfn, svTransformEven_smul, Matrix.mul_smul]

private lemma aeval_mulVec_of_mulVec_eq {H : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (hv : H *ᵥ v = μ • v) (Q : Polynomial ℂ) :
    Polynomial.aeval H Q *ᵥ v = Q.eval μ • v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add, add_mulVec, add_smul, hp, hq]
  | monomial k c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Polynomial.eval_monomial]
      have hpow : ∀ r : ℕ, (H ^ r) *ᵥ v = (μ ^ r) • v := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, ← pow_succ]
      rw [smul_mulVec, hpow k, smul_smul, mul_comm]

/-- Even polynomial QSVT agrees with `Polynomial.aeval (Aᴴ * A) Q` where `P = Q(X²)`. -/
theorem svTransformEven_polynomial {P Q : Polynomial ℂ} (hPQ : P = Q.comp (Polynomial.X ^ 2))
    (A : Matrix m n ℂ) :
    svTransformEven (fun x => P.eval (x : ℂ)) A = Polynomial.aeval (Aᴴ * A) Q := by
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  apply Matrix.toEuclideanLin.injective <|
    (Matrix.IsHermitian.eigenvectorBasis hH).toBasis.ext fun i => ?_
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
  congr 1
  have hvec : (Aᴴ * A) *ᵥ ⇑(Matrix.IsHermitian.eigenvectorBasis hH i) =
      (Matrix.IsHermitian.eigenvalues hH i : ℂ) •
        ⇑(Matrix.IsHermitian.eigenvectorBasis hH i) := by
    rw [Matrix.IsHermitian.mulVec_eigenvectorBasis hH i]
    ext k
    simp [Complex.real_smul]
  rw [svTransformEven_eigenvectorBasis, aeval_mulVec_of_mulVec_eq hvec Q, hPQ,
    Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, ← Complex.ofReal_pow,
    Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg A i)]

/-- Odd polynomial QSVT agrees with `A * Polynomial.aeval (Aᴴ * A) Q` where `P = X * Q(X²)`. -/
theorem svTransformOdd_polynomial {P Q : Polynomial ℂ}
    (hPQ : P = Polynomial.X * Q.comp (Polynomial.X ^ 2)) (A : Matrix m n ℂ) :
    svTransformOdd (fun x => P.eval (x : ℂ)) A = A * Polynomial.aeval (Aᴴ * A) Q := by
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  apply Matrix.toEuclideanLin.injective <|
    (Matrix.IsHermitian.eigenvectorBasis hH).toBasis.ext fun i => ?_
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
  congr 1
  change (A * svTransformEven (fun x => if x = 0 then 0 else P.eval (x : ℂ) / x) A) *ᵥ
      ⇑(Matrix.IsHermitian.eigenvectorBasis hH i) =
      (A * Polynomial.aeval (Aᴴ * A) Q) *ᵥ ⇑(Matrix.IsHermitian.eigenvectorBasis hH i)
  have hvec : (Aᴴ * A) *ᵥ ⇑(Matrix.IsHermitian.eigenvectorBasis hH i) =
      (Matrix.IsHermitian.eigenvalues hH i : ℂ) •
        ⇑(Matrix.IsHermitian.eigenvectorBasis hH i) := by
    rw [Matrix.IsHermitian.mulVec_eigenvectorBasis hH i]
    ext k
    simp [Complex.real_smul]
  rw [← mulVec_mulVec, ← mulVec_mulVec, svTransformEven_eigenvectorBasis,
    aeval_mulVec_of_mulVec_eq hvec Q, mulVec_smul, mulVec_smul]
  have hnonneg := eigenvalues_conjTranspose_mul_self_nonneg A i
  by_cases hzero : Matrix.IsHermitian.eigenvalues hH i = 0
  · have hAv : A *ᵥ ⇑(Matrix.IsHermitian.eigenvectorBasis hH i) = 0 := by
      have hsq : ∑ k : m, ‖(A *ᵥ ⇑(Matrix.IsHermitian.eigenvectorBasis hH i)) k‖ ^ 2 = 0 := by
        rw [Matrix.sum_norm_sq_mulVec_eq_re_dotProduct,
          Matrix.IsHermitian.mulVec_eigenvectorBasis hH i, hzero, zero_smul,
          dotProduct_zero, map_zero]
      ext k
      have hk := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hsq k
        (Finset.mem_univ k)
      simpa only [sq_eq_zero_iff, norm_eq_zero, Pi.zero_apply] using hk
    simp [hAv]
  · have hsqrt_ne : Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne hnonneg (Ne.symm hzero))).ne'
    have hsqrt_c : (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt_ne
    have heval : P.eval (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : ℂ) /
        (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : ℂ) =
          Q.eval (Matrix.IsHermitian.eigenvalues hH i : ℂ) := by
      rw [hPQ, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
        Polynomial.eval_X, mul_div_cancel_left₀ _ hsqrt_c, ← Complex.ofReal_pow,
        Real.sq_sqrt hnonneg]
    simp only [hsqrt_ne, ↓reduceIte, heval]

/-- Operator-norm bound for `svTransformEven`: if `‖A‖ ≤ R` and `‖f σ‖ ≤ C` on `[0, R]`, then
`‖svTransformEven f A‖ ≤ C`. -/
theorem l2_opNorm_svTransformEven_le {f : ℝ → ℂ} {A : Matrix m n ℂ} {R C : ℝ}
    (hA : ‖A‖ ≤ R) (hC : 0 ≤ C) (hf : ∀ σ ∈ Set.Icc 0 R, ‖f σ‖ ≤ C) :
    ‖svTransformEven f A‖ ≤ C := by
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := ↑(Matrix.IsHermitian.eigenvectorUnitary hH)
  have hU1 : ‖U‖ ≤ 1 :=
    l2_opNorm_le_one_of_mem_unitaryGroup (Matrix.IsHermitian.eigenvectorUnitary hH).prop
  have hU2 : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hU1
  have hD : ‖diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i)))‖ ≤ C := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC).mpr fun i => hf _ (singularValue_mem_Icc A hA i)
  calc ‖svTransformEven f A‖
      ≤ ‖U * diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i)))‖ *
          ‖Uᴴ‖ :=
          l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖diagonal (fun i => f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i)))‖) *
          ‖Uᴴ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * C) * 1 := by gcongr
    _ = C := by ring

/-- Operator-norm bound for `svTransformOdd`: if `‖A‖ ≤ R`, `f 0 = 0`, and `‖f σ‖ ≤ C` on
`[0, R]`, then `‖svTransformOdd f A‖ ≤ C`. -/
theorem l2_opNorm_svTransformOdd_le {f : ℝ → ℂ} {A : Matrix m n ℂ} {R C : ℝ}
    (hA : ‖A‖ ≤ R) (hC : 0 ≤ C) (_hf0 : f 0 = 0)
    (hf : ∀ σ ∈ Set.Icc 0 R, ‖f σ‖ ≤ C) :
    ‖svTransformOdd f A‖ ≤ C := by
  let hH : Matrix.IsHermitian (Aᴴ * A) := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := ↑(Matrix.IsHermitian.eigenvectorUnitary hH)
  have hU_mul : Uᴴ * U = 1 :=
    Unitary.coe_star_mul_self (Matrix.IsHermitian.eigenvectorUnitary hH)
  have hU_herm : Uᴴ ∈ unitaryGroup n ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem (Matrix.IsHermitian.eigenvectorUnitary hH).prop
  let D : n → ℂ := fun i =>
    let σ := Real.sqrt (Matrix.IsHermitian.eigenvalues hH i)
    if σ = 0 then 0 else f σ / σ
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v)), EuclideanSpace.norm_sq_eq]
  change ∑ k : m, ‖(svTransformOdd f A *ᵥ v.ofLp) k‖ ^ 2 ≤ (C * ‖v‖) ^ 2
  set u : n → ℂ := U *ᵥ (diagonal D *ᵥ (Uᴴ *ᵥ v.ofLp))
  have hodd_u : svTransformOdd f A *ᵥ v.ofLp = A *ᵥ u := by
    simp only [svTransformOdd, svTransformEven, u, D, U, Matrix.mul_assoc, ← mulVec_mulVec]
  have hspec : Uᴴ * (Aᴴ * A) * U =
      diagonal (fun i => (Matrix.IsHermitian.eigenvalues hH i : ℂ)) := by
    conv_lhs =>
      rw [Matrix.IsHermitian.spectral_theorem hH, Unitary.conjStarAlgAut_apply,
        star_eq_conjTranspose]
    change Uᴴ * (U * diagonal (fun i => (Matrix.IsHermitian.eigenvalues hH i : ℂ)) * Uᴴ) * U = _
    simp only [Matrix.mul_assoc]
    rw [hU_mul, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, hU_mul, Matrix.one_mul]
  have hquad : Complex.re (star u ⬝ᵥ ((Aᴴ * A) *ᵥ u)) =
      ∑ i : n, Matrix.IsHermitian.eigenvalues hH i * ‖D i‖ ^ 2 * ‖(Uᴴ *ᵥ v.ofLp) i‖ ^ 2 := by
    set w := diagonal D *ᵥ (Uᴴ *ᵥ v.ofLp)
    have hstar : star (U *ᵥ w) ⬝ᵥ ((Aᴴ * A) *ᵥ (U *ᵥ w)) =
        star w ⬝ᵥ (diagonal (fun i => (Matrix.IsHermitian.eigenvalues hH i : ℂ)) *ᵥ w) := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
      congr 1
      rw [mulVec_mulVec, hspec]
    change Complex.re (star (U *ᵥ w) ⬝ᵥ ((Aᴴ * A) *ᵥ (U *ᵥ w))) = _
    rw [hstar]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, w]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, map_mul]
    have hmul : (starRingEnd ℂ (D i) * starRingEnd ℂ ((Uᴴ *ᵥ v.ofLp) i)) *
        ((Matrix.IsHermitian.eigenvalues hH i : ℂ) * (D i * (Uᴴ *ᵥ v.ofLp) i)) =
        (Matrix.IsHermitian.eigenvalues hH i : ℂ) * (D i * starRingEnd ℂ (D i)) *
          ((Uᴴ *ᵥ v.ofLp) i * starRingEnd ℂ ((Uᴴ *ᵥ v.ofLp) i)) := by ring
    rw [hmul, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    norm_cast
  have hterm : ∀ i : n, Matrix.IsHermitian.eigenvalues hH i * ‖D i‖ ^ 2 ≤ C ^ 2 := fun i => by
    have hnn := eigenvalues_conjTranspose_mul_self_nonneg A i
    by_cases h0 : Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) = 0
    · have he0 : Matrix.IsHermitian.eigenvalues hH i = 0 := by nlinarith [Real.mul_self_sqrt hnn]
      rw [he0, zero_mul]
      exact sq_nonneg C
    · have hD : D i =
          f (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i)) /
            (Real.sqrt (Matrix.IsHermitian.eigenvalues hH i) : ℂ) := by
        simp [D, h0]
      rw [hD, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
        Real.sq_sqrt hnn, mul_div_cancel₀ _ (by
          intro hzero
          exact h0 (by rw [hzero, Real.sqrt_zero]))]
      have hle := hf _ (singularValue_mem_Icc A hA i)
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hparseval : ∑ i : n, ‖(Uᴴ *ᵥ v.ofLp) i‖ ^ 2 = ‖v‖ ^ 2 := by
    have hnorm := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM Uᴴ).mp hU_herm v
    have hsq := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Matrix.toLpLin_apply] using hsq
  rw [hodd_u, Matrix.sum_norm_sq_mulVec_eq_re_dotProduct]
  change Complex.re (star u ⬝ᵥ ((Aᴴ * A) *ᵥ u)) ≤ (C * ‖v‖) ^ 2
  rw [hquad, mul_pow, ← hparseval, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hterm i) (sq_nonneg _)

/-- Operator-norm approximation for `svTransformOdd` with singular-value gap `[γ, R]`:
if `f 0 = g 0` and `‖f σ - g σ‖ ≤ δ` on every nonzero singular value `σ` of `A`, then
`‖svTransformOdd f A - svTransformOdd g A‖ ≤ δ`. -/
theorem l2_opNorm_svTransformOdd_sub_le_of_singular_values {f g : ℝ → ℂ} {A : Matrix m n ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (h0 : f 0 = g 0)
    (hgap : ∀ i : n,
      Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i ≠ 0 →
        ‖f (Real.sqrt (Matrix.IsHermitian.eigenvalues
            (Matrix.isHermitian_conjTranspose_mul_self A) i)) -
          g (Real.sqrt (Matrix.IsHermitian.eigenvalues
            (Matrix.isHermitian_conjTranspose_mul_self A) i))‖ ≤ δ) :
    ‖svTransformOdd f A - svTransformOdd g A‖ ≤ δ := by
  let h : ℝ → ℂ := fun x =>
    if ∃ i : n,
        Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i ≠ 0 ∧
        x = Real.sqrt
          (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i)
      then f x - g x else 0
  have hh0 : h 0 = 0 := by
    by_cases hex : ∃ i : n,
        Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i ≠ 0 ∧
        0 = Real.sqrt
          (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i)
    · simp [h, hex, h0]
    · simp [h, hex]
  have hh_bound : ∀ σ ∈ Set.Icc (0 : ℝ) ‖A‖, ‖h σ‖ ≤ δ := fun σ _ => by
    dsimp [h]
    split_ifs with hex
    · rcases hex with ⟨i, hi, rfl⟩
      exact hgap i hi
    · simpa only [norm_zero] using hδ
  have heq : svTransformOdd (fun x => f x - g x) A = svTransformOdd h A := by
    simp only [svTransformOdd]
    congr 1
    refine svTransformEven_congr A fun i => ?_
    set σ :=
      Real.sqrt (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i)
    by_cases hσ : σ = 0
    · simp [hσ]
    · have hei :
          Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) i ≠ 0 := by
        intro hz
        exact hσ (by simp [σ, hz])
      have hex : ∃ j : n,
          Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) j ≠ 0 ∧
          σ = Real.sqrt
            (Matrix.IsHermitian.eigenvalues (Matrix.isHermitian_conjTranspose_mul_self A) j) :=
        ⟨i, hei, rfl⟩
      simp [h, hex, hσ]
  rw [← svTransformOdd_sub, heq]
  exact l2_opNorm_svTransformOdd_le le_rfl hδ hh0 hh_bound

end SVTransform

/-! ### Two-Projector Jordan–QSP Subspace Engine and Theorem 17 -/

section Theorem17

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma altPhaseSeq_one_sub_action {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {v w : ι → ℂ}
    (hPv : P₀.proj *ᵥ v = v) (hPw : P₁.proj *ᵥ w = w)
    (hUv : U *ᵥ v = w) :
    ∀ {d : ℕ} (Φ : Fin d → ℝ),
      altPhaseSeq U P₀ P₁ Φ *ᵥ v =
        Complex.exp (Complex.I * ∑ j, (Φ j : ℂ)) • (if Even d then v else w)
  | 0, _ => by simp
  | d + 1, Φ => by
      have hU' : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
      have hUw : Uᴴ *ᵥ w = v := by
        rw [← hUv, mulVec_mulVec, hU', one_mulVec]
      have ih := altPhaseSeq_one_sub_action hU P₀ P₁ hPv hPw hUv (Fin.tail Φ)
      rw [altPhaseSeq_succ, ← mulVec_mulVec, ← mulVec_mulVec, ih, mulVec_smul, mulVec_smul,
        Fin.sum_univ_succ, mul_add, Complex.exp_add]
      by_cases hd : Even d
      · have hd1 : ¬Even (d + 1) := by simpa [Nat.even_add_one] using hd
        simp only [hd, ↓reduceIte, hd1, hUv, projPhase_mulVec_of_eq P₁ (Φ 0) hPw, smul_smul]
        rw [mul_comm]
        rfl
      · have hd1 : Even (d + 1) := by simpa [Nat.even_add_one] using hd
        simp only [hd, ↓reduceIte, hd1, hUw, projPhase_mulVec_of_eq P₀ (Φ 0) hPv, smul_smul]
        rw [mul_comm]
        rfl

private lemma altPhaseSeq_zero_action {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {v : ι → ℂ}
    (hPv : P₀.proj *ᵥ v = v) (hPw : P₁.proj *ᵥ (U *ᵥ v) = 0) :
    ∀ {d : ℕ} (Φ : Fin d → ℝ),
      altPhaseSeq U P₀ P₁ Φ *ᵥ v =
        Complex.exp (-Complex.I *
          ∑ j : Fin d, ((-1 : ℝ) ^ ((j : ℕ) + (d + 1)) * Φ j : ℂ)) •
            (if Even d then v else U *ᵥ v)
  | 0, _ => by simp
  | d + 1, Φ => by
      have hU' : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
      have ih := altPhaseSeq_zero_action hU P₀ P₁ hPv hPw (Fin.tail Φ)
      rw [altPhaseSeq_succ, ← mulVec_mulVec, ← mulVec_mulVec, ih, mulVec_smul, mulVec_smul,
        Fin.sum_univ_succ]
      have hsum : (∑ j : Fin d, (-1 : ℂ) ^ ((j.succ : ℕ) + (d + 1 + 1)) * (Φ j.succ : ℂ)) =
          ∑ j : Fin d, (-1 : ℂ) ^ ((j : ℕ) + (d + 1)) * (Fin.tail Φ j : ℂ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, Fin.tail]
        rw [show (j : ℕ) + 1 + (d + 1 + 1) = ((j : ℕ) + (d + 1)) + 2 by omega, pow_add]
        norm_num
      by_cases hd : Even d
      · have hd1 : ¬Even (d + 1) := by simpa [Nat.even_add_one] using hd
        simp only [hd, ↓reduceIte, hd1, projPhase_mulVec_of_zero P₁ (Φ 0) hPw, smul_smul]
        congr 2
        have hpar : ((-1 : ℂ) ^ (0 + (d + 1 + 1))) = 1 := by
          obtain ⟨m, rfl⟩ := hd
          rw [show 0 + (m + m + 1 + 1) = 2 * (m + 1) by omega, pow_mul]
          norm_num
        rw [← Complex.exp_add]
        congr 1
        rw [Fin.val_zero]
        push_cast
        rw [hpar, hsum]
        ring
      · have hd1 : Even (d + 1) := by simpa [Nat.even_add_one] using hd
        have hUinv : Uᴴ *ᵥ (U *ᵥ v) = v := by rw [mulVec_mulVec, hU', one_mulVec]
        simp only [hd, ↓reduceIte, hd1, hUinv, projPhase_mulVec_of_eq P₀ (Φ 0) hPv, smul_smul]
        congr 2
        have hpar : ((-1 : ℂ) ^ (0 + (d + 1 + 1))) = -1 := by
          obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hd
          rw [show 0 + (d + 1 + 1) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
          norm_num
        rw [← Complex.exp_add]
        congr 1
        rw [Fin.val_zero]
        push_cast
        rw [hpar, hsum]
        ring

private lemma sum_bool_mul_sum_smul {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (E R Q : Matrix Bool Bool ℂ) (b : Bool) (F : Bool → V) :
    ∑ c : Bool, Q c b • (∑ c' : Bool, R c' c • (∑ a : Bool, E a c' • F a)) =
      ∑ a : Bool, (E * R * Q) a b • F a := by
  simp only [Fintype.sum_bool, Matrix.mul_apply, smul_add, smul_smul]
  module

private lemma altPhaseSeq_twoD_action {U : Matrix ι ι ℂ} (P₀ P₁ : OrthogonalProj ι)
    {σ : ℝ} (v0 v1 w0 w1 : ι → ℂ)
    (hP0 : P₀.proj *ᵥ v0 = v0) (hP1 : P₀.proj *ᵥ v1 = 0)
    (hPt0 : P₁.proj *ᵥ w0 = w0) (hPt1 : P₁.proj *ᵥ w1 = 0)
    (hUv0 : U *ᵥ v0 = (σ : ℂ) • w0 + (Real.sqrt (1 - σ ^ 2) : ℂ) • w1)
    (hUv1 : U *ᵥ v1 = (Real.sqrt (1 - σ ^ 2) : ℂ) • w0 - (σ : ℂ) • w1)
    (hUhw0 : Uᴴ *ᵥ w0 = (σ : ℂ) • v0 + (Real.sqrt (1 - σ ^ 2) : ℂ) • v1)
    (hUhw1 : Uᴴ *ᵥ w1 = (Real.sqrt (1 - σ ^ 2) : ℂ) • v0 - (σ : ℂ) • v1) :
    ∀ {d : ℕ} (Φ : Fin d → ℝ) (b : Bool),
      altPhaseSeq U P₀ P₁ Φ *ᵥ (if b then v1 else v0) =
        ∑ a : Bool, qspReflect Φ σ a b •
          (if Even d then (if a then v1 else v0) else (if a then w1 else w0))
  | 0, _, b => by cases b <;> simp
  | d + 1, Φ, b => by
      have ih := altPhaseSeq_twoD_action P₀ P₁ v0 v1 w0 w1 hP0 hP1 hPt0 hPt1 hUv0 hUv1 hUhw0
        hUhw1 (Fin.tail Φ) b
      have hU_frame : ∀ c : Bool,
          U *ᵥ (if c then v1 else v0) = ∑ a : Bool, qspR σ a c • (if a then w1 else w0) := by
        intro c
        cases c <;> simp [qspR_apply, hUv0, hUv1, sub_eq_add_neg, neg_smul] <;> abel
      have hUh_frame : ∀ c : Bool,
          Uᴴ *ᵥ (if c then w1 else w0) = ∑ a : Bool, qspR σ a c • (if a then v1 else v0) := by
        intro c
        cases c <;> simp [qspR_apply, hUhw0, hUhw1, sub_eq_add_neg, neg_smul] <;> abel
      have hPZ_R : ∀ c : Bool,
          projPhase P₀ (Φ 0) *ᵥ (if c then v1 else v0) =
            ∑ a : Bool, expIZ (Φ 0) a c • (if a then v1 else v0) := by
        intro c
        cases c
        · simp [expIZ_apply, projPhase_mulVec_of_eq P₀ (Φ 0) hP0]
        · simp [expIZ_apply, projPhase_mulVec_of_zero P₀ (Φ 0) hP1]
      have hPZ_L : ∀ c : Bool,
          projPhase P₁ (Φ 0) *ᵥ (if c then w1 else w0) =
            ∑ a : Bool, expIZ (Φ 0) a c • (if a then w1 else w0) := by
        intro c
        cases c
        · simp [expIZ_apply, projPhase_mulVec_of_eq P₁ (Φ 0) hPt0]
        · simp [expIZ_apply, projPhase_mulVec_of_zero P₁ (Φ 0) hPt1]
      rw [altPhaseSeq_succ, ← mulVec_mulVec, ← mulVec_mulVec, ih, qspReflect_succ]
      by_cases hd : Even d
      · have hd1 : ¬Even (d + 1) := by simpa [Nat.even_add_one] using hd
        simp only [hd, ↓reduceIte, hd1, mulVec_sum, mulVec_smul, hU_frame, hPZ_L]
        exact sum_bool_mul_sum_smul (expIZ (Φ 0)) (qspR σ) (qspReflect (Fin.tail Φ) σ) b
          (fun a => if a then w1 else w0)
      · have hd1 : Even (d + 1) := by simpa [Nat.even_add_one] using hd
        simp only [hd, ↓reduceIte, hd1, mulVec_sum, mulVec_smul, hUh_frame, hPZ_R]
        exact sum_bool_mul_sum_smul (expIZ (Φ 0)) (qspR σ) (qspReflect (Fin.tail Φ) σ) b
          (fun a => if a then v1 else v0)

private lemma twoD_jordan_frames_of_eigenvector {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {v : ι → ℂ}
    (_hv_norm : ∑ i : ι, ‖v i‖ ^ 2 = 1) (hPv : P₀.proj *ᵥ v = v)
    (hHv : ((P₁.proj * U * P₀.proj)ᴴ * (P₁.proj * U * P₀.proj)) *ᵥ v =
      ((σ ^ 2 : ℝ) : ℂ) • v) :
    let w0 := ((σ⁻¹ : ℝ) : ℂ) • (P₁.proj *ᵥ (U *ᵥ v))
    let w1 := (((Real.sqrt (1 - σ ^ 2))⁻¹ : ℝ) : ℂ) • ((1 - P₁.proj) *ᵥ (U *ᵥ v))
    let v1 := (((Real.sqrt (1 - σ ^ 2))⁻¹ : ℝ) : ℂ) • ((1 - P₀.proj) *ᵥ (Uᴴ *ᵥ w0))
    P₀.proj *ᵥ v1 = 0 ∧ P₁.proj *ᵥ w0 = w0 ∧ P₁.proj *ᵥ w1 = 0 ∧
      U *ᵥ v = (σ : ℂ) • w0 + (Real.sqrt (1 - σ ^ 2) : ℂ) • w1 ∧
      U *ᵥ v1 = (Real.sqrt (1 - σ ^ 2) : ℂ) • w0 - (σ : ℂ) • w1 ∧
      Uᴴ *ᵥ w0 = (σ : ℂ) • v + (Real.sqrt (1 - σ ^ 2) : ℂ) • v1 ∧
      Uᴴ *ᵥ w1 = (Real.sqrt (1 - σ ^ 2) : ℂ) • v - (σ : ℂ) • v1 := by
  intro w0 w1 v1
  have h1s : 0 < 1 - σ ^ 2 := by nlinarith
  have hs_ne : (Real.sqrt (1 - σ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1s).ne'
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ0.ne'
  have hUUh : U * Uᴴ = 1 := (mem_unitaryGroup_iff.mp hU)
  have hUhU : Uᴴ * U = 1 := (mem_unitaryGroup_iff'.mp hU)
  have hPv1 : P₀.proj *ᵥ v1 = 0 := by
    simp only [v1, mulVec_smul, P₀.mulVec_comp_mulVec_eq_zero, smul_zero]
  have hPtw0 : P₁.proj *ᵥ w0 = w0 := by
    simp only [w0, mulVec_smul, P₁.mulVec_idem]
  have hPtw1 : P₁.proj *ᵥ w1 = 0 := by
    simp only [w1, mulVec_smul, P₁.mulVec_comp_mulVec_eq_zero, smul_zero]
  have hUv : U *ᵥ v = (σ : ℂ) • w0 + (Real.sqrt (1 - σ ^ 2) : ℂ) • w1 := by
    have hsplit : U *ᵥ v = P₁.proj *ᵥ (U *ᵥ v) + (1 - P₁.proj) *ᵥ (U *ᵥ v) := by
      rw [← add_mulVec, add_sub_cancel, one_mulVec]
    rw [hsplit]
    dsimp [w0, w1]
    simp only [smul_smul, mul_inv_cancel₀ hσ0.ne',
      mul_inv_cancel₀ (Real.sqrt_pos.mpr h1s).ne', one_smul]
  have hPUhw0 : P₀.proj *ᵥ (Uᴴ *ᵥ w0) = (σ : ℂ) • v := by
    have hH_expand : P₀.proj * Uᴴ * P₁.proj * U * P₀.proj =
        (P₁.proj * U * P₀.proj)ᴴ * (P₁.proj * U * P₀.proj) := by
      rw [conjTranspose_mul, conjTranspose_mul, P₀.hermitian.eq, P₁.hermitian.eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₁.proj P₁.proj, P₁.idem]
    have hmul : P₀.proj *ᵥ (Uᴴ *ᵥ (P₁.proj *ᵥ (U *ᵥ v))) = ((σ ^ 2 : ℝ) : ℂ) • v := by
      rw [← hPv, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hPv,
        hH_expand, hHv]
    dsimp [w0]
    rw [mulVec_smul, mulVec_smul, hmul]
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    field_simp [hσ0.ne']
  have hUhw0 : Uᴴ *ᵥ w0 = (σ : ℂ) • v + (Real.sqrt (1 - σ ^ 2) : ℂ) • v1 := by
    have hsplit : Uᴴ *ᵥ w0 = P₀.proj *ᵥ (Uᴴ *ᵥ w0) + (1 - P₀.proj) *ᵥ (Uᴴ *ᵥ w0) := by
      rw [← add_mulVec, add_sub_cancel, one_mulVec]
    rw [hsplit, hPUhw0]
    congr 1
    dsimp [v1]
    simp only [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr h1s).ne', one_smul]
  have hsq : (Real.sqrt (1 - σ ^ 2) : ℂ) ^ 2 = 1 - (σ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1s.le]; push_cast; ring
  have hUv1 : U *ᵥ v1 = (Real.sqrt (1 - σ ^ 2) : ℂ) • w0 - (σ : ℂ) • w1 := by
    have hw0_eq : U *ᵥ (Uᴴ *ᵥ w0) = w0 := by rw [mulVec_mulVec, hUUh, one_mulVec]
    rw [hUhw0, mulVec_add, mulVec_smul (b := (σ : ℂ)),
      mulVec_smul (b := (Real.sqrt (1 - σ ^ 2) : ℂ)), hUv] at hw0_eq
    have hscaled : (Real.sqrt (1 - σ ^ 2) : ℂ) • (U *ᵥ v1) =
        (Real.sqrt (1 - σ ^ 2) : ℂ) •
          ((Real.sqrt (1 - σ ^ 2) : ℂ) • w0 - (σ : ℂ) • w1) := by
      ext i
      have hi := congrFun hw0_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc (Real.sqrt (1 - σ ^ 2) : ℂ) * (U *ᵥ v1) i
          = w0 i - (σ : ℂ) * ((σ : ℂ) * w0 i + (Real.sqrt (1 - σ ^ 2) : ℂ) * w1 i) := by
              linear_combination hi
        _ = (Real.sqrt (1 - σ ^ 2) : ℂ) *
              ((Real.sqrt (1 - σ ^ 2) : ℂ) * w0 i - (σ : ℂ) * w1 i) := by
              linear_combination -w0 i * hsq
    exact smul_right_injective (ι → ℂ) hs_ne hscaled
  have hUhw1 : Uᴴ *ᵥ w1 = (Real.sqrt (1 - σ ^ 2) : ℂ) • v - (σ : ℂ) • v1 := by
    have hv_eq : Uᴴ *ᵥ (U *ᵥ v) = v := by rw [mulVec_mulVec, hUhU, one_mulVec]
    rw [hUv, mulVec_add, mulVec_smul (b := (σ : ℂ)),
      mulVec_smul (b := (Real.sqrt (1 - σ ^ 2) : ℂ)), hUhw0] at hv_eq
    have hscaled : (Real.sqrt (1 - σ ^ 2) : ℂ) • (Uᴴ *ᵥ w1) =
        (Real.sqrt (1 - σ ^ 2) : ℂ) •
          ((Real.sqrt (1 - σ ^ 2) : ℂ) • v - (σ : ℂ) • v1) := by
      ext i
      have hi := congrFun hv_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      calc (Real.sqrt (1 - σ ^ 2) : ℂ) * (Uᴴ *ᵥ w1) i
          = v i - (σ : ℂ) * ((σ : ℂ) * v i + (Real.sqrt (1 - σ ^ 2) : ℂ) * v1 i) := by
              linear_combination hi
        _ = (Real.sqrt (1 - σ ^ 2) : ℂ) *
              ((Real.sqrt (1 - σ ^ 2) : ℂ) * v i - (σ : ℂ) * v1 i) := by
              linear_combination -v i * hsq
    exact smul_right_injective (ι → ℂ) hs_ne hscaled
  exact ⟨hPv1, hPtw0, hPtw1, hUv, hUv1, hUhw0, hUhw1⟩

private lemma proj_altPhaseSeq_on_pos_eigenvector {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (P : Polynomial ℂ)
    (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ))
    {v : ι → ℂ} (hv_norm : ∑ k : ι, ‖v k‖ ^ 2 = 1) (hPv : P₀.proj *ᵥ v = v)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hHv : ((P₁.proj * U * P₀.proj)ᴴ * (P₁.proj * U * P₀.proj)) *ᵥ v =
      ((σ ^ 2 : ℝ) : ℂ) • v)
    (hAv_norm : ∑ k : ι, ‖(P₁.proj *ᵥ (U *ᵥ v)) k‖ ^ 2 = σ ^ 2) :
    let A := P₁.proj * U * P₀.proj
    (¬Even d → (P₁.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj) *ᵥ v =
      svTransformOdd (fun x => P.eval (x : ℂ)) A *ᵥ v) ∧
    (Even d → (P₀.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj) *ᵥ v =
      (P₀.proj * svTransformEven (fun x => P.eval (x : ℂ)) A * P₀.proj) *ᵥ v) := by
  intro A
  have hσ_Icc : σ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hσ1⟩
  rcases eq_or_lt_of_le hσ0 with hσ_eq0 | hσ_pos
  · have hPt0 : P₁.proj *ᵥ (U *ᵥ v) = 0 := by
      have hsum0 : ∑ k : ι, ‖(P₁.proj *ᵥ (U *ᵥ v)) k‖ ^ 2 = 0 := by
        rw [hAv_norm, ← hσ_eq0]; norm_num
      ext k
      have hk := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hsum0 k
        (Finset.mem_univ k)
      simpa only [sq_eq_zero_iff, norm_eq_zero, Pi.zero_apply] using hk
    have hact := altPhaseSeq_zero_action hU P₀ P₁ hPv hPt0 Φ
    constructor
    · intro hodd
      rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, hact]
      simp only [hodd, ↓reduceIte, mulVec_smul, hPt0, smul_zero,
        svTransformOdd_mulVec (fun x => P.eval (x : ℂ)) A hσ0 hHv, hσ_eq0.symm]
    · intro hev
      have hP0 := hΦ 0 ⟨by norm_num, by norm_num⟩
      rw [qspReflect_boundary_zero_of_even hev Φ] at hP0
      simp only [Complex.ofReal_zero] at hP0
      have hev_sign : ∀ j : Fin d,
          ((-1 : ℂ) ^ ((j : ℕ) + (d + 1))) = ((-1 : ℂ) ^ ((j : ℕ) + 1)) := by
        intro j
        obtain ⟨m, rfl⟩ := hev
        rw [show (j : ℕ) + (m + m + 1) = ((j : ℕ) + 1) + 2 * m by omega, pow_add]
        norm_num
      have hphase_eq : Complex.exp (-Complex.I *
          ∑ j : Fin d, ((-1 : ℝ) ^ ((j : ℕ) + (d + 1)) * Φ j : ℂ)) = P.eval 0 := by
        rw [← hP0]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [hev_sign j]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, hact]
      simp only [hev, ↓reduceIte]
      rw [hphase_eq, mulVec_smul, hPv, ← mulVec_mulVec, ← mulVec_mulVec, hPv,
        svTransformEven_mulVec (fun x => P.eval (x : ℂ)) A hσ0 hHv,
        ← hσ_eq0, Complex.ofReal_zero, mulVec_smul, hPv]
  · rcases eq_or_lt_of_le hσ1 with hσ_eq1 | hσ_lt1
    · have hcomp0 : (1 - P₁.proj) *ᵥ (U *ᵥ v) = 0 := by
        have hU_norm : ∑ k : ι, ‖(U *ᵥ v) k‖ ^ 2 = 1 := by
          have h1 := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
            (WithLp.toLp 2 v)
          have hsq := congrArg (· ^ 2) h1
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
          simpa [Matrix.toLpLin_apply, hv_norm] using hsq
        have hPt1 : ∑ k : ι, ‖(P₁.proj *ᵥ (U *ᵥ v)) k‖ ^ 2 = 1 := by
          rw [hAv_norm, hσ_eq1, one_pow]
        have hdiff : ∑ k : ι, ‖((1 - P₁.proj) *ᵥ (U *ᵥ v)) k‖ ^ 2 = 0 := by
          have h1 := P₁.comp.sum_norm_sq_mulVec_eq_re (U *ᵥ v)
          simp only [OrthogonalProj.comp_proj] at h1
          rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re,
            show (star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)).re = RCLike.re (star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)) from rfl,
            Matrix.re_star_dotProduct_self, ← P₁.sum_norm_sq_mulVec_eq_re] at h1
          have hpos : 0 ≤ ∑ k : ι, ‖(U *ᵥ v - P₁.proj *ᵥ (U *ᵥ v)) k‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [sub_mulVec, one_mulVec]
          linarith
        ext k
        have hk := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hdiff k
          (Finset.mem_univ k)
        simpa only [sq_eq_zero_iff, norm_eq_zero, Pi.zero_apply] using hk
      have hPtw : P₁.proj *ᵥ (U *ᵥ v) = U *ᵥ v := by
        have h1 := sub_mulVec (1 : Matrix ι ι ℂ) P₁.proj (U *ᵥ v)
        rw [hcomp0, one_mulVec] at h1
        exact (sub_eq_zero.mp h1.symm).symm
      have hact := altPhaseSeq_one_sub_action hU P₀ P₁ hPv hPtw rfl Φ
      have hP1 := hΦ 1 ⟨by norm_num, by norm_num⟩
      rw [qspReflect_boundary_pm_one Φ (Or.inl rfl)] at hP1
      simp only [Complex.ofReal_one, one_pow, one_mul] at hP1
      constructor
      · intro hodd
        rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, hact]
        simp only [hodd, ↓reduceIte]
        rw [mulVec_smul, hPtw,
          svTransformOdd_mulVec (fun x => P.eval (x : ℂ)) A hσ0 hHv]
        simp only [hσ_eq1, one_ne_zero, ↓reduceIte, Complex.ofReal_one, div_one, hP1]
        simp only [A]
        rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, hPtw]
      · intro hev
        rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, hact]
        simp only [hev, ↓reduceIte]
        rw [mulVec_smul, hPv, ← mulVec_mulVec, ← mulVec_mulVec, hPv,
          svTransformEven_mulVec (fun x => P.eval (x : ℂ)) A hσ0 hHv,
          hσ_eq1, Complex.ofReal_one, hP1, mulVec_smul, hPv]
    · obtain ⟨hPv1, hPtw0, hPtw1, hUv, hUv1, hUhw0, hUhw1⟩ :=
        twoD_jordan_frames_of_eigenvector hU P₀ P₁ hσ_pos hσ_lt1 hv_norm hPv hHv
      set w0 := ((σ⁻¹ : ℝ) : ℂ) • (P₁.proj *ᵥ (U *ᵥ v))
      set w1 := (((Real.sqrt (1 - σ ^ 2))⁻¹ : ℝ) : ℂ) • ((1 - P₁.proj) *ᵥ (U *ᵥ v))
      set v1 := (((Real.sqrt (1 - σ ^ 2))⁻¹ : ℝ) : ℂ) • ((1 - P₀.proj) *ᵥ (Uᴴ *ᵥ w0))
      have hact := altPhaseSeq_twoD_action P₀ P₁ v v1 w0 w1 hPv hPv1 hPtw0 hPtw1
        hUv hUv1 hUhw0 hUhw1 Φ false
      simp only [Bool.false_eq_true, ↓reduceIte] at hact
      have hPσ := hΦ σ hσ_Icc
      constructor
      · intro hodd
        rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, hact]
        simp only [hodd, ↓reduceIte]
        rw [mulVec_sum, Fintype.sum_bool, mulVec_smul, mulVec_smul]
        simp only [Bool.false_eq_true, ↓reduceIte, hPtw0, hPtw1, smul_zero, zero_add, hPσ,
          svTransformOdd_mulVec (fun x => P.eval (x : ℂ)) A hσ0 hHv, hσ_pos.ne']
        have hAw0 : (σ⁻¹ : ℂ) • (A *ᵥ v) = w0 := by
          simp only [A, w0, Complex.ofReal_inv]
          rw [← mulVec_mulVec, ← mulVec_mulVec, hPv]
        rw [div_eq_mul_inv, ← smul_smul, hAw0]
      · intro hev
        rw [← mulVec_mulVec, ← mulVec_mulVec, hPv, hact]
        simp only [hev, ↓reduceIte]
        rw [mulVec_sum, Fintype.sum_bool, mulVec_smul, mulVec_smul]
        simp only [Bool.false_eq_true, ↓reduceIte, hPv1, smul_zero, zero_add, hPσ,
          ← mulVec_mulVec, svTransformEven_mulVec (fun x => P.eval (x : ℂ)) A hσ0 hHv,
          mulVec_smul, hPv]

private lemma sum_norm_sq_proj_mul_le {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) (v : ι → ℂ) :
    ∑ k : ι, ‖((P₁.proj * U * P₀.proj) *ᵥ v) k‖ ^ 2 ≤ ∑ k : ι, ‖(P₀.proj *ᵥ v) k‖ ^ 2 := by
  have h1 := Matrix.l2_opNorm_mulVec P₁.proj (WithLp.toLp 2 (U *ᵥ (P₀.proj *ᵥ v)))
  have hU_vec : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U) (WithLp.toLp 2 (P₀.proj *ᵥ v))‖ =
      ‖WithLp.toLp 2 (P₀.proj *ᵥ v)‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU _
  have hU_eq : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U) (WithLp.toLp 2 (P₀.proj *ᵥ v)) =
      WithLp.toLp 2 (U *ᵥ (P₀.proj *ᵥ v)) := rfl
  rw [hU_eq] at hU_vec
  have htot : ‖WithLp.toLp 2 (P₁.proj *ᵥ (U *ᵥ (P₀.proj *ᵥ v)))‖ ≤
      ‖WithLp.toLp 2 (P₀.proj *ᵥ v)‖ :=
    h1.trans ((mul_le_mul_of_nonneg_right P₁.l2_opNorm_le_one (norm_nonneg _)).trans_eq
      (by rw [one_mul, hU_vec]))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htot 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa only [← mulVec_mulVec] using hsq

private lemma proj_altPhaseSeq_core {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    let A := P₁.proj * U * P₀.proj
    (¬Even d → P₁.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj =
      svTransformOdd (fun x => P.eval (x : ℂ)) A) ∧
    (Even d → P₀.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj =
      P₀.proj * svTransformEven (fun x => P.eval (x : ℂ)) A * P₀.proj) := by
  intro A
  set H := Aᴴ * A
  set S := H + P₀.proj
  have hH_herm : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hS_herm : S.IsHermitian := hH_herm.add P₀.hermitian
  have hPS : P₀.proj * S = S := by
    have hPA : P₀.proj * H = H := by
      dsimp [H, A]
      rw [conjTranspose_mul, conjTranspose_mul, P₀.hermitian.eq]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P₀.proj P₀.proj, P₀.idem]
    simp only [S, Matrix.mul_add, hPA, P₀.idem]
  have hbasis_act : ∀ i : ι,
      let v : ι → ℂ := ⇑(hS_herm.eigenvectorBasis i)
      (¬Even d → (P₁.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj) *ᵥ v =
        svTransformOdd (fun x => P.eval (x : ℂ)) A *ᵥ v) ∧
      (Even d → (P₀.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj) *ᵥ v =
        (P₀.proj * svTransformEven (fun x => P.eval (x : ℂ)) A * P₀.proj) *ᵥ v) := by
    intro i v
    set μ := hS_herm.eigenvalues i
    have hv_norm : ∑ k : ι, ‖v k‖ ^ 2 = 1 := by
      have h1 := hS_herm.eigenvectorBasis.orthonormal.1 i
      rw [← sq_eq_one_iff.mpr (Or.inl h1), EuclideanSpace.norm_sq_eq]
    have hSv : S *ᵥ v = (μ : ℂ) • v := hS_herm.mulVec_eigenvectorBasis i
    have hquad_S : μ = Complex.re (star v ⬝ᵥ (H *ᵥ v)) + ∑ k : ι, ‖(P₀.proj *ᵥ v) k‖ ^ 2 := by
      have h1 := hS_herm.eigenvalues_eq i
      change μ = Complex.re (star v ⬝ᵥ ((H + P₀.proj) *ᵥ v)) at h1
      rw [h1, add_mulVec, dotProduct_add, Complex.add_re, P₀.sum_norm_sq_mulVec_eq_re]
    have hH_le_P : Complex.re (star v ⬝ᵥ (H *ᵥ v)) ≤ ∑ k : ι, ‖(P₀.proj *ᵥ v) k‖ ^ 2 := by
      rw [show (star v ⬝ᵥ (H *ᵥ v)).re = RCLike.re (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)) from rfl,
        ← Matrix.sum_norm_sq_mulVec_eq_re_dotProduct A v]
      exact sum_norm_sq_proj_mul_le hU P₀ P₁ v
    have hH_nn : 0 ≤ Complex.re (star v ⬝ᵥ (H *ᵥ v)) := by
      rw [show (star v ⬝ᵥ (H *ᵥ v)).re = RCLike.re (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)) from rfl,
        ← Matrix.sum_norm_sq_mulVec_eq_re_dotProduct A v]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP_nn : 0 ≤ ∑ k : ι, ‖(P₀.proj *ᵥ v) k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hμ0 : μ = 0
    · have hP0 : P₀.proj *ᵥ v = 0 := by
        have hsum0 : ∑ k : ι, ‖(P₀.proj *ᵥ v) k‖ ^ 2 = 0 := by linarith
        ext k
        have hk := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _) |>.mp hsum0 k
          (Finset.mem_univ k)
        simpa only [sq_eq_zero_iff, norm_eq_zero, Pi.zero_apply] using hk
      have hHv0 : H *ᵥ v = 0 := by
        calc H *ᵥ v = (S - P₀.proj) *ᵥ v := by simp only [S, add_sub_cancel_right]
          _ = S *ᵥ v - P₀.proj *ᵥ v := sub_mulVec _ _ _
          _ = 0 := by rw [hSv, hμ0, Complex.ofReal_zero, zero_smul, hP0, sub_self]
      have hodd0 : svTransformOdd (fun x => P.eval (x : ℂ)) A *ᵥ v = 0 := by
        rw [svTransformOdd_mulVec (fun x => P.eval (x : ℂ)) A le_rfl (by simpa using hHv0)]
        simp
      constructor <;> intro _
      · simp [← mulVec_mulVec, hP0, hodd0]
      · simp [← mulVec_mulVec, hP0]
    · have hPv : P₀.proj *ᵥ v = v := by
        have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
        have h1 : (μ : ℂ) • (P₀.proj *ᵥ v) = (μ : ℂ) • v := by
          calc (μ : ℂ) • (P₀.proj *ᵥ v) = P₀.proj *ᵥ ((μ : ℂ) • v) := (mulVec_smul _ _ _).symm
            _ = P₀.proj *ᵥ (S *ᵥ v) := by rw [hSv]
            _ = (P₀.proj * S) *ᵥ v := mulVec_mulVec _ _ _
            _ = S *ᵥ v := by rw [hPS]
            _ = (μ : ℂ) • v := hSv
        exact smul_right_injective (ι → ℂ) hμc h1
      have hμ_ge : 1 ≤ μ := by
        have hsum1 : ∑ k : ι, ‖(P₀.proj *ᵥ v) k‖ ^ 2 = 1 := by rw [hPv, hv_norm]
        linarith
      have hμ_le : μ ≤ 2 := by
        have hsum1 : ∑ k : ι, ‖(P₀.proj *ᵥ v) k‖ ^ 2 = 1 := by rw [hPv, hv_norm]
        linarith
      set σ := Real.sqrt (μ - 1)
      have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
      have hσ1 : σ ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hσ_sq : σ ^ 2 = μ - 1 := Real.sq_sqrt (by linarith)
      have hHv : H *ᵥ v = ((σ ^ 2 : ℝ) : ℂ) • v := by
        calc H *ᵥ v = (S - P₀.proj) *ᵥ v := by simp [S]
          _ = (μ : ℂ) • v - v := by rw [sub_mulVec, hSv, hPv]
          _ = ((μ - 1 : ℝ) : ℂ) • v := by
              ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
          _ = ((σ ^ 2 : ℝ) : ℂ) • v := by rw [hσ_sq]
      have hAv_norm : ∑ k : ι, ‖(P₁.proj *ᵥ (U *ᵥ v)) k‖ ^ 2 = σ ^ 2 := by
        have h1 : A *ᵥ v = P₁.proj *ᵥ (U *ᵥ v) := by
          simp only [A]
          rw [← mulVec_mulVec, ← mulVec_mulVec, hPv]
        rw [← h1, Matrix.sum_norm_sq_mulVec_eq_re_dotProduct A v, hHv]
        change Complex.re (star v ⬝ᵥ (((σ ^ 2 : ℝ) : ℂ) • v)) = σ ^ 2
        rw [dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, show (star v ⬝ᵥ v).re = RCLike.re (star v ⬝ᵥ v) from rfl,
          Matrix.re_star_dotProduct_self, hv_norm, mul_one]
      exact proj_altPhaseSeq_on_pos_eigenvector hU P₀ P₁ P Φ hΦ hv_norm hPv hσ0 hσ1 hHv
        hAv_norm
  constructor <;> intro hpar
  · apply Matrix.toEuclideanLin.injective <| hS_herm.eigenvectorBasis.toBasis.ext fun i => ?_
    simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
    congr 1
    exact (hbasis_act i).1 hpar
  · apply Matrix.toEuclideanLin.injective <| hS_herm.eigenvectorBasis.toBasis.ext fun i => ?_
    simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
    congr 1
    exact (hbasis_act i).2 hpar

/-- **Odd QSVT from reflection QSP phases** ([GilyenSuLowWiebe2019], Theorem 17, Eq. (32),
pp. 18–19): if `d` is odd and `Φ : Fin d → ℝ` realizes `P` via `qspReflect`, then
`Πtilde * U_Φ * Π = P^{(SV)}(Πtilde U Π)`. -/
theorem proj_altPhaseSeq_odd_of_qspReflect {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (hd : Odd d) (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    P₁.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj =
      svTransformOdd (fun x => P.eval (x : ℂ)) (P₁.proj * U * P₀.proj) :=
  (proj_altPhaseSeq_core hU P₀ P₁ P Φ hΦ).1 (Nat.not_even_iff_odd.mpr hd)

/-- **Even QSVT from reflection QSP phases** ([GilyenSuLowWiebe2019], Theorem 17, Eq. (32),
pp. 18–19): if `d` is even and `Φ : Fin d → ℝ` realizes `P` via `qspReflect`, then
`Π * U_Φ * Π = Π * P^{(SV)}(Πtilde U Π) * Π` (matching `∑_{i=1}^d P(σ_i) |ψ_i⟩⟨ψ_i|` on
`Im(Π)` and zero on `ker(Π)`). -/
theorem proj_altPhaseSeq_even_of_qspReflect {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (hd : Even d) (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    P₀.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj =
      P₀.proj * svTransformEven (fun x => P.eval (x : ℂ)) (P₁.proj * U * P₀.proj) * P₀.proj :=
  (proj_altPhaseSeq_core hU P₀ P₁ P Φ hΦ).2 hd

/-- **Quantum Singular Value Transformation, odd degree** ([GilyenSuLowWiebe2019], Theorem 17,
Eq. (32), pp. 18–19): every Corollary 8 odd complex polynomial `P` admits `Φ : Fin d → ℝ` such
that `Πtilde * U_Φ * Π = P^{(SV)}(Πtilde U Π)`. -/
theorem exists_altPhaseSeq_odd {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (hd1 : 1 ≤ d) (hd : Odd d) (P : Polynomial ℂ)
    (hP_deg : P.natDegree ≤ d) (hP_par : HasParity P d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖) :
    ∃ Φ : Fin d → ℝ,
      P₁.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj =
        svTransformOdd (fun x => P.eval (x : ℂ)) (P₁.proj * U * P₀.proj) := by
  have hP_imag : Even d → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖ :=
    fun hev => absurd hev (Nat.not_even_iff_odd.mpr hd)
  obtain ⟨Φ, hΦ, _, _⟩ := exists_qspReflect_of_P hd1 P hP_deg hP_par hP_le hP_ge hP_imag
  exact ⟨Φ, proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₁ hd P Φ hΦ⟩

/-- **Quantum Singular Value Transformation, even degree** ([GilyenSuLowWiebe2019], Theorem 17,
Eq. (32), pp. 18–19): every Corollary 8 even complex polynomial `P` admits `Φ : Fin d → ℝ` such
that `Π * U_Φ * Π = Π * P^{(SV)}(Πtilde U Π) * Π`. -/
theorem exists_altPhaseSeq_even {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (hd1 : 1 ≤ d) (hd : Even d) (P : Polynomial ℂ)
    (hP_deg : P.natDegree ≤ d) (hP_par : HasParity P d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖) :
    ∃ Φ : Fin d → ℝ,
      P₀.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj =
        P₀.proj * svTransformEven (fun x => P.eval (x : ℂ))
          (P₁.proj * U * P₀.proj) * P₀.proj := by
  obtain ⟨Φ, hΦ, _, _⟩ := exists_qspReflect_of_P hd1 P hP_deg hP_par hP_le hP_ge (fun _ => hP_imag)
  exact ⟨Φ, proj_altPhaseSeq_even_of_qspReflect hU P₀ P₁ hd P Φ hΦ⟩

/-! ### Real-Polynomial QSVT (Corollary 18) -/

/-- Single-qubit Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]` on `Bool`. -/
@[expose] noncomputable def hadamardBool : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • of fun a b => if a && b then (-1 : ℂ) else 1

@[simp]
theorem hadamardBool_apply (a b : Bool) :
    hadamardBool a b = (Real.sqrt 2 : ℂ)⁻¹ * if a && b then (-1 : ℂ) else 1 :=
  rfl

theorem hadamardBool_mem_unitaryGroup : hadamardBool ∈ unitaryGroup Bool ℂ := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    norm_num
  rw [mem_unitaryGroup_iff]
  change hadamardBool * hadamardBoolᴴ = 1
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, hadamardBool_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, Bool.false_and,
      Bool.true_and, ↓reduceIte, Complex.star_def, map_mul, map_inv₀, map_neg,
      map_one, Complex.conj_ofReal] <;>
    field_simp <;>
    rw [hsq] <;>
    ring

/-- Controlled alternating phase sequence `|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{-Φ}`
([GilyenSuLowWiebe2019], Corollary 18, Eq. (33), p. 19). -/
@[expose] noncomputable def qspRealCtrlU (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι)
    {d : ℕ} (Φ : Fin d → ℝ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  (diagonal fun b => if b then (0 : ℂ) else 1) ⊗ₖ altPhaseSeq U P₀ P₁ Φ +
    (diagonal fun b => if b then (1 : ℂ) else 0) ⊗ₖ altPhaseSeq U P₀ P₁ (-Φ)

theorem qspRealCtrlU_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (Φ : Fin d → ℝ) :
    qspRealCtrlU U P₀ P₁ Φ ∈ unitaryGroup (Bool × ι) ℂ := by
  have h0 : ∀ i j : ι, ∑ x : ι,
      altPhaseSeq U P₀ P₁ Φ i x * star (altPhaseSeq U P₀ P₁ Φ j x) =
      if i = j then 1 else 0 := fun i j => by
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
      congrFun (congrFun (mem_unitaryGroup_iff.mp (altPhaseSeq_mem_unitaryGroup hU P₀ P₁ Φ)) i) j
  have h1 : ∀ i j : ι, ∑ x : ι,
      altPhaseSeq U P₀ P₁ (-Φ) i x * star (altPhaseSeq U P₀ P₁ (-Φ) j x) =
      if i = j then 1 else 0 := fun i j => by
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
      congrFun (congrFun (mem_unitaryGroup_iff.mp (altPhaseSeq_mem_unitaryGroup hU P₀ P₁ (-Φ))) i) j
  rw [mem_unitaryGroup_iff]
  change qspRealCtrlU U P₀ P₁ Φ * (qspRealCtrlU U P₀ P₁ Φ)ᴴ = 1
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp only [qspRealCtrlU, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.add_apply, kroneckerMap_apply, diagonal_apply, conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
      one_mul, add_zero, zero_add, star_zero, Finset.sum_const_zero, true_and, false_and]
  · exact h0 i j
  · exact h1 i j

theorem blockExtract_hadamard_qspRealCtrlU (U : Matrix ι ι ℂ) (P₀ P₁ : OrthogonalProj ι)
    {d : ℕ} (Φ : Fin d → ℝ) :
    blockExtract false
        (((hadamardBool ⊗ₖ (1 : Matrix ι ι ℂ)) * qspRealCtrlU U P₀ P₁ Φ *
          (hadamardBool ⊗ₖ (1 : Matrix ι ι ℂ)))) =
      (1 / 2 : ℂ) • (altPhaseSeq U P₀ P₁ Φ + altPhaseSeq U P₀ P₁ (-Φ)) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    norm_num
  ext i j
  simp only [blockExtract_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    qspRealCtrlU, Matrix.add_apply, kroneckerMap_apply, hadamardBool_apply, diagonal_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Bool.false_and, Bool.and_false,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, mul_zero, zero_mul,
    add_zero, zero_add]
  field_simp
  rw [hsq]
  ring

/-- **Real-polynomial QSVT** ([GilyenSuLowWiebe2019], Corollary 18, Eq. (33), p. 19): for every real
polynomial `P_R ∈ ℝ[X]` of degree `≤ d` (`1 ≤ d`) with parity `d % 2` and `|P_R(x)| ≤ 1` on
`[-1, 1]`, there exists `Φ : Fin d → ℝ` such that wrapping the single-ancilla controlled unitary
`qspRealCtrlU U Π Πtilde Φ` in `hadamardBool ⊗ₖ 1` gives an exact `(1, Bool, false, 0)`-
block-encoding realizing `P_R^{(SV)}(Πtilde U Π)` under `(Π', Π)` projections. -/
theorem exists_altPhaseSeq_of_real {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (P₀ P₁ : OrthogonalProj ι) {d : ℕ} (hd1 : 1 ≤ d) (P_R : Polynomial ℝ)
    (hP_deg : P_R.natDegree ≤ d) (hP_par : HasParity P_R d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ Φ : Fin d → ℝ,
      let W := (hadamardBool ⊗ₖ (1 : Matrix ι ι ℂ)) * qspRealCtrlU U P₀ P₁ Φ *
        (hadamardBool ⊗ₖ (1 : Matrix ι ι ℂ))
      W ∈ unitaryGroup (Bool × ι) ℂ ∧
      (Odd d →
        P₁.proj * blockExtract false W * P₀.proj =
          svTransformOdd (fun x => Complex.ofReal (P_R.eval x)) (P₁.proj * U * P₀.proj)) ∧
      (Even d →
        P₀.proj * blockExtract false W * P₀.proj =
          P₀.proj * svTransformEven (fun x => Complex.ofReal (P_R.eval x))
            (P₁.proj * U * P₀.proj) * P₀.proj) := by
  obtain ⟨P, Φ, hP_c_deg, hP_c_par, hreP, hΦ, hΦ_re⟩ :=
    exists_qspReflect_of_real hd1 P_R hP_deg hP_par hP_le
  have hΦ_star : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      qspReflect (-Φ) x false false = (starPoly P).eval (x : ℂ) := fun x hx => by
    rw [qspReflect_neg, hΦ x hx, starPoly_eval_ofReal]
  have hre_eval : ∀ x : ℝ, (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ)) =
      Complex.ofReal (P_R.eval x) := fun x => by
    rw [starPoly_eval_ofReal, ← rePoly_eq_iff_re_eval.mp hreP x, Complex.star_def,
      Complex.add_conj]
    push_cast
    ring
  refine ⟨Φ, ?_, ?_, ?_⟩
  · have hH : hadamardBool ⊗ₖ (1 : Matrix ι ι ℂ) ∈ unitaryGroup (Bool × ι) ℂ :=
      kronecker_mem_unitary hadamardBool_mem_unitaryGroup (by simp)
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ hH (qspRealCtrlU_mem_unitaryGroup hU P₀ P₁ Φ)) hH
  · intro hodd
    have h1 := proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₁ hodd P Φ hΦ
    have h2 := proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₁ hodd (starPoly P) (-Φ) hΦ_star
    rw [blockExtract_hadamard_qspRealCtrlU U P₀ P₁ Φ]
    calc P₁.proj *
          ((1 / 2 : ℂ) • (altPhaseSeq U P₀ P₁ Φ + altPhaseSeq U P₀ P₁ (-Φ))) * P₀.proj
        = (1 / 2 : ℂ) • (P₁.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj +
            P₁.proj * altPhaseSeq U P₀ P₁ (-Φ) * P₀.proj) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = (1 / 2 : ℂ) • (svTransformOdd (fun x => P.eval (x : ℂ)) (P₁.proj * U * P₀.proj) +
            svTransformOdd (fun x => (starPoly P).eval (x : ℂ)) (P₁.proj * U * P₀.proj)) := by
          rw [h1, h2]
      _ = svTransformOdd (fun x => Complex.ofReal (P_R.eval x)) (P₁.proj * U * P₀.proj) := by
          rw [← svTransformOdd_add, ← svTransformOdd_smul,
            show (fun x : ℝ => (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ))) =
              fun x : ℝ => Complex.ofReal (P_R.eval x) from funext hre_eval]
  · intro hev
    have h1 := proj_altPhaseSeq_even_of_qspReflect hU P₀ P₁ hev P Φ hΦ
    have h2 := proj_altPhaseSeq_even_of_qspReflect hU P₀ P₁ hev (starPoly P) (-Φ) hΦ_star
    rw [blockExtract_hadamard_qspRealCtrlU U P₀ P₁ Φ]
    calc P₀.proj *
          ((1 / 2 : ℂ) • (altPhaseSeq U P₀ P₁ Φ + altPhaseSeq U P₀ P₁ (-Φ))) * P₀.proj
        = (1 / 2 : ℂ) • (P₀.proj * altPhaseSeq U P₀ P₁ Φ * P₀.proj +
            P₀.proj * altPhaseSeq U P₀ P₁ (-Φ) * P₀.proj) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = P₀.proj * svTransformEven (fun x => Complex.ofReal (P_R.eval x))
            (P₁.proj * U * P₀.proj) * P₀.proj := by
          rw [h1, h2]
          have hlin : (1 / 2 : ℂ) •
              (P₀.proj * svTransformEven (fun x => P.eval (x : ℂ)) (P₁.proj * U * P₀.proj) *
                P₀.proj +
              P₀.proj * svTransformEven (fun x => (starPoly P).eval (x : ℂ))
                (P₁.proj * U * P₀.proj) * P₀.proj) =
              P₀.proj * ((1 / 2 : ℂ) •
                (svTransformEven (fun x => P.eval (x : ℂ)) (P₁.proj * U * P₀.proj) +
                  svTransformEven (fun x => (starPoly P).eval (x : ℂ))
                    (P₁.proj * U * P₀.proj))) * P₀.proj := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hlin, ← svTransformEven_add, ← svTransformEven_smul,
            show (fun x : ℝ => (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ))) =
              fun x : ℝ => Complex.ofReal (P_R.eval x) from funext hre_eval]

end Theorem17

/-! ### Ancilla Block-Encoding QSVT Extraction -/

section AncillaExtraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma blockExtract_ancilla_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) (M : Matrix (κ × ι) (κ × ι) ℂ) :
    blockExtract k₀ (ancillaProj k₀ * M * ancillaProj k₀) = blockExtract k₀ M := by
  let K : Matrix (κ × ι) ι ℂ := ancillaKet k₀
  have hKK : Kᴴ * K = 1 := conjTranspose_ancillaKet_mul_ancillaKet k₀
  rw [blockExtract_eq_conjTranspose_mul, ← ancillaKet_mul_conjTranspose,
    blockExtract_eq_conjTranspose_mul]
  calc Kᴴ * ((K * Kᴴ) * M * (K * Kᴴ)) * K
      = (Kᴴ * K) * (Kᴴ * M * K) * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
    _ = Kᴴ * M * K := by rw [hKK, Matrix.one_mul, Matrix.mul_one]

private lemma ancillaProj_mul_eq_ket {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) :
    ancillaProj k₀ * U * ancillaProj k₀ =
      ancillaKet k₀ (ι := ι) * blockExtract k₀ U * (ancillaKet k₀ (ι := ι))ᴴ := by
  rw [blockExtract_eq_conjTranspose_mul, ← ancillaKet_mul_conjTranspose]
  simp only [Matrix.mul_assoc]

private lemma svTransformEven_ancilla_ket {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) (f : ℝ → ℂ) (M : Matrix ι ι ℂ) :
    (ancillaKet k₀ (ι := ι))ᴴ * svTransformEven f (ancillaKet k₀ * M * (ancillaKet k₀)ᴴ) *
        ancillaKet k₀ =
      svTransformEven f M := by
  let K : Matrix (κ × ι) ι ℂ := ancillaKet k₀
  have hKK : Kᴴ * K = 1 := conjTranspose_ancillaKet_mul_ancillaKet k₀
  have hH_rel : (K * M * Kᴴ)ᴴ * (K * M * Kᴴ) = K * (Mᴴ * M) * Kᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc K Mᴴ Kᴴ]
    exact Matrix.isometry_mul_conjTranspose_mul hKK Mᴴ M
  let hHM : Matrix.IsHermitian (Mᴴ * M) := Matrix.isHermitian_conjTranspose_mul_self M
  apply Matrix.toEuclideanLin.injective <|
    (Matrix.IsHermitian.eigenvectorBasis hHM).toBasis.ext fun i => ?_
  let v : ι → ℂ := ⇑(Matrix.IsHermitian.eigenvectorBasis hHM i)
  have hσ0 : 0 ≤ Real.sqrt (Matrix.IsHermitian.eigenvalues hHM i) := Real.sqrt_nonneg _
  have hKv_eig : ((K * M * Kᴴ)ᴴ * (K * M * Kᴴ)) *ᵥ (K *ᵥ v) =
      ((Real.sqrt (Matrix.IsHermitian.eigenvalues hHM i) ^ 2 : ℝ) : ℂ) • (K *ᵥ v) := by
    calc ((K * M * Kᴴ)ᴴ * (K * M * Kᴴ)) *ᵥ (K *ᵥ v)
        = (K * (Mᴴ * M) * Kᴴ) *ᵥ (K *ᵥ v) := by rw [hH_rel]
      _ = (K * (Mᴴ * M) * (Kᴴ * K)) *ᵥ v := by
            rw [mulVec_mulVec, Matrix.mul_assoc (K * (Mᴴ * M)) Kᴴ K]
      _ = K *ᵥ ((Mᴴ * M) *ᵥ v) := by rw [hKK, Matrix.mul_one, ← mulVec_mulVec]
      _ = K *ᵥ (((Real.sqrt (Matrix.IsHermitian.eigenvalues hHM i) ^ 2 : ℝ) : ℂ) • v) := by
            rw [Matrix.IsHermitian.mulVec_eigenvectorBasis hHM i,
              Real.sq_sqrt (eigenvalues_conjTranspose_mul_self_nonneg M i)]
            congr 1
      _ = ((Real.sqrt (Matrix.IsHermitian.eigenvalues hHM i) ^ 2 : ℝ) : ℂ) • (K *ᵥ v) := by
            rw [mulVec_smul]
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
  congr 1
  calc (Kᴴ * svTransformEven f (K * M * Kᴴ) * K) *ᵥ v
      = Kᴴ *ᵥ (svTransformEven f (K * M * Kᴴ) *ᵥ (K *ᵥ v)) := by
          rw [← mulVec_mulVec, ← mulVec_mulVec]
    _ = Kᴴ *ᵥ (f (Real.sqrt (Matrix.IsHermitian.eigenvalues hHM i)) • (K *ᵥ v)) := by
          rw [svTransformEven_mulVec f (K * M * Kᴴ) hσ0 hKv_eig]
    _ = f (Real.sqrt (Matrix.IsHermitian.eigenvalues hHM i)) • ((Kᴴ * K) *ᵥ v) := by
          rw [mulVec_smul, mulVec_mulVec]
    _ = svTransformEven f M *ᵥ v := by
          rw [hKK, one_mulVec, svTransformEven_eigenvectorBasis]

private lemma svTransformOdd_ancilla_ket {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) (f : ℝ → ℂ) (M : Matrix ι ι ℂ) :
    blockExtract k₀ (svTransformOdd f (ancillaKet k₀ * M * (ancillaKet k₀)ᴴ)) =
      svTransformOdd f M := by
  let K : Matrix (κ × ι) ι ℂ := ancillaKet k₀
  have hKK : Kᴴ * K = 1 := conjTranspose_ancillaKet_mul_ancillaKet k₀
  rw [blockExtract_eq_conjTranspose_mul, svTransformOdd, svTransformOdd]
  calc Kᴴ * ((K * M * Kᴴ) * svTransformEven (fun x => if x = 0 then 0 else f x / x)
        (K * M * Kᴴ)) * K
      = (Kᴴ * K) * M * (Kᴴ * svTransformEven (fun x => if x = 0 then 0 else f x / x)
          (K * M * Kᴴ) * K) := by simp only [Matrix.mul_assoc]
    _ = M * svTransformEven (fun x => if x = 0 then 0 else f x / x) M := by
          rw [hKK, Matrix.one_mul, svTransformEven_ancilla_ket k₀]

/-- Top-left block extraction of an ancilla-projected alternating phase sequence computes
`P^{(SV)}(blockExtract k₀ U)` when `d` is odd. -/
theorem blockExtract_altPhaseSeq_odd {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ)
    {d : ℕ} (hd : Odd d) (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀) (OrthogonalProj.ancilla k₀) Φ) =
      svTransformOdd (fun x => P.eval (x : ℂ)) (blockExtract k₀ U) := by
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  have h1 := proj_altPhaseSeq_odd_of_qspReflect hU P₀ P₀ hd P Φ hΦ
  rw [← blockExtract_ancilla_mul k₀,
    show ancillaProj k₀ = P₀.proj from rfl, h1,
    show P₀.proj * U * P₀.proj = ancillaKet k₀ * blockExtract k₀ U * (ancillaKet k₀)ᴴ from
      ancillaProj_mul_eq_ket k₀ U,
    svTransformOdd_ancilla_ket k₀]

/-- Top-left block extraction of an ancilla-projected alternating phase sequence computes
`P^{(SV)}(blockExtract k₀ U)` when `d` is even. -/
theorem blockExtract_altPhaseSeq_even {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix (κ × ι) (κ × ι) ℂ} (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ)
    {d : ℕ} (hd : Even d) (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀) (OrthogonalProj.ancilla k₀) Φ) =
      svTransformEven (fun x => P.eval (x : ℂ)) (blockExtract k₀ U) := by
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  have h1 := proj_altPhaseSeq_even_of_qspReflect hU P₀ P₀ hd P Φ hΦ
  rw [← blockExtract_ancilla_mul k₀,
    show ancillaProj k₀ = P₀.proj from rfl, h1,
    show P₀.proj = ancillaProj k₀ from rfl, blockExtract_ancilla_mul k₀,
    show ancillaProj k₀ * U * ancillaProj k₀ =
      ancillaKet k₀ * blockExtract k₀ U * (ancillaKet k₀)ᴴ from
      ancillaProj_mul_eq_ket k₀ U,
    blockExtract_eq_conjTranspose_mul, svTransformEven_ancilla_ket k₀]

end AncillaExtraction

end Cslib.Quantum.QSVT
