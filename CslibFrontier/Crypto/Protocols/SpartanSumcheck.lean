/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Bundle
public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Interactive.GKR.Protocol
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spartan R1CS-to-Sumcheck Polynomial IOP

This module formalizes the 5-stage R1CS-to-Sumcheck Polynomial Interactive Oracle Proof (IOP)
from Setty ([Setty2020], CRYPTO 2020), built over the pinned `CslibFrontier` sumcheck protocol
(`Cslib.Interactive.Sumcheck`) and polynomial commitment interface
(`Cslib.Crypto.Protocols.PolyCommitScheme`), reusing `Cslib.BitString.multilinearExtension` and
`Cslib.BitString.indicatorPoly`.

For a finite field `F` and hypercube dimension `s`, a dense hypercube-indexed R1CS instance
`inst : SpartanR1CS F s` consists of three matrices `A, B, C : (Fin s → Bool) → (Fin s → Bool) → F`,
and a witness vector `Z : (Fin s → Bool) → F` satisfies `inst` (`inst.Sat Z`) iff
`(A Z)(x) * (B Z)(x) = (C Z)(x)` for every `x ∈ {0, 1}^s`. Spartan reduces R1CS satisfiability of
the committed multilinear extension `Z̃ = multilinearExtension Z` to a single polynomial commitment
evaluation `Z̃(r_y)` in five composed stages:

1. **Outer zero-check (`tauStep`)**: the verifier samples `τ ← F^s`, reducing `inst.Sat Z` to
   `∑_{x ∈ {0,1}^s} spartanOuterPoly inst Z τ (x) = 0`, where
   `spartanOuterPoly inst Z τ = eqPoly τ * (Ã_Z * B̃_Z - C̃_Z)` has individual degree `≤ 3`.
   By Schwartz–Zippel, an unsatisfying `Z` survives with probability at most `s / |F|`.
2. **Outer sumcheck (`outerSumcheckStage`)**: `s` rounds of `Sumcheck.round 3` reduce the sum
   claim to an evaluation claim at `r_x ∈ F^s`, with soundness error `3 * s / |F|`.
3. **Inner linear fold (`innerFoldStep`)**: the prover sends `(v_A, v_B, v_C)` claiming
   `(Ã_Z(r_x), B̃_Z(r_x), C̃_Z(r_x))`; the verifier checks
   `e_x = eqPoly τ (r_x) * (v_A * v_B - v_C)` and samples `(r_A, r_B, r_C) ← F^3` to batch the
   three claims into `r_A * v_A + r_B * v_B + r_C * v_C`, with soundness error `1 / |F|`.
4. **Inner sumcheck (`innerSumcheckStage`)**: `s` rounds of `Sumcheck.round 2` on
   `spartanInnerPoly inst Z r_x r_A r_B r_C`, whose value at `Y` is
   `(r_A * Ã(r_x, Y) + r_B * B̃(r_x, Y) + r_C * C̃(r_x, Y)) * Z̃(Y)` (individual degree `≤ 2`),
   reducing the batched claim to an evaluation claim at `r_y ∈ F^s`, with soundness error
   `2 * s / |F|`.
5. **Polynomial commitment opening (`pcsEvalStep`)**: the prover opens `Z̃(r_y)` via a single
   `PolyCommitScheme` evaluation against `c_Z = PCS.commit (multilinearExtension Z) rand`;
   evaluation binding enforces exact verification with error `0`.

The composed verifier `spartanVerifier` depends only on `PCS`, `inst`, and `c_Z` (never on `Z` or
`rand`), achieves perfect completeness (`spartanIOP_complete`), and satisfies the total
soundness bound `(6 * s + 1 : ℝ) / Fintype.card F` (`spartanIOP_sound_le`).

## Scope and model boundary

* Dense hypercube-indexed `SpartanR1CS F s` (`2^s × 2^s` matrices) is modeled directly; sparse
  matrix `Spark` encoding and sublinear prover arithmetic are out of scope.
* Formalizes the interactive polynomial IOP (`OracleSpec.empty`) against an abstract
  `PolyCommitScheme` assuming `EvalComplete`, `OpenValueCorrect`, `EvaluationBinding`, and
  `ValidPoly (multilinearExtension Z)`; Fiat–Shamir ROM compilation and computational DLOG/lattice
  instantiations are out of scope.

## Main definitions

* `eqPoly`: multilinear equality indicator `eq̃(r, X)` over `Fin s → F`.
* `SpartanR1CS`, `SpartanR1CS.mat`, `matVec`, `SpartanR1CS.Sat`, `r1csResid`, `matPartialMLE`:
  hypercube-indexed R1CS instances and partial multilinear matrix extensions.
* `spartanOuterPoly`, `spartanInnerPoly`: outer degree-3 and inner degree-2 sumcheck polynomials.
* `spartanSpec`, `spartanVerifier`, `spartanIOP`, `spartanRbrError`: witness-independent verifier,
  full 5-stage Spartan IOP, and round-by-round soundness profile.

## Main results

* `eval_eqPoly`, `eval_eqPoly_comm`, `eqPoly_bitPoint`, `degreeOf_eqPoly_le_one`: basic
  properties of `eqPoly`.
* `degreeOf_spartanOuterPoly_le`, `spartanOuter_schwartzZippel_le`,
  `spartanOuterSumcheck_complete`, `spartanOuterSumcheck_sound`: outer sumcheck properties via
  `Sumcheck.proof`.
* `degreeOf_spartanInnerPoly_le`, `spartanInnerSumcheck_complete`, `spartanInnerSumcheck_sound`:
  inner sumcheck properties via `Sumcheck.proof`.
* `spartanIOP_verifier_eq`, `spartanIOP_complete`, `spartanIOP_rbrSound`, `spartanIOP_sound`,
  `spartanIOP_sound_le`, `spartanIOP_sound_of_unsat`: end-to-end witness independence, exact
  completeness, and `(6 * s + 1) / |F|` soundness.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
* C. Lund, L. Fortnow, H. Karloff, and N. Nisan, *Algebraic methods for interactive proof systems*
  ([LundFortnowKarloffNisan1992], JACM 39(4), 1992, doi:10.1145/146585.146605).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Equality Polynomial and Multilinear Extension Helpers -/

section Multilinear

variable {F : Type} [CommRing F] {s : ℕ}

/-- The multilinear equality polynomial `eq̃(r, X) = ∏ i, (r_i * X_i + (1 - r_i) * (1 - X_i))`. -/
@[expose] noncomputable def eqPoly (r : Fin s → F) : MvPolynomial (Fin s) F :=
  ∏ i : Fin s, (C (r i) * X i + C (1 - r i) * (1 - X i))

/-- Evaluating `eqPoly r` at `x` yields `∏ i, (r i * x i + (1 - r i) * (1 - x i))`. -/
theorem eval_eqPoly (r x : Fin s → F) :
    eval x (eqPoly r) = ∏ i : Fin s, (r i * x i + (1 - r i) * (1 - x i)) := by
  simp only [eqPoly, map_prod, map_add, map_mul, map_sub, map_one, eval_C, eval_X]

/-- Symmetry of the equality polynomial: `eq̃(r, x) = eq̃(x, r)`. -/
theorem eval_eqPoly_comm (r x : Fin s → F) :
    eval x (eqPoly r) = eval r (eqPoly x) := by
  rw [eval_eqPoly, eval_eqPoly]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-- At a Boolean point `b`, `eqPoly r` agrees with `indicatorPoly b` evaluated at `r`. -/
theorem eval_eqPoly_bitPoint (r : Fin s → F) (b : Fin s → Bool) :
    eval (bitPoint (R := F) b) (eqPoly r) = eval r (indicatorPoly b) := by
  rw [eval_eqPoly, eval_indicatorPoly_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hbi : b i <;> simp [hbi, bitPoint, bitVal]

/-- Fixing `eqPoly` at a Boolean point `b` recovers `indicatorPoly b`. -/
theorem eqPoly_bitPoint (b : Fin s → Bool) :
    eqPoly (bitPoint (R := F) b) = indicatorPoly b := by
  simp only [eqPoly, indicatorPoly]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hbi : b i <;> simp [hbi, bitPoint, bitVal]

/-- On pairs of Boolean points, `eqPoly` is the Kronecker delta `if a = b then 1 else 0`. -/
theorem eval_eqPoly_bitPoint_bitPoint (a b : Fin s → Bool) :
    eval (bitPoint (R := F) b) (eqPoly (bitPoint (R := F) a)) = if a = b then 1 else 0 := by
  rw [eqPoly_bitPoint, eval_indicatorPoly]

/-- Every individual variable in `eqPoly r` has degree at most `1`. -/
theorem degreeOf_eqPoly_le_one [Nontrivial F] (r : Fin s → F) (i : Fin s) :
    (eqPoly r).degreeOf i ≤ 1 := by
  classical
  refine (degreeOf_prod_le i _ _).trans ?_
  have hstep : ∀ j ∈ (Finset.univ : Finset (Fin s)),
      (C (r j) * X j + C (1 - r j) * (1 - X j)).degreeOf i ≤ if i = j then 1 else 0 := by
    intro j _
    have hX : (X j : MvPolynomial (Fin s) F).degreeOf i = if i = j then 1 else 0 :=
      degreeOf_X i j
    have h1 : (C (r j) * X j : MvPolynomial (Fin s) F).degreeOf i ≤ if i = j then 1 else 0 :=
      (degreeOf_mul_le i (C (r j)) (X j)).trans (by rw [degreeOf_C, zero_add, hX])
    have h1X : (1 - X j : MvPolynomial (Fin s) F).degreeOf i ≤ if i = j then 1 else 0 := by
      refine (degreeOf_sub_le i 1 (X j)).trans (max_le ?_ hX.le)
      simp only [degreeOf_one, Nat.zero_le]
    have h2 : (C (1 - r j) * (1 - X j) : MvPolynomial (Fin s) F).degreeOf i ≤
        if i = j then 1 else 0 :=
      (degreeOf_mul_le i (C (1 - r j)) (1 - X j)).trans (by rw [degreeOf_C, zero_add]; exact h1X)
    exact (degreeOf_add_le i _ _).trans (max_le h1 h2)
  exact (Finset.sum_le_sum hstep).trans_eq (by simp)

private lemma eval_multilinearExtension_eq_sum_eqPoly (f : (Fin s → Bool) → F) (r : Fin s → F) :
    eval r (multilinearExtension f) =
      ∑ b : Fin s → Bool, f b * eval (bitPoint (R := F) b) (eqPoly r) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_eqPoly_bitPoint]

private lemma degreeOf_multilinearExtension_le_one (f : (Fin s → Bool) → F) (i : Fin s) :
    (multilinearExtension f).degreeOf i ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  exact (mem_restrictDegree _ _ _).mp (multilinearExtension_mem_restrictDegree f) m hm i

private lemma multilinearExtension_eq_zero_iff (f : (Fin s → Bool) → F) :
    multilinearExtension f = 0 ↔ ∀ b : Fin s → Bool, f b = 0 := by
  constructor
  · intro h b
    have := congrArg (eval (bitPoint (R := F) b)) h
    simpa only [eval_multilinearExtension, map_zero] using this
  · intro h
    simp only [multilinearExtension, h, map_zero, zero_mul, Finset.sum_const_zero]

end Multilinear

/-! ### Section 2: Spartan R1CS, Matrix Partial MLEs, and Outer/Inner Sumcheck Polynomials -/

section SpartanR1CS

/-- A hypercube-indexed R1CS instance over `F` of dimension `s` (`2^s` constraints and variables),
given by matrices `A, B, C : {0, 1}^s × {0, 1}^s → F`. -/
structure SpartanR1CS (F : Type) (s : ℕ) where
  /-- Left linear combination matrix `A`. -/
  A : (Fin s → Bool) → (Fin s → Bool) → F
  /-- Right linear combination matrix `B`. -/
  B : (Fin s → Bool) → (Fin s → Bool) → F
  /-- Output linear combination matrix `C`. -/
  C : (Fin s → Bool) → (Fin s → Bool) → F

variable {F : Type} [CommRing F] {s : ℕ}

/-- Indexed access to the three R1CS matrices (`0 ↦ A`, `1 ↦ B`, `2 ↦ C`). -/
@[expose] def SpartanR1CS.mat (inst : SpartanR1CS F s) :
    Fin 3 → (Fin s → Bool) → (Fin s → Bool) → F
  | ⟨0, _⟩ => inst.A
  | ⟨1, _⟩ => inst.B
  | ⟨2, _⟩ => inst.C

/-- Matrix-vector product `(M * Z)(x) = ∑_{y ∈ {0,1}^s} M(x, y) * Z(y)` over `{0, 1}^s`. -/
@[expose] def matVec (M : (Fin s → Bool) → (Fin s → Bool) → F)
    (Z : (Fin s → Bool) → F) (x : Fin s → Bool) : F :=
  ∑ y : Fin s → Bool, M x y * Z y

/-- R1CS satisfiability: `(A Z)(x) * (B Z)(x) = (C Z)(x)` for every constraint `x ∈ {0, 1}^s`. -/
@[expose] def SpartanR1CS.Sat (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) : Prop :=
  ∀ x : Fin s → Bool, matVec inst.A Z x * matVec inst.B Z x = matVec inst.C Z x

/-- The R1CS constraint residual `x ↦ (A Z)(x) * (B Z)(x) - (C Z)(x)` on `{0, 1}^s`. -/
@[expose] def r1csResid (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (x : Fin s → Bool) : F :=
  matVec inst.A Z x * matVec inst.B Z x - matVec inst.C Z x

/-- `inst.Sat Z` holds iff the residual `r1csResid inst Z` vanishes identically on `{0, 1}^s`. -/
theorem sat_iff_r1csResid_eq_zero (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    inst.Sat Z ↔ ∀ x : Fin s → Bool, r1csResid inst Z x = 0 := by
  simp only [SpartanR1CS.Sat, r1csResid, sub_eq_zero]

/-- Partial multilinear extension `M̃(r_x, Y)` of a matrix `M` with the row coordinates fixed to
`r_x : Fin s → F`. -/
@[expose] noncomputable def matPartialMLE (M : (Fin s → Bool) → (Fin s → Bool) → F)
    (rx : Fin s → F) : MvPolynomial (Fin s) F :=
  multilinearExtension fun y => eval rx (multilinearExtension fun x => M x y)

/-- Evaluating `matPartialMLE M rx` at `ry` gives the bilinear multilinear extension
`M̃(rx, ry)`. -/
theorem eval_matPartialMLE (M : (Fin s → Bool) → (Fin s → Bool) → F) (rx ry : Fin s → F) :
    eval ry (matPartialMLE M rx) =
      ∑ x : Fin s → Bool, ∑ y : Fin s → Bool,
        M x y * eval (bitPoint (R := F) x) (eqPoly rx) *
          eval (bitPoint (R := F) y) (eqPoly ry) := by
  rw [matPartialMLE, eval_multilinearExtension_eq_sum_eqPoly]
  calc ∑ y : Fin s → Bool,
        eval rx (multilinearExtension fun x => M x y) * eval (bitPoint (R := F) y) (eqPoly ry)
      = ∑ y : Fin s → Bool, ∑ x : Fin s → Bool,
          M x y * eval (bitPoint (R := F) x) (eqPoly rx) *
            eval (bitPoint (R := F) y) (eqPoly ry) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [eval_multilinearExtension_eq_sum_eqPoly, Finset.sum_mul]
    _ = ∑ x : Fin s → Bool, ∑ y : Fin s → Bool,
          M x y * eval (bitPoint (R := F) x) (eqPoly rx) *
            eval (bitPoint (R := F) y) (eqPoly ry) := Finset.sum_comm

/-- Summing `M̃(rx, Y) * Z̃(Y)` over the hypercube yields `(M Z)~(rx)`. -/
theorem sum_matPartialMLE_mul_multilinearExtension (M : (Fin s → Bool) → (Fin s → Bool) → F)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) :
    ∑ y : Fin s → Bool,
        eval (bitPoint (R := F) y) (matPartialMLE M rx * multilinearExtension Z) =
      eval rx (multilinearExtension (matVec M Z)) := by
  simp only [map_mul, matPartialMLE, eval_multilinearExtension]
  simp only [eval_multilinearExtension_eq_sum_eqPoly, matVec]
  calc ∑ y : Fin s → Bool,
        (∑ x : Fin s → Bool, M x y * eval (bitPoint (R := F) x) (eqPoly rx)) * Z y
      = ∑ y : Fin s → Bool, ∑ x : Fin s → Bool,
          M x y * Z y * eval (bitPoint (R := F) x) (eqPoly rx) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x : Fin s → Bool, ∑ y : Fin s → Bool,
          M x y * Z y * eval (bitPoint (R := F) x) (eqPoly rx) := Finset.sum_comm
    _ = ∑ x : Fin s → Bool,
          (∑ y : Fin s → Bool, M x y * Z y) * eval (bitPoint (R := F) x) (eqPoly rx) := by
        refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm

/-- **Spartan outer sumcheck polynomial**:
`G_τ(X) = eqPoly τ * ((A Z)~ * (B Z)~ - (C Z)~)`. -/
@[expose] noncomputable def spartanOuterPoly (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) : MvPolynomial (Fin s) F :=
  eqPoly τ *
    (multilinearExtension (matVec inst.A Z) * multilinearExtension (matVec inst.B Z) -
      multilinearExtension (matVec inst.C Z))

/-- Every variable in `spartanOuterPoly` has individual degree at most `3`. -/
theorem degreeOf_spartanOuterPoly_le [Nontrivial F] (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) (i : Fin s) :
    (spartanOuterPoly inst Z τ).degreeOf i ≤ 3 := by
  have heq := degreeOf_eqPoly_le_one τ i
  have hA := degreeOf_multilinearExtension_le_one (matVec inst.A Z) i
  have hB := degreeOf_multilinearExtension_le_one (matVec inst.B Z) i
  have hC := degreeOf_multilinearExtension_le_one (matVec inst.C Z) i
  have hAB :
      (multilinearExtension (matVec inst.A Z) *
        multilinearExtension (matVec inst.B Z)).degreeOf i ≤ 2 :=
    (degreeOf_mul_le i _ _).trans (by omega)
  have hsub :
      (multilinearExtension (matVec inst.A Z) * multilinearExtension (matVec inst.B Z) -
        multilinearExtension (matVec inst.C Z)).degreeOf i ≤ 2 :=
    (degreeOf_sub_le i _ _).trans (max_le hAB (by omega))
  exact (degreeOf_mul_le i _ _).trans (by omega)

/-- The hypercube sum of `spartanOuterPoly inst Z τ` equals the multilinear extension of the R1CS
residual evaluated at `τ`. -/
theorem sum_eval_spartanOuterPoly (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) :
    ∑ x : Fin s → Bool, eval (bitPoint (R := F) x) (spartanOuterPoly inst Z τ) =
      eval τ (multilinearExtension (r1csResid inst Z)) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [spartanOuterPoly, map_mul, map_sub, eval_multilinearExtension, r1csResid, mul_comm]

/-- **Spartan inner sumcheck polynomial**:
`F_{r_x, r_A, r_B, r_C}(Y) = (r_A * Ã(r_x, Y) + r_B * B̃(r_x, Y) + r_C * C̃(r_x, Y)) * Z̃(Y)`. -/
@[expose] noncomputable def spartanInnerPoly (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) (rA rB rC : F) : MvPolynomial (Fin s) F :=
  (C rA * matPartialMLE inst.A rx + C rB * matPartialMLE inst.B rx +
    C rC * matPartialMLE inst.C rx) * multilinearExtension Z

/-- Every variable in `spartanInnerPoly` has individual degree at most `2`. -/
theorem degreeOf_spartanInnerPoly_le (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (rA rB rC : F) (i : Fin s) :
    (spartanInnerPoly inst Z rx rA rB rC).degreeOf i ≤ 2 := by
  have hA : (C rA * matPartialMLE inst.A rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hB : (C rB * matPartialMLE inst.B rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hC : (C rC * matPartialMLE inst.C rx).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hlin :
      (C rA * matPartialMLE inst.A rx + C rB * matPartialMLE inst.B rx +
        C rC * matPartialMLE inst.C rx).degreeOf i ≤ 1 :=
    (degreeOf_add_le i _ _).trans (max_le ((degreeOf_add_le i _ _).trans (max_le hA hB)) hC)
  have hZ := degreeOf_multilinearExtension_le_one Z i
  exact (degreeOf_mul_le i _ _).trans (by omega)

/-- The hypercube sum of `spartanInnerPoly` equals the random linear combination
`rA * Ã_Z(rx) + rB * B̃_Z(rx) + rC * C̃_Z(rx)`. -/
theorem sum_eval_spartanInnerPoly (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (rA rB rC : F) :
    ∑ y : Fin s → Bool, eval (bitPoint (R := F) y) (spartanInnerPoly inst Z rx rA rB rC) =
      rA * eval rx (multilinearExtension (matVec inst.A Z)) +
      rB * eval rx (multilinearExtension (matVec inst.B Z)) +
      rC * eval rx (multilinearExtension (matVec inst.C Z)) := by
  have hexp : ∀ y : Fin s → Bool,
      eval (bitPoint (R := F) y) (spartanInnerPoly inst Z rx rA rB rC) =
        rA * eval (bitPoint (R := F) y) (matPartialMLE inst.A rx * multilinearExtension Z) +
        rB * eval (bitPoint (R := F) y) (matPartialMLE inst.B rx * multilinearExtension Z) +
        rC * eval (bitPoint (R := F) y) (matPartialMLE inst.C rx * multilinearExtension Z) := by
    intro y
    simp only [spartanInnerPoly, map_mul, map_add, eval_C]
    ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_matPartialMLE_mul_multilinearExtension]

end SpartanR1CS

/-! ### Section 3: Sumcheck Identities, Schwartz–Zippel, and Standalone `Sumcheck.proof` Theorems -/

section StandaloneSumcheck

variable {F : Type} [Field F] {s : ℕ}

private lemma partialSum_zero_eq_sum (P : MvPolynomial (Fin s) F) (r : Fin 0 → F) :
    Sumcheck.partialSum P r = ∑ b : Fin s → Bool, eval (bitPoint (R := F) b) P := by
  simp only [Sumcheck.partialSum]
  refine Finset.sum_congr rfl fun b _ => congrArg (eval · P) (funext fun j => ?_)
  simp [Sumcheck.point, bitPoint, bitVal]

/-- Round-`0` partial sum of `spartanOuterPoly` equals the residual multilinear extension at `τ`. -/
theorem partialSum_spartanOuterPoly_zero (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) (r : Fin 0 → F) :
    Sumcheck.partialSum (spartanOuterPoly inst Z τ) r =
      eval τ (multilinearExtension (r1csResid inst Z)) :=
  (partialSum_zero_eq_sum _ r).trans (sum_eval_spartanOuterPoly inst Z τ)

/-- Round-`0` partial sum of `spartanInnerPoly` equals the `Fin 3` linear combination of matrix
evaluations at `rx`. -/
theorem partialSum_spartanInnerPoly_zero (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) (r : Fin 3 → F) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) r0 =
      ∑ i : Fin 3, r i * eval rx (multilinearExtension (matVec (inst.mat i) Z)) := by
  rw [partialSum_zero_eq_sum, sum_eval_spartanInnerPoly, Fin.sum_univ_three]
  rfl

variable [Fintype F]

/-- **Outer zero-check Schwartz–Zippel bound**: if `Z` does not satisfy `inst`, then over a
uniform `τ : Fin s → F`, the outer sumcheck polynomial sums to `0` over `{0, 1}^s` with
probability at most `s / |F|`. -/
theorem spartanOuter_schwartzZippel_le (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (hUnsat : ¬ inst.Sat Z) :
    (ProbComp.eval (ProbComp.uniform (Fin s → F))).toOuterMeasure
        {τ | Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0} ≤
      (s : ℝ≥0∞) / Fintype.card F := by
  have hne : multilinearExtension (r1csResid inst Z) ≠ 0 := by
    intro h0
    exact hUnsat ((sat_iff_r1csResid_eq_zero inst Z).mpr
      ((multilinearExtension_eq_zero_iff _).mp h0))
  have hset : {τ : Fin s → F | Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0} =
      {τ : Fin s → F | eval τ (multilinearExtension (r1csResid inst Z)) = 0} := by
    ext τ
    simp only [Set.mem_ofPred_eq, partialSum_spartanOuterPoly_zero]
  rw [hset]
  exact GKR.LayeredCircuit.toOuterMeasure_eval_eq_zero_le hne
    ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin s))

variable [DecidableEq F]

/-- **Outer sumcheck completeness** via pinned `Sumcheck.proof` (`d = 3`, `s` rounds). -/
theorem spartanOuterSumcheck_complete (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) :
    (Sumcheck.proof 3 (spartanOuterPoly inst Z τ)).Complete World.plain
      (Sumcheck.rel (spartanOuterPoly inst Z τ) 0) Accept 0 :=
  Sumcheck.proof_complete 3 (spartanOuterPoly inst Z τ) (degreeOf_spartanOuterPoly_le inst Z τ)

/-- **Outer sumcheck soundness** via pinned `Sumcheck.proof` (`d = 3`, `s` rounds, error
`s * (3 / |F|)`). -/
theorem spartanOuterSumcheck_sound (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (τ : Fin s → F) :
    (Sumcheck.proof 3 (spartanOuterPoly inst Z τ)).verifier.Sound (oP := OracleSpec.empty)
      World.plain (language (Sumcheck.rel (spartanOuterPoly inst Z τ) 0)) Set.univ
      (s * ((3 : ℝ≥0∞) / Fintype.card F)) :=
  Sumcheck.proof_sound 3 (spartanOuterPoly inst Z τ) (degreeOf_spartanOuterPoly_le inst Z τ)

/-- **Inner sumcheck completeness** via pinned `Sumcheck.proof` (`d = 2`, `s` rounds). -/
theorem spartanInnerSumcheck_complete (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) (rA rB rC : F) :
    (Sumcheck.proof 2 (spartanInnerPoly inst Z rx rA rB rC)).Complete World.plain
      (Sumcheck.rel (spartanInnerPoly inst Z rx rA rB rC) 0) Accept 0 :=
  Sumcheck.proof_complete 2 (spartanInnerPoly inst Z rx rA rB rC)
    (degreeOf_spartanInnerPoly_le inst Z rx rA rB rC)

/-- **Inner sumcheck soundness** via pinned `Sumcheck.proof` (`d = 2`, `s` rounds, error
`s * (2 / |F|)`). -/
theorem spartanInnerSumcheck_sound (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) (rx : Fin s → F) (rA rB rC : F) :
    (Sumcheck.proof 2 (spartanInnerPoly inst Z rx rA rB rC)).verifier.Sound
      (oP := OracleSpec.empty) World.plain
      (language (Sumcheck.rel (spartanInnerPoly inst Z rx rA rB rC) 0)) Set.univ
      (s * ((2 : ℝ≥0∞) / Fintype.card F)) :=
  Sumcheck.proof_sound 2 (spartanInnerPoly inst Z rx rA rB rC)
    (degreeOf_spartanInnerPoly_le inst Z rx rA rB rC)

end StandaloneSumcheck

/-! ### Section 4: The Composed 5-Stage Spartan Polynomial IOP -/

section SpartanIOP

variable {F Rand Commit Proof : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-- The uniform challenge samplers for `k` rounds of sumcheck over `F`. -/
@[expose] noncomputable def sumcheckSamplers (F : Type) [Field F] [Fintype F] :
    (k : ℕ) → PerChallenge ProbComp (iterSpec (fun _ => Sumcheck.roundSpec F) k)
  | 0 => ()
  | k + 1 => PerChallenge.append _ _ (sumcheckSamplers F k) (ProbComp.uniform F, ())

private lemma samplers_iterate_round {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) F) (k : ℕ) :
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round d P) k).verifier.samplers = sumcheckSamplers F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PerChallenge.append _ _ _ _ = _
    rw [ih]
    rfl

private lemma verifier_iterate_round_eq {n : ℕ} (d : ℕ) (P Q : MvPolynomial (Fin n) F) (k : ℕ) :
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round d P) k).verifier =
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round d Q) k).verifier := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Verifier.append _ _ = Verifier.append _ _
    rw [ih]
    rfl

/-! #### Stage 1: Outer `τ`-sampling reduction -/

/-- Round specification for Stage 1: the verifier samples `τ : Fin s → F`. -/
abbrev tauSpec (F : Type) (s : ℕ) : Spec := [.verifier (Fin s → F)]

/-- Intermediate statement entering the outer sumcheck: a point `τ : Fin s → F` paired with a
round-`0` sumcheck claim. -/
abbrev OuterStart (F : Type) (s : ℕ) : Type := Σ _ : Fin s → F, Sumcheck.Claim F 0

/-- Intermediate statement leaving the outer sumcheck: `τ : Fin s → F` paired with a round-`s`
sumcheck claim `(r_x, e_x)`. -/
abbrev OuterEnd (F : Type) (s : ℕ) : Type := Σ _ : Fin s → F, Sumcheck.Claim F s

/-- Language of true round-`0` outer sumcheck claims. -/
@[expose] def outerStartLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (OuterStart F s) :=
  {x | x.2 ∈ language (Sumcheck.rel (spartanOuterPoly inst Z x.1) 0)}

/-- Language of true round-`s` outer sumcheck evaluation claims. -/
@[expose] def outerEndLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (OuterEnd F s) :=
  {x | x.2 ∈ language (Sumcheck.rel (spartanOuterPoly inst Z x.1) s)}

/-- **Stage 1 (`tauStep`)**: sample uniform `τ : Fin s → F` and reduce `inst.Sat Z` to the outer
sumcheck claim `∑_{x ∈ {0,1}^s} spartanOuterPoly inst Z τ (x) = 0`. -/
@[expose] noncomputable def tauStep (F : Type) [Field F] [Fintype F] (s : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (tauSpec F s) Unit Unit (OuterStart F s) Unit where
  prover _ _ :=
    pure (show (Fin s → F) → ProbOracleComp OracleSpec.empty (OuterStart F s × Unit) from
      fun τ => pure (⟨τ, ⟨Fin.elim0, 0⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform (Fin s → F), ())
      decide := fun _ c => pure (some ⟨c.1, ⟨Fin.elim0, 0⟩⟩) }

omit [DecidableEq F] in
/-- Stage 1 (`tauStep`) is perfectly complete whenever `inst.Sat Z`. -/
theorem tauStep_complete (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (tauStep F s).Complete World.plain (fun _ _ => inst.Sat Z)
      (fun x _ => x ∈ outerStartLang inst Z) 0 := by
  intro _ _ hSat
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [tauStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind,
    PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun τ => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0
  rw [partialSum_spartanOuterPoly_zero,
    (multilinearExtension_eq_zero_iff _).mpr ((sat_iff_r1csResid_eq_zero inst Z).mp hSat), map_zero]

omit [DecidableEq F] in
/-- Stage 1 (`tauStep`) is round-by-round sound with error `s / |F|` by Schwartz–Zippel. -/
theorem tauStep_rbrSound (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (tauStep F s).verifier.RbrSound {_u : Unit | inst.Sat Z} (outerStartLang inst Z)
      ((s : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun _ p => match p with
    | none => inst.Sat Z
    | some (τ, _) => Sumcheck.partialSum (spartanOuterPoly inst Z τ) Fin.elim0 = 0,
    fun _ hnsat h => hnsat h, fun _ => ⟨fun hnsat => ?_, fun τ hS ⟨y, hy, hout⟩ => ?_⟩⟩
  · exact spartanOuter_schwartzZippel_le inst Z hnsat
  · obtain rfl := Option.some.inj hout
    obtain ⟨_, hrel⟩ := hy
    exact hS hrel

/-! #### Stage 2: Outer Sumcheck (`d = 3`, `s` rounds) -/

/-- Round specification for `s` rounds of sumcheck. -/
abbrev sumcheckIterSpec (F : Type) [Semiring F] (s : ℕ) : Spec :=
  iterSpec (fun _ => Sumcheck.roundSpec F) s

/-- **Stage 2 (`outerSumcheckStage`)**: `s` rounds of `Sumcheck.round 3` on `spartanOuterPoly`,
bundled over `τ : Fin s → F`. -/
@[expose] noncomputable def outerSumcheckStage (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (sumcheckIterSpec F s)
      (OuterStart F s) Unit (OuterEnd F s) Unit :=
  Reduction.bundle (sumcheckSamplers F s) fun τ =>
    Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round 3 (spartanOuterPoly inst Z τ)) s

/-- Witness-independent verifier for Stage 2 (`outerSumcheckStage`). -/
@[expose] noncomputable def outerSumcheckVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (s : ℕ) :
    Verifier OracleSpec.empty (sumcheckIterSpec F s) (OuterStart F s) (OuterEnd F s) :=
  Verifier.bundle (sumcheckSamplers F s) fun _ : Fin s → F =>
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round 3 (0 : MvPolynomial (Fin s) F)) s).verifier

/-- The Stage 2 verifier depends only on `F` and `s` (never on `inst` or `Z`). -/
theorem outerSumcheckStage_verifier (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (outerSumcheckStage inst Z).verifier = outerSumcheckVerifier F s := by
  simp only [outerSumcheckStage, outerSumcheckVerifier, Reduction.bundle]
  congr 1
  funext τ
  exact verifier_iterate_round_eq 3 (spartanOuterPoly inst Z τ) 0 s

/-- Stage 2 (`outerSumcheckStage`) is perfectly complete. -/
theorem outerSumcheckStage_complete (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (outerSumcheckStage inst Z).Complete World.plain
      (fun x _ => x ∈ outerStartLang inst Z) (fun y _ => y ∈ outerEndLang inst Z) 0 := by
  have h := Reduction.Complete.bundle
    (smp := sumcheckSamplers F s)
    (R := fun τ => Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round 3 (spartanOuterPoly inst Z τ)) s)
    (fun τ => samplers_iterate_round 3 _ s)
    (rel₁ := fun τ => Sumcheck.rel (spartanOuterPoly inst Z τ) 0)
    (rel₂ := fun τ => Sumcheck.rel (spartanOuterPoly inst Z τ) s) (ε := 0)
    fun τ => by
      simpa only [Finset.sum_const_zero] using
        Reduction.Complete.iterate (rel := Sumcheck.rel (spartanOuterPoly inst Z τ))
          (ε := fun _ => 0) s fun j hj =>
            Sumcheck.round_complete 3 _ (degreeOf_spartanOuterPoly_le inst Z τ) hj
  intro x w hxw
  refine le_trans (le_of_eq (congrArg _ (Set.ext fun r => ?_))) (h x w hxw.choose_spec)
  simp only [Set.mem_ofPred_eq, outerEndLang, language]
  exact not_congr (and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩)

/-- Stage 2 (`outerSumcheckStage`) is round-by-round sound with error `3 / |F|` per round. -/
theorem outerSumcheckStage_rbrSound (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (outerSumcheckStage inst Z).verifier.RbrSound (outerStartLang inst Z) (outerEndLang inst Z)
      (PerChallenge.iterate (fun _ => ((3 : ℝ≥0∞) / Fintype.card F, ())) s) :=
  Verifier.RbrSound.bundle
    (smp := sumcheckSamplers F s)
    (V := fun τ => (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round 3 (spartanOuterPoly inst Z τ)) s).verifier)
    (fun _τ => samplers_iterate_round 3 _ s)
    (L₁ := fun τ => language (Sumcheck.rel (spartanOuterPoly inst Z τ) 0))
    (L₂ := fun τ => language (Sumcheck.rel (spartanOuterPoly inst Z τ) s))
    fun τ => Verifier.RbrSound.iterate
      (L := fun j => language (Sumcheck.rel (spartanOuterPoly inst Z τ) j)) s
      fun _j hj => Sumcheck.round_rbrSound 3 _ (degreeOf_spartanOuterPoly_le inst Z τ) hj

/-! #### Stage 3: Outer-to-inner claim check and random linear fold -/

/-- Round specification for Stage 3: prover sends `(v_A, v_B, v_C) : Fin 3 → F`, verifier samples
linear-combination weights `(r_A, r_B, r_C) : Fin 3 → F`. -/
abbrev innerFoldSpec (F : Type) : Spec :=
  [.prover (Fin 3 → F) (OracleInterface.full (Fin 3 → F)), .verifier (Fin 3 → F)]

/-- Intermediate statement entering the inner sumcheck: `(r_x, (r_A, r_B, r_C))` paired with a
round-`0` sumcheck claim. -/
abbrev InnerStart (F : Type) (s : ℕ) : Type :=
  Σ _ : (Fin s → F) × (Fin 3 → F), Sumcheck.Claim F 0

/-- Intermediate statement leaving the inner sumcheck: `(r_x, (r_A, r_B, r_C))` paired with a
round-`s` sumcheck claim `(r_y, e_y)`. -/
abbrev InnerEnd (F : Type) (s : ℕ) : Type :=
  Σ _ : (Fin s → F) × (Fin 3 → F), Sumcheck.Claim F s

/-- Language of true round-`0` inner sumcheck claims. -/
@[expose] def innerStartLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (InnerStart F s) :=
  {x | let (rx, r) := x.1
    x.2 ∈ language (Sumcheck.rel (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) 0)}

/-- Language of true round-`s` inner sumcheck evaluation claims. -/
@[expose] def innerEndLang (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Set (InnerEnd F s) :=
  {x | let (rx, r) := x.1
    x.2 ∈ language (Sumcheck.rel (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) s)}

/-- The verifier's algebraic consistency test at the end of the outer sumcheck:
`e_x = eqPoly τ (r_x) * (v_A * v_B - v_C)`. -/
abbrev innerFoldAccepts (x : OuterEnd F s) (v : Fin 3 → F) : Prop :=
  x.2.value = eval x.2.challenges (eqPoly x.1) * (v 0 * v 1 - v 2)

/-- Honest matrix-vector multilinear evaluations `(Ã_Z(r_x), B̃_Z(r_x), C̃_Z(r_x))`. -/
@[expose] noncomputable def honestMatEvals (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (i : Fin 3) : F :=
  eval rx (multilinearExtension (matVec (inst.mat i) Z))

/-- **Stage 3 (`innerFoldStep`)**: the prover sends `(v_A, v_B, v_C)`, the verifier checks
`e_x = eqPoly τ (r_x) * (v_A * v_B - v_C)`, and samples uniform `r : Fin 3 → F` to form the
batched inner sumcheck claim `∑ i, r i * v i`. -/
@[expose] noncomputable def innerFoldStep (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (innerFoldSpec F)
      (OuterEnd F s) Unit (InnerStart F s) Unit where
  prover x _ :=
    let v := honestMatEvals inst Z x.2.challenges
    pure (show ProbOracleComp OracleSpec.empty
        ((Fin 3 → F) × ((Fin 3 → F) → ProbOracleComp OracleSpec.empty _)) from
      pure (v, fun r => pure (⟨(x.2.challenges, r), ⟨Fin.elim0, ∑ i : Fin 3, r i * v i⟩⟩, ())))
  verifier :=
    { samplers := (ProbComp.uniform (Fin 3 → F), ())
      decide := fun x c => do
        let v ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (innerFoldSpec F))
          (.inr (.inl ()))
        return if innerFoldAccepts x v
          then some ⟨(x.2.challenges, c.1), ⟨Fin.elim0, ∑ i : Fin 3, c.1 i * v i⟩⟩
          else none }

/-- Witness-independent verifier for Stage 3 (`innerFoldStep`). -/
@[expose] noncomputable def innerFoldVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (s : ℕ) :
    Verifier OracleSpec.empty (innerFoldSpec F) (OuterEnd F s) (InnerStart F s) where
  samplers := (ProbComp.uniform (Fin 3 → F), ())
  decide x c := do
    let v ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (innerFoldSpec F))
      (.inr (.inl ()))
    return if innerFoldAccepts x v
      then some ⟨(x.2.challenges, c.1), ⟨Fin.elim0, ∑ i : Fin 3, c.1 i * v i⟩⟩
      else none

/-- The Stage 3 verifier depends only on `F` and `s` (never on `inst` or `Z`). -/
theorem innerFoldStep_verifier (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerFoldStep inst Z).verifier = innerFoldVerifier F s :=
  rfl

omit [Fintype F] [DecidableEq F] in
private lemma mem_outerEndLang_iff (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (x : OuterEnd F s) :
    x ∈ outerEndLang inst Z ↔ eval x.2.challenges (spartanOuterPoly inst Z x.1) = x.2.value := by
  simp only [outerEndLang, Set.mem_ofPred_eq, language, Sumcheck.rel, Sumcheck.partialSum_self,
    exists_const]

/-- Stage 3 (`innerFoldStep`) is perfectly complete. -/
theorem innerFoldStep_complete (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerFoldStep inst Z).Complete World.plain
      (fun x _ => x ∈ outerEndLang inst Z) (fun y _ => y ∈ innerStartLang inst Z) 0 := by
  intro x _ hx
  have hx' : eval x.2.challenges (spartanOuterPoly inst Z x.1) = x.2.value :=
    (mem_outerEndLang_iff inst Z x).mp hx
  have hacc : innerFoldAccepts x (honestMatEvals inst Z x.2.challenges) := by
    rw [innerFoldAccepts, ← hx']
    simp only [spartanOuterPoly, honestMatEvals, SpartanR1CS.mat, map_mul, map_sub]
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [innerFoldStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun r => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨ite_eq_left hacc, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum
      (spartanInnerPoly inst Z x.2.challenges (r 0) (r 1) (r 2)) Fin.elim0 =
    ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i
  exact partialSum_spartanInnerPoly_zero inst Z x.2.challenges r Fin.elim0

/-- Stage 3 (`innerFoldStep`) is round-by-round sound with error `1 / |F|` via random linear
combination batching (`toOuterMeasure_batchEval_eq`). -/
theorem innerFoldStep_rbrSound (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerFoldStep inst Z).verifier.RbrSound (outerEndLang inst Z) (innerStartLang inst Z)
      (1 / (Fintype.card F : ℝ≥0∞), ()) := by
  refine ⟨fun x p => match p with
    | none => x ∈ outerEndLang inst Z
    | some (v, none) => x ∈ outerEndLang inst Z ∨
        (innerFoldAccepts x v ∧ ∀ i : Fin 3, honestMatEvals inst Z x.2.challenges i = v i)
    | some (v, some (r, _)) => x ∈ outerEndLang inst Z ∨ (innerFoldAccepts x v ∧
        ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i),
    fun _ hx h => hx h, fun x => ⟨fun hS v h => ?_, fun v => ⟨fun hS => ?_, fun r hS hwin => ?_⟩⟩⟩
  · rcases h with hx | ⟨hacc, hveq⟩
    · exact hS hx
    · apply hS; rw [mem_outerEndLang_iff, hacc]
      simp only [spartanOuterPoly, map_mul, map_sub, ← hveq 0, ← hveq 1, ← hveq 2,
        honestMatEvals, SpartanR1CS.mat]
  · change (ProbComp.eval (ProbComp.uniform (Fin 3 → F))).toOuterMeasure
        {r | x ∈ outerEndLang inst Z ∨ (innerFoldAccepts x v ∧
          ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i)} ≤
      1 / (Fintype.card F : ℝ≥0∞)
    have hnotEnd : x ∉ outerEndLang inst Z := fun hx => hS (Or.inl hx)
    by_cases hacc : innerFoldAccepts x v
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hall => hS (Or.inr ⟨hacc, hall⟩)
      have hset : {r : Fin 3 → F | x ∈ outerEndLang inst Z ∨ (innerFoldAccepts x v ∧
            ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i)} =
          {r : Fin 3 → F |
            ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i} :=
        Set.ext fun _ => ⟨fun h => (h.resolve_left hnotEnd).2, fun h => Or.inr ⟨hacc, h⟩⟩
      rw [hset, ProbComp.eval_uniform]
      exact le_of_eq (toOuterMeasure_batchEval_eq
        (eval := fun (p : MvPolynomial (Fin s) F) z => MvPolynomial.eval z p)
        (fun i : Fin 3 => multilinearExtension (matVec (inst.mat i) Z)) x.2.challenges v hi₀)
    · have hset : {r : Fin 3 → F | x ∈ outerEndLang inst Z ∨ (innerFoldAccepts x v ∧
            ∑ i : Fin 3, r i * honestMatEvals inst Z x.2.challenges i = ∑ i : Fin 3, r i * v i)} =
          ∅ := Set.ext fun _ => ⟨fun h => hacc (h.resolve_left hnotEnd).1, False.elim⟩
      simp [hset]
  · obtain ⟨y, ⟨_, hy⟩, hout⟩ := hwin
    change (if innerFoldAccepts x v then some ⟨(x.2.challenges, r),
        ⟨Fin.elim0, ∑ i : Fin 3, r i * v i⟩⟩ else none) = some y at hout
    split_ifs at hout with hacc
    obtain rfl := Option.some.inj hout
    change Sumcheck.partialSum (spartanInnerPoly inst Z x.2.challenges (r 0) (r 1) (r 2))
      Fin.elim0 = ∑ i : Fin 3, r i * v i at hy
    rw [partialSum_spartanInnerPoly_zero] at hy
    exact hS (Or.inr ⟨hacc, hy⟩)

/-! #### Stage 4: Inner Sumcheck (`d = 2`, `s` rounds) -/

/-- **Stage 4 (`innerSumcheckStage`)**: `s` rounds of `Sumcheck.round 2` on `spartanInnerPoly`,
bundled over `(r_x, r)`. -/
@[expose] noncomputable def innerSumcheckStage (inst : SpartanR1CS F s)
    (Z : (Fin s → Bool) → F) :
    Reduction OracleSpec.empty OracleSpec.empty (sumcheckIterSpec F s)
      (InnerStart F s) Unit (InnerEnd F s) Unit :=
  Reduction.bundle (sumcheckSamplers F s) fun θ =>
    Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit)
      (Sumcheck.round 2 (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2))) s

/-- Witness-independent verifier for Stage 4 (`innerSumcheckStage`). -/
@[expose] noncomputable def innerSumcheckVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (s : ℕ) :
    Verifier OracleSpec.empty (sumcheckIterSpec F s) (InnerStart F s) (InnerEnd F s) :=
  Verifier.bundle (sumcheckSamplers F s) fun _ : (Fin s → F) × (Fin 3 → F) =>
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round 2 (0 : MvPolynomial (Fin s) F)) s).verifier

/-- The Stage 4 verifier depends only on `F` and `s` (never on `inst` or `Z`). -/
theorem innerSumcheckStage_verifier (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerSumcheckStage inst Z).verifier = innerSumcheckVerifier F s := by
  simp only [innerSumcheckStage, innerSumcheckVerifier, Reduction.bundle]
  congr 1
  funext θ
  exact verifier_iterate_round_eq 2 _ 0 s

/-- Stage 4 (`innerSumcheckStage`) is perfectly complete. -/
theorem innerSumcheckStage_complete (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerSumcheckStage inst Z).Complete World.plain
      (fun x _ => x ∈ innerStartLang inst Z) (fun y _ => y ∈ innerEndLang inst Z) 0 := by
  have h := Reduction.Complete.bundle
    (smp := sumcheckSamplers F s)
    (R := fun θ : (Fin s → F) × (Fin 3 → F) =>
      Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit)
        (Sumcheck.round 2 (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2))) s)
    (fun θ => samplers_iterate_round 2 _ s)
    (rel₁ := fun θ => Sumcheck.rel (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) 0)
    (rel₂ := fun θ => Sumcheck.rel (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) s)
    (ε := 0)
    fun θ => by
      simpa only [Finset.sum_const_zero] using
        Reduction.Complete.iterate
          (rel := Sumcheck.rel (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)))
          (ε := fun _ => 0) s fun j hj =>
            Sumcheck.round_complete 2 _
              (degreeOf_spartanInnerPoly_le inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) hj
  intro x w hxw
  refine le_trans (le_of_eq (congrArg _ (Set.ext fun r => ?_))) (h x w hxw.choose_spec)
  simp only [Set.mem_ofPred_eq, innerEndLang, language]
  exact not_congr (and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩)

/-- Stage 4 (`innerSumcheckStage`) is round-by-round sound with error `2 / |F|` per round. -/
theorem innerSumcheckStage_rbrSound (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) :
    (innerSumcheckStage inst Z).verifier.RbrSound (innerStartLang inst Z) (innerEndLang inst Z)
      (PerChallenge.iterate (fun _ => ((2 : ℝ≥0∞) / Fintype.card F, ())) s) :=
  Verifier.RbrSound.bundle
    (smp := sumcheckSamplers F s)
    (V := fun θ : (Fin s → F) × (Fin 3 → F) =>
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit)
        (Sumcheck.round 2 (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2))) s).verifier)
    (fun _θ => samplers_iterate_round 2 _ s)
    (L₁ := fun θ => language (Sumcheck.rel (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) 0))
    (L₂ := fun θ => language (Sumcheck.rel (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) s))
    fun θ => Verifier.RbrSound.iterate
      (L := fun j =>
        language (Sumcheck.rel (spartanInnerPoly inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) j))
      s fun _j hj =>
        Sumcheck.round_rbrSound 2 _
          (degreeOf_spartanInnerPoly_le inst Z θ.1 (θ.2 0) (θ.2 1) (θ.2 2)) hj

/-! #### Stage 5: Single `PolyCommitScheme` evaluation of `Z̃(r_y)` -/

/-- Round specification for Stage 5: prover sends a single polynomial commitment opening for
`Z̃(r_y)`. -/
abbrev pcsEvalSpec (F Proof : Type) : Spec :=
  [.prover (PolyCommitScheme.Opening F Proof)
    (OracleInterface.full (PolyCommitScheme.Opening F Proof))]

/-- The combined matrix evaluation factor
`r_A * Ã(r_x, r_y) + r_B * B̃(r_x, r_y) + r_C * C̃(r_x, r_y)` computed by the verifier from `inst`
alone. -/
@[expose] noncomputable def spartanInnerMatrixCoeff (inst : SpartanR1CS F s)
    (rx : Fin s → F) (r : Fin 3 → F) (ry : Fin s → F) : F :=
  r 0 * eval ry (matPartialMLE inst.A rx) +
  r 1 * eval ry (matPartialMLE inst.B rx) +
  r 2 * eval ry (matPartialMLE inst.C rx)

/-- Witness-independent verifier for Stage 5 (`pcsEvalStep`): verifies the single polynomial
commitment opening `(v_Z, π_Z)` against `c_Z` at `r_y` and checks
`e_y = spartanInnerMatrixCoeff inst r_x r r_y * v_Z`. -/
@[expose] noncomputable def pcsEvalVerifier
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (cZ : Commit) :
    Verifier OracleSpec.empty (pcsEvalSpec F Proof) (InnerEnd F s) Unit where
  samplers := ()
  decide := fun ⟨⟨rx, r⟩, claim⟩ _ => do
    let op ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (pcsEvalSpec F Proof))
      (.inr (.inl ()))
    return if PCS.verifyEval cZ claim.challenges op.value op.proof = true ∧
        claim.value = spartanInnerMatrixCoeff inst rx r claim.challenges * op.value
      then some ()
      else none

/-- **Stage 5 (`pcsEvalStep`)**: prover opens the committed multilinear extension
`multilinearExtension Z` at `r_y` using a single `PolyCommitScheme` evaluation opening. -/
@[expose] noncomputable def pcsEvalStep
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (pcsEvalSpec F Proof)
      (InnerEnd F s) Unit Unit Unit where
  prover x _ :=
    pure (show ProbOracleComp OracleSpec.empty
        (PolyCommitScheme.Opening F Proof × (Unit × Unit)) from
      pure (PCS.openEval (multilinearExtension Z) rand x.2.challenges, ((), ())))
  verifier := pcsEvalVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)

omit [Fintype F] [DecidableEq F] in
private lemma eval_spartanInnerPoly_eq (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F)
    (rx : Fin s → F) (r : Fin 3 → F) (ry : Fin s → F) :
    eval ry (spartanInnerPoly inst Z rx (r 0) (r 1) (r 2)) =
      spartanInnerMatrixCoeff inst rx r ry * eval ry (multilinearExtension Z) := by
  simp only [spartanInnerPoly, spartanInnerMatrixCoeff, map_mul, map_add, eval_C]

omit [Fintype F] in
/-- Stage 5 (`pcsEvalStep`) is perfectly complete under `PCS.EvalComplete` and
`PCS.OpenValueCorrect`. -/
theorem pcsEvalStep_complete
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hVal : PCS.OpenValueCorrect)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (pcsEvalStep PCS inst Z rand).Complete World.plain
      (fun x _ => x ∈ innerEndLang inst Z) Accept 0 := by
  intro x _ hx
  obtain ⟨_, hrel⟩ := hx
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_spartanInnerPoly_eq] at hrel
  have hvis : PCS.verifyEval (PCS.commit (multilinearExtension Z) rand) x.2.challenges
      (PCS.openEval (multilinearExtension Z) rand x.2.challenges).value
      (PCS.openEval (multilinearExtension Z) rand x.2.challenges).proof = true :=
    hComp.verifyEval_openEval hVal hValid rand x.2.challenges
  have hvalEq : (PCS.openEval (multilinearExtension Z) rand x.2.challenges).value =
      MvPolynomial.eval x.2.challenges (multilinearExtension Z) :=
    (hVal (multilinearExtension Z) rand x.2.challenges hValid).trans
      (hEval (multilinearExtension Z) x.2.challenges)
  have hchk : PCS.verifyEval (PCS.commit (multilinearExtension Z) rand) x.2.challenges
      (PCS.openEval (multilinearExtension Z) rand x.2.challenges).value
      (PCS.openEval (multilinearExtension Z) rand x.2.challenges).proof = true ∧
      x.2.value = spartanInnerMatrixCoeff inst x.1.1 x.1.2 x.2.challenges *
        (PCS.openEval (multilinearExtension Z) rand x.2.challenges).value :=
    ⟨hvis, by rw [hvalEq, hrel]⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [pcsEvalStep, pcsEvalVerifier, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  exact le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hchk, trivial⟩

omit [Fintype F] in
/-- Stage 5 (`pcsEvalStep`) is round-by-round sound with error `0` under `PCS.EvalComplete` and
`PCS.EvaluationBinding`. -/
theorem pcsEvalStep_rbrSound
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (pcsEvalStep PCS inst Z rand).verifier.RbrSound (innerEndLang inst Z) Set.univ () := by
  refine ⟨fun x _ => x ∈ innerEndLang inst Z, fun x hx h => hx h,
    fun x => ⟨fun hS _ h => hS h, fun op hS ⟨_, _, hout⟩ => ?_⟩⟩
  rcases x with ⟨⟨rx, r⟩, claim⟩
  change (if PCS.verifyEval (PCS.commit (multilinearExtension Z) rand) claim.challenges
        op.value op.proof = true ∧
      claim.value = spartanInnerMatrixCoeff inst rx r claim.challenges * op.value
    then some () else none) = some _ at hout
  split_ifs at hout with hchk
  have hvEq : op.value = MvPolynomial.eval claim.challenges (multilinearExtension Z) :=
    (hBind.eq_eval_of_verifyEval hComp hValid rand claim.challenges hchk.1).trans
      (hEval (multilinearExtension Z) claim.challenges)
  apply hS
  refine ⟨(), ?_⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_spartanInnerPoly_eq, ← hvEq, ← hchk.2]

/-! #### End-to-End Composed Spartan IOP -/

/-- Round specification of the complete 5-stage Spartan R1CS-to-Sumcheck Polynomial IOP. -/
abbrev spartanSpec (F Proof : Type) [Semiring F] (s : ℕ) : Spec :=
  (tauSpec F s ++ sumcheckIterSpec F s) ++
    ((innerFoldSpec F ++ sumcheckIterSpec F s) ++ pcsEvalSpec F Proof)

/-- **Witness-independent Spartan verifier**: depends only on the polynomial commitment scheme
`PCS`, the R1CS instance `inst`, and the commitment `cZ` (never on `Z` or `rand`). -/
@[expose] noncomputable def spartanVerifier
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (cZ : Commit) :
    Verifier OracleSpec.empty (spartanSpec F Proof s) Unit Unit :=
  ((tauStep F s).verifier.append (outerSumcheckVerifier F s)).append
    (((innerFoldVerifier F s).append (innerSumcheckVerifier F s)).append
      (pcsEvalVerifier PCS inst cZ))

/-- **The Spartan R1CS-to-Sumcheck Polynomial IOP** ([Setty2020], CRYPTO 2020): sequential
composition of outer `τ` zero-check, degree-3 outer sumcheck, random linear fold, degree-2 inner
sumcheck, and single `PolyCommitScheme` opening of `Z̃(r_y)`. -/
@[expose] noncomputable def spartanIOP
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (spartanSpec F Proof s) Unit Unit Unit Unit :=
  ((tauStep F s).append (outerSumcheckStage inst Z)).append
    (((innerFoldStep inst Z).append (innerSumcheckStage inst Z)).append
      (pcsEvalStep PCS inst Z rand))

/-- The verifier of `spartanIOP PCS inst Z rand` is identically `spartanVerifier` on the commitment
`PCS.commit (multilinearExtension Z) rand`, independent of `Z` and `rand`. -/
theorem spartanIOP_verifier_eq
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand) :
    (spartanIOP PCS inst Z rand).verifier =
      spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand) := by
  simp only [spartanIOP, spartanVerifier, Reduction.append, outerSumcheckStage_verifier,
    innerFoldStep_verifier, innerSumcheckStage_verifier, pcsEvalStep]

/-- Per-challenge round-by-round soundness error profile of `spartanIOP`. -/
@[expose] noncomputable def spartanRbrError (F Proof : Type) [Field F] [Fintype F] (s : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞) (spartanSpec F Proof s) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      ((s : ℝ≥0∞) / Fintype.card F, ())
      (PerChallenge.iterate (fun _ => ((3 : ℝ≥0∞) / Fintype.card F, ())) s))
    (PerChallenge.append _ _
      (PerChallenge.append _ _
        (1 / (Fintype.card F : ℝ≥0∞), ())
        (PerChallenge.iterate (fun _ => ((2 : ℝ≥0∞) / Fintype.card F, ())) s))
      ())

omit [DecidableEq F] in
private lemma sum_spartanRbrError :
    PerChallenge.sum (spartanSpec F Proof s) (spartanRbrError F Proof s) =
      ((6 * s + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [spartanRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

/-- **Completeness of Spartan IOP** ([Setty2020], CRYPTO 2020): when `inst.Sat Z`, the honest
prover convinces `spartanVerifier` with probability `1` (failure probability `0`). -/
theorem spartanIOP_complete
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hVal : PCS.OpenValueCorrect)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (spartanIOP PCS inst Z rand).Complete World.plain (fun _ _ => inst.Sat Z) Accept 0 := by
  have h12 := (tauStep_complete inst Z).append (outerSumcheckStage_complete inst Z)
  have h34 := (innerFoldStep_complete inst Z).append (innerSumcheckStage_complete inst Z)
  have h345 := h34.append (pcsEvalStep_complete PCS hEval hComp hVal inst Z rand hValid)
  have hAll := h12.append h345
  unfold spartanIOP
  simpa only [add_zero] using hAll

/-- **Round-by-round soundness of Spartan IOP**: the verifier `spartanVerifier` is round-by-round
sound with per-challenge errors `s/|F|`, `3/|F|` (`s` times), `1/|F|`, `2/|F|` (`s` times). -/
theorem spartanIOP_rbrSound
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).RbrSound
      {_u : Unit | inst.Sat Z} Set.univ (spartanRbrError F Proof s) := by
  rw [← spartanIOP_verifier_eq PCS inst Z rand]
  exact ((tauStep_rbrSound inst Z).append (outerSumcheckStage_rbrSound inst Z)).append
    (((innerFoldStep_rbrSound inst Z).append (innerSumcheckStage_rbrSound inst Z)).append
      (pcsEvalStep_rbrSound PCS hEval hComp hBind inst Z rand hValid))

/-- **Soundness of Spartan IOP (`ℝ≥0∞` form)** ([Setty2020], CRYPTO 2020): against every prover
strategy, an unsatisfying committed witness `Z` is accepted with probability at most
`(6 * s + 1) / |F|`. -/
theorem spartanIOP_sound
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) :
    (spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).Sound
      (oP := OracleSpec.empty) World.plain {_u : Unit | inst.Sat Z} Set.univ
      (((6 * s + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  rw [← sum_spartanRbrError (F := F) (Proof := Proof) (s := s)]
  exact (spartanIOP_rbrSound PCS hEval hComp hBind inst Z rand hValid).sound

/-- **Soundness of Spartan IOP (real-valued bound)** ([Setty2020], CRYPTO 2020): if
`¬ inst.Sat Z`, every prover strategy convinces `spartanVerifier` with probability at most
`(6 * s + 1 : ℝ) / Fintype.card F` (outer `τ` `s/|F|` + outer sumcheck `3s/|F|` + inner linear fold
`1/|F|` + inner sumcheck `2s/|F|`). -/
theorem spartanIOP_sound_le
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (Z : (Fin s → Bool) → F) (rand : Rand)
    (hValid : PCS.ValidPoly (multilinearExtension Z)) (hUnsat : ¬ inst.Sat Z) {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSpec F Proof s) α)) :
    ((World.plain.eval
        ((spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).execute
          () P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤
      (6 * s + 1 : ℝ) / Fintype.card F := by
  have hsnd := spartanIOP_sound PCS hEval hComp hBind inst Z rand hValid () hUnsat α P
  have hset : {r : Execution (spartanSpec F Proof s) Unit α | r.output = some ()} =
      {r | ∃ x' ∈ (Set.univ : Set Unit), r.output = some x'} := by
    ext r
    exact ⟨fun h => ⟨(), trivial, h⟩, fun ⟨⟨⟩, _, h⟩ => h⟩
  rw [hset]
  ennreal_to_real at hsnd
  exact hsnd.trans_eq (by push_cast; rfl)

/-- **Soundness on unsatisfiable R1CS instances**: if `inst` admits no satisfying witness, then for
every valid committed witness `(Z, rand)` and every prover strategy `P`, the acceptance probability
is at most `(6 * s + 1 : ℝ) / Fintype.card F`. -/
theorem spartanIOP_sound_of_unsat
    (PCS : PolyCommitScheme (MvPolynomial (Fin s) F) Rand (Fin s → F) F Commit Proof)
    (hEval : ∀ p z, PCS.eval p z = MvPolynomial.eval z p)
    (hComp : PCS.EvalComplete) (hBind : PCS.EvaluationBinding)
    (inst : SpartanR1CS F s) (hNoSat : ¬ ∃ Z, inst.Sat Z)
    (Z : (Fin s → Bool) → F) (rand : Rand) (hValid : PCS.ValidPoly (multilinearExtension Z))
    {α : Type}
    (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (spartanSpec F Proof s) α)) :
    ((World.plain.eval
        ((spartanVerifier PCS inst (PCS.commit (multilinearExtension Z) rand)).execute
          () P)).toOuterMeasure
      {r | r.output = some ()}).toReal ≤
      (6 * s + 1 : ℝ) / Fintype.card F :=
  spartanIOP_sound_le PCS hEval hComp hBind inst Z rand hValid (fun h => hNoSat ⟨Z, h⟩) P

end SpartanIOP

end Cslib.Crypto.Protocols.Spartan
