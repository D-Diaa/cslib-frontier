/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PKE.MicciancioPeikertCCA
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for Micciancio–Peikert trapdoor CCA1/CCA2 encryption

Instantiates `MP12Params.Valid` at concrete parameters `n = 2`, `f = X ^ 2 + X + 1`, `w = 10`,
`mbar = 1`, `B_R = 1`, `B_e = 1`, `B₁ = 100`, verifies `mp12_correct` (probability `1`
encryption/decryption roundtrip), checks `mp12_punctured_decrypt_eq` at distinct tags
`![1, 0] ≠ ![0, 1]`, and verifies that the smudging term `smudgingBound 2 10 1 1 1 100` equals
`20 / 201 < 1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.MP12
  Cslib.Crypto.LWE.Trapdoor Cslib.Probability Polynomial
open scoped NNReal

private theorem natDegree_X_sq_add_X_add_one : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_X_sq_add_X_add_one]
    decide
  · intro x
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

private noncomputable def exampleParams : MP12Params 2 1 10 where
  f := X ^ 2 + X + 1
  Be := 1
  B1 := 100
  trapS := sampleTrapdoorMatrix 1 2 10 1
  ebarS := sampleBox (Fin 1) 1
  e0S := (fun e => e ()) <$> sampleBox Unit 1

private theorem exampleParams_valid : exampleParams.Valid 1 where
  hw := by norm_num
  irreducible := irreducible_X_sq_add_X_add_one
  natDegree := natDegree_X_sq_add_X_add_one
  trap_le R hR := (mem_support_sampleTrapdoorMatrix_iff 1 2 10 1 R).mp hR
  ebar_le _ he := natAbs_le_of_mem_support_sampleBox he
  e0_le e he := by
    simp only [exampleParams, ProbComp.eval_map, PMF.support_map, Set.mem_image] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact natAbs_le_of_mem_support_sampleBox hx ()
  margin := by norm_num [exampleParams]
  margin_e := by norm_num [exampleParams]

/-- Exact encryption/decryption roundtrip for the concrete parameters (`n = 2`, `mbar = 1`,
`w = 10`, `B_R = 1`, `B_e = 1`, `B₁ = 100`), with probability `1`. -/
example (Abar : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 10)))
    {R : Matrix (Fin 1) (Fin 2 × Fin 10) ℤ} (hR : R ∈ (ProbComp.eval exampleParams.trapS).support)
    (uvec : Fin 2 → ZMod (2 ^ 10)) {u : Fin 2 → ZMod 2} (hu : u ≠ 0) (μ : Bool) :
    ProbComp.eval (mp12Decrypt exampleParams R ⟨taggedMatrix 10 Abar R 0, uvec⟩ u <$>
      mp12Encrypt exampleParams ⟨taggedMatrix 10 Abar R 0, uvec⟩ u μ) = PMF.pure (some μ) :=
  mp12_correct exampleParams exampleParams_valid Abar hR uvec hu μ

/-- Concrete punctured-decryption witness: at `n = 2`, `f = X ^ 2 + X + 1`, `w = 10`, for distinct
tags `u = ![1, 0] ≠ ![0, 1] = u*`, punctured trapdoor decryption agrees with ideal decryption on
every ciphertext `ct` (valid or malformed). -/
example (Abar : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 10)))
    {R : Matrix (Fin 1) (Fin 2 × Fin 10) ℤ} (hR : R ∈ (ProbComp.eval exampleParams.trapS).support)
    (uvec : Fin 2 → ZMod (2 ^ 10)) (ct : CtBody 2 1 10) :
    let ustar : Fin 2 → ZMod 2 := ![0, 1]
    let u : Fin 2 → ZMod 2 := ![1, 0]
    mp12DecryptWith exampleParams (-frdMatrix 10 exampleParams.f ustar) R
        ⟨taggedMatrix 10 Abar R (-frdMatrix 10 exampleParams.f ustar), uvec⟩ u ct =
      mp12IdealDecrypt exampleParams
        ⟨taggedMatrix 10 Abar R (-frdMatrix 10 exampleParams.f ustar), uvec⟩ u ct :=
  mp12_punctured_decrypt_eq exampleParams exampleParams_valid Abar R uvec
    (exampleParams_valid.trap_le R hR) (by decide : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1]) ct

/-- Concrete regime check: at `n = 2`, `w = 10`, `mbar = 1`, `B_R = 1`, `B_e = 1`, `B₁ = 100`,
the interval-smudging bound evaluates to `20 / 201 < 1`. -/
example : (smudgingBound 2 10 1 1 1 100 : ℝ) = 20 / 201 ∧
    (smudgingBound 2 10 1 1 1 100 : ℝ) < 1 := by
  simp only [smudgingBound, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_one]
  norm_num
