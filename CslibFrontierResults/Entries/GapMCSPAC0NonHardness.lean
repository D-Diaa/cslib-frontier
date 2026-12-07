/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.MCSP.AC0NonHardness

/-!
# Collected results: Unconditional non-hardness of `GapMCSP` under restricted `AC⁰` oracle circuits
-/

register_result "gap-mcsp-ac0-oracle-non-hardness" where
  title := "Unconditional non-hardness of GapMCSP for PARITY under constant-query adaptive and \
    sub-cube-root non-adaptive AC⁰ oracle circuits"
  topic := "meta-complexity"
  sources := [
    { paper := AllenderIlangoVafa2021, theorem := unverified, locator := unverified },
    { paper := Hastad1986, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.MCSP.not_exists_adaptive_constQuery_quasipoly_AC0_parity_to_gapMCSP,
    Cslib.MCSP.not_exists_adaptive_constQuery_AC0_parity_to_gapMCSP_shannon,
    Cslib.MCSP.not_exists_nonAdaptive_cubeRootQuery_AC0_parity_to_gapMCSP,
    Cslib.MCSP.not_exists_adaptive_constQuery_smallArity_AC0_parity_to_oracle
  ]
  corollaries := [
    Cslib.MCSP.exists_validGapMCSPOracle_not_computes_parity_adaptive,
    Cslib.MCSP.exists_validGapMCSPOracle_not_computes_parity_nonAdaptive
  ]
  review := .recorded
  scope := "Original variants after AllenderIlangoVafa2021 proved via Håstad's switching lemma \
    (Hastad1986) for non-uniform constant-depth unbounded fan-in oracle circuits \
    (Circuit Unbounded.extSignature n 1) with query count measured by total oracle gates \
    (Program.cost oracleGateWeight) and De Morgan circuit-size GapMCSP[s₁, s₂] with additive gap \
    s₂ m - s₁ m ≥ 2 ^ m / (m + 1) ^ a (including the Shannon regime s₁ m ≤ 2 ^ m / (10 * m), \
    s₂ m = 2 ^ m / (5 * m)). Rules out computing PARITY by O(1)-oracle-gate adaptive \
    quasipolynomial AC⁰ circuits and by non-adaptive q(n)^3 ≤ n oracle-gate quasipolynomial AC⁰ \
    circuits relative to every valid GapMCSP oracle, plus an oracle-generic small-arity (M^2 ≤ n) \
    collapse."
