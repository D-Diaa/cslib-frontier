/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform
import Mathlib.Tactic.NormNum

/-!
# Tests for ML-KEM (`MLKEMTransform`) Concrete ROM IND-CCA2 Security

1. `MLKEMROQuery.dispatch` challenge-ciphertext puncturing at `ch.cStar`.
2. A concrete `(qG = 1, qJ = 1)` adversary making one `G`, one `J`, and one punctured `decaps`
   query satisfies `MLKEMRandomizedROAdversary.QueryBounds` and instantiates
   `mlkem_concrete_indcca2_le` on `mlkem768`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLKEMFOTransform

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols

private instance : NeZero mlkem768.q := ⟨by decide⟩

example {M Hk Z CT R K : Type} [DecidableEq CT] (G : M × Hk → Option (K × R))
    (J : Z × CT → Option K) (decaps : CT → Option (Option K)) (cStar : CT) :
    MLKEMROQuery.dispatch G J decaps cStar (.decaps cStar) = some none := by
  simp [MLKEMROQuery.dispatch]

private noncomputable def probeAdv :
    MLKEMRandomizedROAdversary (PublicKey mlkem768) (Fin mlkem768.n → Bool) (Coins mlkem768)
      (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext mlkem768) (Fin 256 → Bool) where
  Coins := Unit
  coins := pure ()
  run := fun () ch => do
    let _ ← OracleComp.query (spec := MLKEMROResp (Coins mlkem768) (Fin 256 → Bool))
      (.G (fun _ => false, fun _ => false))
    let _ ← OracleComp.query (spec := MLKEMROResp (Coins mlkem768) (Fin 256 → Bool))
      (.J (fun _ => false, ch.ct))
    let r ← OracleComp.query (spec := MLKEMROResp (Coins mlkem768) (Fin 256 → Bool))
      (.decaps ch.ct)
    return r.isNone

private theorem probeAdv_queryBounds : probeAdv.QueryBounds 1 1 := by
  intro () ch
  refine ⟨?_, ?_⟩ <;>
  · refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)

example (H : PublicKey mlkem768 → Fin 256 → Bool) :
    let pke := toExplicitCoinPKE mlkem768
    let S : FujisakiOkamoto.Scheme (PublicKey mlkem768) (SecretKey mlkem768)
      (Fin mlkem768.n → Bool) (Coins mlkem768) (Ciphertext mlkem768) (Fin 256 → Bool) :=
      ⟨pke, ProbComp.uniform (Fin mlkem768.n → Bool), ProbComp.uniform (Fin 256 → Bool)⟩
    let cred := S.romCpaReduction (mlkemToFoAdversary pke.encDet pke.sampleCoins
      (ProbComp.uniform (Fin 256 → Bool)) H probeAdv)
    let cbdS := ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q mlkem768.η₁)
    let cbdE := ProbComp.eval (sampleVecCBD (mlkem768.k + 1) mlkem768.n mlkem768.q mlkem768.η₂)
    (mlkemIndCcaRomAdvantage pke (ProbComp.uniform (Fin mlkem768.n → Bool))
        (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H probeAdv : ℝ) ≤
      2 * ((ModuleLWE.advantage cbdS cbdS (mlweKeyReduction mlkem768 cred false) : ℝ) +
        ModuleLWE.advantage cbdS cbdE (mlweReduction mlkem768 cred false) +
        ModuleLWE.advantage cbdS cbdS (mlweKeyReduction mlkem768 cred true) +
        ModuleLWE.advantage cbdS cbdE (mlweReduction mlkem768 cred true)) +
        2 * ((1 : ℕ) : ℝ) / 2 ^ 256 + 4 * ((1 : ℕ) : ℝ) / 2 ^ mlkem768.n +
        2 * ((2 * 1 + 1 : ℕ) : ℝ) * mlkemDeltaBound mlkem768 310 415 :=
  mlkem_concrete_indcca2_le mlkem768 H probeAdv probeAdv_queryBounds (B := 831) (B₁ := 310)
    (B₂ := 415) (by decide) (by norm_num [mlkem768, roundDiv]) (by norm_num) (by norm_num)

end CslibFrontierTests.Crypto.MLKEMFOTransform
