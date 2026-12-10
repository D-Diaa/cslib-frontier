/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GPVIBE
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for GPV '08 Dual-Regev IBE

Exercises:
* Concrete non-vacuous MP12–GPV IBE instantiation (`witness_gpvIBE_params`): `n = 2, mbar = 4,
  w = 13, η_R = 1` (`m = 30`), `bound = 26`, `η = 2`, proving `SamplesShortPreimages 26`,
  `IBE.Correct`, and `DualRegev.hidingError 2 30 13 = 1 / 4 < 1`.
* Small-parameter decryption margin (`witness_gpvIBE_small_margin`):
  `4 * (4 * (4 * 2) + 2) < 2 ^ 12`.
* Pigeonhole lower bound (`witness_gpvIBE_pigeonhole_bound`): `2 ^ (w * n) ≤ (2 * bound + 1) ^ m`.
* Concrete `(1, 1)`-query-bounded adaptive ROM adversary and two-vector `ProbComp` sampler
  exercising `gpvIBE_ind_id_cpa_advantage_le` with `gpvIBELWEProb`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVIBE Cslib.Crypto.GPVSignature
open Cslib.Crypto.LWE.Trapdoor Cslib.Probability
open scoped NNReal _root_.Matrix

/-- **Concrete Non-Vacuous MP12–GPV IBE Witness**: at `n = 2, mbar = 4, w = 13, η_R = 1`
(giving `m = 4 + 2 * 13 = 30`), `bound = 26`, `η = 2`, the concrete trapdoor `gpvMPTrapdoor`
unconditionally satisfies `SamplesShortPreimages 26`, `(gpvIBE T 2 H).Correct` (margin
`4 * (30 * (26 * 2) + 2) = 6248 < 8192 = 2 ^ 13`), and non-trivial hiding error
`DualRegev.hidingError 2 30 13 = 1 / 4 < 1`. -/
private theorem witness_gpvIBE_params {ID : Type} (H : ID → Fin 2 → ZMod (2 ^ 13))
    (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : 0 < N) :
    let T := gpvMPTrapdoor 2 4 13 1 26 N hN s hs
    T.SamplesShortPreimages 26 ∧
    (gpvIBE T 2 H).Correct ∧
    DualRegev.hidingError 2 30 13 = (1 : ℝ≥0) / 4 ∧
    DualRegev.hidingError 2 30 13 < 1 := by
  intro T
  have hshort : T.SamplesShortPreimages 26 :=
    gpvMPTrapdoor_samplesShortPreimages 2 4 13 1 26 N hN s hs (by decide)
  have hcorr : (gpvIBE T 2 H).Correct :=
    gpvIBE_correct T H (by decide) hshort (by decide)
  have hhid : DualRegev.hidingError 2 30 13 = (1 : ℝ≥0) / 4 := by
    apply NNReal.eq
    have hcoe : (DualRegev.hidingError 2 30 13 : ℝ) =
        Real.sqrt ((2 : ℝ) ^ (13 * 2) / (2 : ℝ) ^ 30) := by simp [DualRegev.hidingError]
    rw [hcoe]
    have hq : (2 : ℝ) ^ (13 * 2) / (2 : ℝ) ^ 30 = ((1 : ℝ) / 4) ^ 2 := by norm_num
    rw [hq, Real.sqrt_sq (by positivity)]
    norm_num
  refine ⟨hshort, hcorr, hhid, ?_⟩
  rw [hhid]
  norm_num

/-- **Small-Parameter Decryption Margin Witness (`n = 2, m = 4, w = 12, bound = 4, η = 2`)**:
verifies `4 * (4 * (4 * 2) + 2) = 136 < 4096 = 2 ^ 12`, instantiates `gpvIBE_correct` for any
trapdoor with `bound = 4`, and certifies concrete zero-error Dual-Regev decryption for an explicit
`bound = 4` secret key. -/
private theorem witness_gpvIBE_small_margin {Trapdoor ID : Type}
    (T : GPVTrapdoor 2 4 12 Trapdoor) (H : ID → Fin 2 → ZMod (2 ^ 12))
    (hT : T.SamplesShortPreimages 4) :
    4 * (4 * (4 * 2) + 2) < 2 ^ 12 ∧
    (gpvIBE T 2 H).Correct ∧
    (∀ (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 12))) (μ : Bool)
      (s : Fin 2 → ZMod (2 ^ 12)) (x : Fin 4 → ℤ) (x₀ : ℤ),
      (∀ i, (x i).natAbs ≤ 2) → x₀.natAbs ≤ 2 →
      DualRegev.decrypt (fun _ : Fin 4 => (4 : ℤ))
        (DualRegev.encryptWithCoins (DualRegev.publicKeyOf A (fun _ => 4)) μ s x x₀) = μ) := by
  have hm : 4 * (4 * (4 * 2) + 2) < 2 ^ 12 := by decide
  refine ⟨hm, gpvIBE_correct T H (by decide) hT hm, fun A μ s x x₀ hx hx₀ => ?_⟩
  exact DualRegev.decrypt_encryptWithCoins A (fun _ => 4) μ s x x₀ (by decide)
    (fun _ => by decide) hx hx₀ hm

/-- **Pigeonhole Lower Bound for Universal Short Preimage Sampling**: any inhabited `GPVTrapdoor`
satisfying `SamplesShortPreimages bound` must map `[-bound, bound]^m` surjectively onto
`(ZMod (2 ^ w))^n`, hence `2 ^ (w * n) ≤ (2 * bound + 1) ^ m`. -/
private theorem witness_gpvIBE_pigeonhole_bound {n m w bound : ℕ} {Trapdoor : Type}
    (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound)
    (hsupp : (ProbComp.eval T.trapGen).support.Nonempty) :
    2 ^ (w * n) ≤ (2 * bound + 1) ^ m := by
  obtain ⟨keys, hkeys⟩ := hsupp
  let box : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun _ : Fin m => Finset.Icc (-(bound : ℤ)) (bound : ℤ)
  have hmem_box (e : Fin m → ℤ) : e ∈ box ↔ ∀ i, (e i).natAbs ≤ bound := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    exact forall_congr' fun i => by omega
  have hsurj : Function.Surjective (fun e : box => DualRegev.castVector w e.val ᵥ* keys.1) := by
    intro u
    obtain ⟨e, he⟩ := (ProbComp.eval (T.samplePre keys.2 u)).support_nonempty
    obtain ⟨hu, hshort⟩ := hT keys hkeys u e he
    exact ⟨⟨e, (hmem_box e).mpr hshort⟩, hu⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  have hcard_u : Fintype.card (Fin n → ZMod (2 ^ w)) = 2 ^ (w * n) := by
    simp [ZMod.card, pow_mul]
  have hcard_b : Fintype.card box = (2 * bound + 1) ^ m := by
    rw [Fintype.card_coe]
    have hcard_Icc : (Finset.Icc (-(bound : ℤ)) (bound : ℤ)).card = 2 * bound + 1 := by
      rw [Int.card_Icc]; omega
    simp [box, Fintype.card_piFinset, hcard_Icc]
  rwa [hcard_u, hcard_b] at hle

private noncomputable def twoVecIBEPreProg : ProbComp (Fin (1 + 1 * 2) → ℤ) := do
  let b ← ProbComp.uniform Bool
  return fun i : Fin (1 + 1 * 2) =>
    if b then (if i.val = 0 then 1 else if i.val = 1 then 0 else -1)
    else (if i.val = 1 then 1 else 0)

private noncomputable def sampleConcreteIBEAdv :
    GPVIBEAdversary 1 (1 + 1 * 2) 2 (Fin 2) where
  choose _ := do
    let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 (1 + 1 * 2) 2 (Fin 2)) (Sum.inr 0)
    return ((1, false, true), [])
  guess _ _ := do
    let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 (1 + 1 * 2) 2 (Fin 2)) (Sum.inl 0)
    return false

private theorem sampleConcreteIBEAdv_queryBounded :
    sampleConcreteIBEAdv.QueryBounded 1 1 := by
  refine ⟨fun _ => ?_, fun _ _ => ?_⟩
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inr (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inl (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0

example (s : ℝ) (hs : 0 < s) {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo
      ((ProbComp.eval (gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs).trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2)))) ε_keyGen)
    (hpre : ∀ keys ∈
        (ProbComp.eval (gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs).trapGen).support, ∀ u,
      CloseTo
        (ProbComp.eval
          ((gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs).samplePre keys.2 u))
        (gpvCondPre (ProbComp.eval twoVecIBEPreProg) keys.1 u) ε_pre)
    (hsyn : ∀ A : _root_.Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2)),
      CloseTo (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (gpvSyndromeDist (ProbComp.eval twoVecIBEPreProg) A) ε_syn) :
    Game.advantage (gpvIBEGame (gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs) 1
        sampleConcreteIBEAdv false)
      (gpvIBEGame (gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs) 1
        sampleConcreteIBEAdv true) ≤
      2 * ε_keyGen +
      2 * ((1 + 1 : ℕ) : ℝ≥0) * ε_pre +
      2 * ((1 + 1 + 1 : ℕ) : ℝ≥0) * ε_syn +
      ((1 + 1 : ℕ) : ℝ≥0) *
        (2 * ε_syn + 2 * gpvIBELWEProb 1 1 (ProbComp.eval twoVecIBEPreProg) sampleConcreteIBEAdv) :=
  gpvIBE_ind_id_cpa_advantage_le (gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs)
    (ProbComp.eval twoVecIBEPreProg) sampleConcreteIBEAdv sampleConcreteIBEAdv_queryBounded
    hkey hpre hsyn
