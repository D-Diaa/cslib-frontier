/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GPVIBE
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Uniform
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
* Concrete `(n = 1, m = 6, w = 1, η = 1)` adaptive ROM IND-ID-CPA witness
  (`witness_gpvIBE_ind_id_cpa`): `(1, 1)`-query-bounded adversary `sampleConcreteIBEAdv` and
  concrete trapdoor/sampler `concreteIBETrapdoor` / `concreteIBED` exercising
  `gpvIBE_ind_id_cpa_advantage_le` with `hkey` (`1 / 64`), `hpre` (`0`), `hsyn` (`1 / 64`),
  `QueryBounded 1 1`, and `SamplesShortPreimages 1` all discharged by proof and total additive
  statistical slack `3 / 16 < 1`.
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

private def concreteIBEPickOne (A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))) : Fin 6 :=
  if A 0 0 = 1 then 0
  else if A 1 0 = 1 then 1
  else if A 2 0 = 1 then 2
  else if A 3 0 = 1 then 3
  else if A 4 0 = 1 then 4
  else 5

private theorem concreteIBEPickOne_eq_one {A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))}
    (hne : A ≠ 0) : A (concreteIBEPickOne A) 0 = 1 := by
  have hcases : ∀ z : ZMod (2 ^ 1), z = 0 ∨ z = 1 := by decide
  have hex : ∃ i, A i 0 = 1 := by
    by_contra h
    apply hne
    ext i j
    fin_cases j
    rcases hcases (A i 0) with h0 | h1
    · exact h0
    · exact absurd ⟨i, h1⟩ h
  obtain ⟨i, hi⟩ := hex
  unfold concreteIBEPickOne
  split_ifs <;> first | assumption | (fin_cases i <;> simp_all)

private def concreteIBERepair (A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))) :
    _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)) :=
  if A = 0 then fun i _ => if i = 0 then 1 else 0 else A

private theorem concreteIBERepair_ne_zero (A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))) :
    concreteIBERepair A ≠ 0 := by
  by_cases h : A = 0
  · intro heq
    have h0 := congrFun (congrFun heq 0) 0
    simp [concreteIBERepair, h] at h0
  · simp [concreteIBERepair, h]

private def concreteIBEFill (A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))
    (u : Fin 1 → ZMod (2 ^ 1)) (v : Fin 6 → ZMod (2 ^ 1)) : Fin 6 → ZMod (2 ^ 1) :=
  let i₀ := concreteIBEPickOne A
  let rest := ∑ i ∈ Finset.univ.erase i₀, v i * A i 0
  Function.update v i₀ (u 0 - rest)

private def concreteIBEIntOf (v : Fin 6 → ZMod (2 ^ 1)) : Fin 6 → ℤ :=
  fun i => ((v i).val : ℤ)

private theorem concreteIBEFill_syndrome {A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))}
    (hne : A ≠ 0) (u : Fin 1 → ZMod (2 ^ 1)) (v : Fin 6 → ZMod (2 ^ 1)) :
    gpvSyndromeOf A (concreteIBEIntOf (concreteIBEFill A u v)) = u := by
  have hone := concreteIBEPickOne_eq_one hne
  funext j
  fin_cases j
  simp only [Fin.zero_eta, Fin.isValue]
  set i₀ := concreteIBEPickOne A
  set rest := ∑ i ∈ Finset.univ.erase i₀, v i * A i 0
  have hcast : castVector 1 (concreteIBEIntOf (concreteIBEFill A u v)) = concreteIBEFill A u v := by
    funext i
    simp [castVector, concreteIBEIntOf]
  rw [gpvSyndromeOf, hcast, _root_.Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun i => concreteIBEFill A u v i * A i 0)
    (Finset.mem_univ i₀)]
  have hsum : (∑ i ∈ Finset.univ.erase i₀, concreteIBEFill A u v i * A i 0) = rest := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [concreteIBEFill, i₀, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hsum]
  simp only [concreteIBEFill, i₀, rest, Function.update_self, hone, mul_one]
  ring

private noncomputable def concreteIBETrapdoor :
    GPVTrapdoor 1 6 1 (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))) where
  trapGen := do
    let A ← LWE.sampleMatrix 6 1 1
    return (concreteIBERepair A, concreteIBERepair A)
  samplePre A u := do
    let v ← LWE.sampleVector 6 1
    return concreteIBEIntOf (concreteIBEFill A u v)

private theorem concreteIBETrapdoor_short :
    concreteIBETrapdoor.SamplesShortPreimages 1 := by
  intro keys hkeys u e he
  supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  supp_cases he [concreteIBETrapdoor, LWE.eval_sampleVector] with ⟨v, -, rfl⟩
  refine ⟨?_, fun i => ?_⟩
  · simpa [gpvSyndromeOf] using concreteIBEFill_syndrome (concreteIBERepair_ne_zero A) u v
  · have hlt : (concreteIBEFill (concreteIBERepair A) u v i).val < 2 := ZMod.val_lt _
    simp only [concreteIBEIntOf]
    omega

private noncomputable def concreteIBED : PMF (Fin 6 → ℤ) :=
  (PMF.uniformOfFintype (Fin 6 → ZMod (2 ^ 1))).map concreteIBEIntOf

private theorem concreteIBEJoint_eq {A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))}
    (hne : A ≠ 0) :
    gpvJointDist concreteIBED A =
      (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).bind fun u =>
        (ProbComp.eval (concreteIBETrapdoor.samplePre A u)).map (u, ·) := by
  have hone := concreteIBEPickOne_eq_one hne
  let i₀ := concreteIBEPickOne A
  let ψ :
      ((Fin 1 → ZMod (2 ^ 1)) × (Fin 6 → ZMod (2 ^ 1))) ≃
        ((Fin 1 → ZMod (2 ^ 1)) × (Fin 6 → ZMod (2 ^ 1))) :=
    { toFun := fun p => (fun _ => p.2 i₀, concreteIBEFill A p.1 p.2)
      invFun := fun q => (fun _ => ∑ i, q.2 i * A i 0, Function.update q.2 i₀ (q.1 0))
      left_inv := fun ⟨u, v⟩ => by
        ext j
        · fin_cases j
          simpa [gpvSyndromeOf, castVector, concreteIBEIntOf, _root_.Matrix.vecMul, dotProduct]
            using congrFun (concreteIBEFill_syndrome hne u v) 0
        · simp only [concreteIBEFill, i₀]
          by_cases hj : j = i₀
          · subst hj
            simp
          · simp
      right_inv := fun ⟨x, w⟩ => by
        ext j
        · fin_cases j
          simp [i₀]
        · by_cases hj : j = i₀
          · subst hj
            have hsum :
                (∑ i ∈ Finset.univ.erase i₀, Function.update w i₀ (x 0) i * A i 0) =
                  ∑ i ∈ Finset.univ.erase i₀, w i * A i 0 :=
              Finset.sum_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
            simp only [concreteIBEFill, i₀, Function.update_self, hsum]
            rw [← Finset.add_sum_erase Finset.univ (fun i => w i * A i 0) (Finset.mem_univ i₀),
              hone, mul_one]
            ring
          · simp [concreteIBEFill, i₀, hj] }
  symm
  calc
    (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).bind (fun u =>
        (ProbComp.eval (concreteIBETrapdoor.samplePre A u)).map (u, ·))
      = (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).bind (fun u =>
          (PMF.uniformOfFintype (Fin 6 → ZMod (2 ^ 1))).map fun w =>
            (u, concreteIBEIntOf (concreteIBEFill A u w))) := by
          congr 1
          funext u
          simp [concreteIBETrapdoor, LWE.eval_sampleVector, PMF.map_comp, Function.comp_def]
    _ = (PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 1)) × (Fin 6 → ZMod (2 ^ 1)))).map
          (fun p => (p.1, concreteIBEIntOf (concreteIBEFill A p.1 p.2))) :=
          PMF.uniformOfFintype_bind_map _
    _ = ((PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 1)) × (Fin 6 → ZMod (2 ^ 1)))).map ψ).map
          (fun q => (gpvSyndromeOf A (concreteIBEIntOf q.2), concreteIBEIntOf q.2)) := by
          rw [PMF.map_comp]
          congr 1
          funext p
          exact Prod.ext (concreteIBEFill_syndrome hne p.1 p.2).symm rfl
    _ = (PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 1)) × (Fin 6 → ZMod (2 ^ 1)))).map
          (fun q => (gpvSyndromeOf A (concreteIBEIntOf q.2), concreteIBEIntOf q.2)) := by
          rw [PMF.uniformOfFintype_map_equiv]
    _ = ((PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 1)) × (Fin 6 → ZMod (2 ^ 1)))).map
          Prod.snd).map (fun v => (gpvSyndromeOf A (concreteIBEIntOf v), concreteIBEIntOf v)) := by
          rw [PMF.map_comp]
          rfl
    _ = gpvJointDist concreteIBED A := by
          rw [PMF.uniformOfFintype_prod_map_snd]
          simp [gpvJointDist, concreteIBED, PMF.map_comp, Function.comp_def]

private theorem concreteIBESyndrome_eq_uniform {A : _root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))}
    (hne : A ≠ 0) :
    gpvSyndromeDist concreteIBED A = PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)) := by
  rw [gpvSyndromeDist, concreteIBEJoint_eq hne, PMF.map_bind]
  calc
    (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).bind (fun u =>
        ((ProbComp.eval (concreteIBETrapdoor.samplePre A u)).map (u, ·)).map Prod.fst)
      = (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).bind PMF.pure := by
          congr 1 with u : 1
          rw [PMF.map_comp]
          exact PMF.map_const _ _
    _ = PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)) := PMF.bind_pure _

private theorem concreteIBE_hkey :
    CloseTo ((ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))) (1 / 64 : ℝ≥0) := by
  refine Game.closeTo_iff_forall_advantage_map_le.mpr fun f => ?_
  have hL : ((ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst).map f =
      (PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
        PMF.pure (f (concreteIBERepair A)) := by
    simp only [concreteIBETrapdoor, ProbComp.eval_bind, ProbComp.eval_pure, LWE.eval_sampleMatrix,
      PMF.map_bind, PMF.pure_map]
  have hR : (PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).map f =
      (PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
        PMF.pure (f A) :=
    (PMF.bind_pure_comp f _).symm
  rw [hL, hR]
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le {0}
      (fun A => PMF.pure (f (concreteIBERepair A))) (fun A => PMF.pure (f A))
      fun A hnot => ?_).trans_eq
      (by
        have hcard : Fintype.card (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))) = 64 := by
          rw [Fintype.card_congr _root_.Matrix.of.symm]
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          norm_num
        rw [Finset.card_singleton, hcard]
        norm_num)
  rw [Finset.mem_singleton] at hnot
  simp [concreteIBERepair, hnot]

private theorem concreteIBE_hsyn :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
        (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
        (gpvSyndromeDist concreteIBED A).map (A, ·)) (1 / 64 : ℝ≥0) := by
  refine Game.closeTo_iff_forall_advantage_map_le.mpr fun f => ?_
  have hL :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
          (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map (A, ·)).map f =
        (PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
          (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map fun u => f (A, u) := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hR :
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
          (gpvSyndromeDist concreteIBED A).map (A, ·)).map f =
        (PMF.uniformOfFintype (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1)))).bind fun A =>
          (gpvSyndromeDist concreteIBED A).map fun u => f (A, u) := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hL, hR]
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le {0}
    (fun A => (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1))).map fun u => f (A, u))
    (fun A => (gpvSyndromeDist concreteIBED A).map fun u => f (A, u)) fun A hnot => ?_).trans_eq
      (by
        have hcard : Fintype.card (_root_.Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 1))) = 64 := by
          rw [Fintype.card_congr _root_.Matrix.of.symm]
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          norm_num
        rw [Finset.card_singleton, hcard]
        norm_num)
  rw [Finset.mem_singleton] at hnot
  rw [concreteIBESyndrome_eq_uniform hnot]

private noncomputable def sampleConcreteIBEAdv :
    GPVIBEAdversary 1 6 1 (Fin 2) where
  choose _ := do
    let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 6 1 (Fin 2)) (Sum.inr 0)
    return ((1, false, true), [])
  guess _ _ := do
    let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 6 1 (Fin 2)) (Sum.inl 0)
    return false

private theorem sampleConcreteIBEAdv_queryBounded :
    sampleConcreteIBEAdv.QueryBounded 1 1 := by
  refine ⟨fun _ => ?_, fun _ _ => ?_⟩
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inr (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inl (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem witness_gpvIBE_ind_id_cpa :
    concreteIBETrapdoor.SamplesShortPreimages 1 ∧
      Game.advantage (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv false)
          (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv true) ≤
        (3 / 16 : ℝ≥0) + 4 * gpvIBELWEProb 1 1 concreteIBED sampleConcreteIBEAdv ∧
      (3 / 16 : ℝ≥0) < 1 := by
  have hpre : ∀ keys ∈ (ProbComp.eval concreteIBETrapdoor.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (concreteIBETrapdoor.samplePre keys.2 u))
        (gpvCondPre concreteIBED keys.1 u) 0 := by
    intro keys hkeys u
    supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
    have heq : ProbComp.eval (concreteIBETrapdoor.samplePre (concreteIBERepair A) u) =
        gpvCondPre concreteIBED (concreteIBERepair A) u := by
      rw [gpvCondPre, concreteIBEJoint_eq (concreteIBERepair_ne_zero A)]
      exact (PMF.conditionalSnd_bind_pair (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 1)))
        (fun u' => ProbComp.eval (concreteIBETrapdoor.samplePre (concreteIBERepair A) u')) u
        (PMF.mem_support_uniformOfFintype u)).symm
    rw [heq]
    exact CloseTo.refl _
  have hbound :=
    gpvIBE_ind_id_cpa_advantage_le (η := 1) concreteIBETrapdoor concreteIBED sampleConcreteIBEAdv
      sampleConcreteIBEAdv_queryBounded concreteIBE_hkey hpre concreteIBE_hsyn
  refine ⟨concreteIBETrapdoor_short, hbound.trans_eq ?_, by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  rw [← NNReal.coe_inj]
  push_cast
  ring
