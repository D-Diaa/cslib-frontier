/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GPVIBE
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Tactic.SuppCases

/-!
# Checked witnesses for GPV '08 Dual-Regev IBE

Exercises:
* Concrete non-vacuous MP12–GPV IBE instantiation (`witness_gpvIBE_params`): `n = 2, mbar = 4,
  w = 13, η_R = 1` (`m = 30`), `bound = 26`, `η = 2`, proving `SamplesShortPreimages 26`,
  `IBE.Correct`, and `DualRegev.hidingError 2 30 13 = 1 / 4 < 1`.
* Small-parameter decryption margin (`witness_gpvIBE_small_margin`):
  `4 * (4 * (4 * 2) + 2) < 2 ^ 12`.
* Concrete `(n = 1, m = 36, w = 8, bound = 1, η = 1)` adaptive ROM IND-ID-CPA witness
  (`witness_gpvIBE_ind_id_cpa`): `(1, 1)`-query-bounded input-reading adversary
  `sampleConcreteIBEAdv` and concrete trapdoor/sampler `concreteIBETrapdoor` / `concreteIBED`
  exercising simultaneously `(gpvIBE concreteIBETrapdoor 1 H).Correct` (margin
  `4 * (36 * 1 + 1) = 148 < 256 = 2 ^ 8`), non-uniform `LWE.noiseLaw 8 1`, and
  `gpvIBE_ideal_ind_id_cpa_advantage_le` (`hkey` `1 / 128`, `hpre` `0`, `hsyn` `1 / 32768`,
  `QueryBounded 1 1`, `SamplesShortPreimages 1`, total additive slack `261 / 16384 < 1`).
* Concrete ROM oracle boundary witnesses (`witness_gpvIBE_extract_memoized`,
  `witness_gpvIBE_extract_idStar_disqualified`, `witness_gpvIBE_phase1_target_slot`): repeated
  `Extract(id)` caching, `Extract(idStar)` disqualification, and Phase-1-queried `idStar` slots.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVIBE Cslib.Crypto.GPVSignature
open Cslib.Crypto.LWE.Trapdoor Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal _root_.Matrix

/-- **Concrete Non-Vacuous MP12–GPV IBE Witness**: at `n = 2, mbar = 4, w = 13, η_R = 1`
(giving `m = 4 + 2 * 13 = 30`), `bound = 26`, `η = 2`, the concrete trapdoor
`gpvMPTrapdoorIdeal` unconditionally satisfies `SamplesShortPreimages 26`,
`(gpvIBE T 2 H).Correct` (margin `4 * (30 * (26 * 2) + 2) = 6248 < 8192 = 2 ^ 13`), and
non-trivial hiding error `DualRegev.hidingError 2 30 13 = 1 / 4 < 1`. -/
private theorem witness_gpvIBE_params {ID : Type} (H : ID → Fin 2 → ZMod (2 ^ 13))
    (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : 0 < N) :
    let T := gpvMPTrapdoorIdeal 2 4 13 1 26 N hN s hs
    T.SamplesShortPreimages 26 ∧
    (gpvIBE T 2 H).Correct ∧
    DualRegev.hidingError 2 30 13 = (1 : ℝ≥0) / 4 ∧
    DualRegev.hidingError 2 30 13 < 1 := by
  intro T
  have hshort : T.SamplesShortPreimages 26 :=
    gpvMPTrapdoorIdeal_samplesShortPreimages 2 4 13 1 26 N hN s hs (by decide)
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

private def concreteIBEBitVec (b : Fin 36 → Bool) : Fin 36 → ℤ :=
  fun i => ((b i).toNat : ℤ)

private theorem concreteIBEBitVec_injective : Function.Injective concreteIBEBitVec := by
  intro b₁ b₂ h
  funext i
  have hi := congrFun h i
  cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp_all [concreteIBEBitVec]

private theorem concreteIBEBitVec_natAbs_le (b : Fin 36 → Bool) (i : Fin 36) :
    (concreteIBEBitVec b i).natAbs ≤ 1 := by
  cases h : b i <;> simp [concreteIBEBitVec, h]

private def concreteIBEGadgetMatrix : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) :=
  fun i _ => if i.val < 8 then (2 ^ i.val : ZMod (2 ^ 8)) else 0

private theorem concreteIBEGadgetMatrix_syndrome (u : Fin 1 → ZMod (2 ^ 8)) :
    ∃ b : Fin 36 → Bool, gpvSyndromeOf concreteIBEGadgetMatrix (concreteIBEBitVec b) = u := by
  let b : Fin 36 → Bool := fun i => if i.val < 8 then (u 0).val.testBit i.val else false
  refine ⟨b, funext fun j => ?_⟩
  cases Subsingleton.elim j 0
  have hdec : ∀ c : Fin 256, (∑ k : Fin 8, (c.val.testBit k.val).toNat * 2 ^ k.val) = c.val := by
    decide +kernel
  have hcast : ∀ i : Fin 36, (castVector 8 (concreteIBEBitVec b) i : ZMod (2 ^ 8)) =
      (((b i).toNat : ℕ) : ZMod (2 ^ 8)) := fun _ => rfl
  simp only [gpvSyndromeOf, _root_.Matrix.vecMul, dotProduct, hcast]
  have hcast36 : 8 + 28 = 36 := rfl
  have hsplit :
      (∑ i : Fin 36, ((b i).toNat : ZMod (2 ^ 8)) * concreteIBEGadgetMatrix i 0) =
        ∑ i : Fin (8 + 28),
          ((b (Fin.cast hcast36 i)).toNat : ZMod (2 ^ 8)) *
            concreteIBEGadgetMatrix (Fin.cast hcast36 i) 0 :=
    (Fintype.sum_equiv (finCongr hcast36) _ _ fun _ => rfl).symm
  rw [hsplit, Fin.sum_univ_add]
  have htail :
      (∑ k : Fin 28,
        ((b (Fin.cast hcast36 (Fin.natAdd 8 k))).toNat : ZMod (2 ^ 8)) *
          concreteIBEGadgetMatrix (Fin.cast hcast36 (Fin.natAdd 8 k)) 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [b]
  have hhead :
      (∑ k : Fin 8,
        ((b (Fin.cast hcast36 (Fin.castAdd 28 k))).toNat : ZMod (2 ^ 8)) *
          concreteIBEGadgetMatrix (Fin.cast hcast36 (Fin.castAdd 28 k)) 0) =
        (((∑ k : Fin 8, ((u 0).val.testBit k.val).toNat * 2 ^ k.val) : ℕ) : ZMod (2 ^ 8)) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [b, concreteIBEGadgetMatrix]
  rw [htail, add_zero, hhead, hdec ⟨(u 0).val, ZMod.val_lt (u 0)⟩, ZMod.natCast_zmod_val]

private def concreteIBEGoodMatrix (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) : Prop :=
  ∀ u : Fin 1 → ZMod (2 ^ 8), ∃ b : Fin 36 → Bool, gpvSyndromeOf A (concreteIBEBitVec b) = u

private noncomputable def concreteIBERepair
    (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :
    _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) := by
  classical
  exact if concreteIBEGoodMatrix A then A else concreteIBEGadgetMatrix

private theorem concreteIBERepair_good (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :
    concreteIBEGoodMatrix (concreteIBERepair A) := by
  classical
  unfold concreteIBERepair
  split_ifs with h
  · exact h
  · exact concreteIBEGadgetMatrix_syndrome

open Classical in
private noncomputable def concreteIBETrapdoor :
    GPVTrapdoor 1 36 8 (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) where
  trapGen := do
    let A ← LWE.sampleMatrix 36 1 8
    return (concreteIBERepair A, concreteIBERepair A)
  samplePre A u :=
    if h : Nonempty {b : Fin 36 → Bool // gpvSyndromeOf A (concreteIBEBitVec b) = u} then
      letI := h
      (concreteIBEBitVec ∘ Subtype.val) <$>
        ProbComp.uniform {b : Fin 36 → Bool // gpvSyndromeOf A (concreteIBEBitVec b) = u}
    else
      pure (fun _ => 0)

open Classical in
private theorem concreteIBETrapdoor_short :
    concreteIBETrapdoor.SamplesShortPreimages 1 := by
  intro keys hkeys u e he
  supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  obtain ⟨b₀, hb₀⟩ := concreteIBERepair_good A u
  have hne : Nonempty {b : Fin 36 → Bool //
      gpvSyndromeOf (concreteIBERepair A) (concreteIBEBitVec b) = u} := ⟨⟨b₀, hb₀⟩⟩
  simp only [concreteIBETrapdoor, dite_eq_left hne, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff, Function.comp_def] at he
  rcases he with ⟨x, _, rfl⟩
  exact ⟨x.property, fun i => concreteIBEBitVec_natAbs_le x.val i⟩

private noncomputable def concreteIBED : PMF (Fin 36 → ℤ) :=
  (PMF.uniformOfFintype (Fin 36 → Bool)).map concreteIBEBitVec

open Classical in
private theorem concreteIBE_hpre :
    ∀ keys ∈ (ProbComp.eval concreteIBETrapdoor.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (concreteIBETrapdoor.samplePre keys.2 u))
        (gpvCondPre concreteIBED keys.1 u) 0 := by
  intro keys hkeys u
  supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  set R := concreteIBERepair A
  obtain ⟨b₀, hb₀⟩ := concreteIBERepair_good A u
  let fib := {b : Fin 36 → Bool // gpvSyndromeOf R (concreteIBEBitVec b) = u}
  have : Nonempty fib := ⟨⟨b₀, hb₀⟩⟩
  have hne : Nonempty {b : Fin 36 → Bool // gpvSyndromeOf R (concreteIBEBitVec b) = u} :=
    ⟨⟨b₀, hb₀⟩⟩
  have heval : ProbComp.eval (concreteIBETrapdoor.samplePre R u) =
      ((PMF.uniformOfFintype fib).map Subtype.val).map concreteIBEBitVec := by
    simp only [concreteIBETrapdoor, fib]
    rw [dite_eq_left hne, ProbComp.eval_map, ProbComp.eval_uniform]
    exact (PMF.map_comp _ _ _).symm
  let P : PMF ((Fin 1 → ZMod (2 ^ 8)) × (Fin 36 → ℤ)) :=
    (PMF.uniformOfFintype (Fin 36 → Bool)).map fun b =>
      (gpvSyndromeOf R (concreteIBEBitVec b), concreteIBEBitVec b)
  let Q : PMF ((Fin 1 → ZMod (2 ^ 8)) × (Fin 36 → Bool)) :=
    (PMF.uniformOfFintype (Fin 36 → Bool)).map fun b =>
      (gpvSyndromeOf R (concreteIBEBitVec b), b)
  have hP : gpvJointDist concreteIBED R = P := by
    simp [gpvJointDist, concreteIBED, P, PMF.map_comp, Function.comp_def]
  have hPQ_fst : P.map Prod.fst = Q.map Prod.fst := by
    simp [P, Q, PMF.map_comp, Function.comp_def]
  have hsuppQ : u ∈ (Q.map Prod.fst).support := by
    simp only [Q, PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff]
    exact ⟨b₀, PMF.mem_support_uniformOfFintype b₀, hb₀⟩
  have hsuppP : u ∈ (P.map Prod.fst).support := hPQ_fst ▸ hsuppQ
  have hcond_eq : PMF.conditionalSnd P u = (PMF.conditionalSnd Q u).map concreteIBEBitVec := by
    ext y
    rw [PMF.conditionalSnd_apply P u hsuppP y, hPQ_fst]
    conv_rhs => rw [PMF.map_apply]
    by_cases hy : ∃ b, concreteIBEBitVec b = y
    · rcases hy with ⟨b, rfl⟩
      have hPQ_apply : P (u, concreteIBEBitVec b) = Q (u, b) := by
        simp only [P, Q, PMF.map_apply]
        refine tsum_congr fun b' => ?_
        simp only [Prod.mk.injEq, concreteIBEBitVec_injective.eq_iff]
      rw [hPQ_apply, ← PMF.conditionalSnd_apply Q u hsuppQ b]
      symm
      simp only [concreteIBEBitVec_injective.eq_iff, tsum_ite_eq']
    · have hP0 : P (u, y) = 0 := by
        simp only [P, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun b' =>
          ite_eq_right fun h => hy ⟨b', (congrArg Prod.snd h).symm⟩
      rw [hP0, ENNReal.zero_div]
      symm
      exact tsum_eq_zero_iff.mpr fun b' => ite_eq_right fun h => hy ⟨b', h.symm⟩
  have hfib := PMF.conditionalSnd_uniform_map (fun b => gpvSyndromeOf R (concreteIBEBitVec b)) u
  rw [gpvCondPre, hP, heval, hcond_eq, hfib]
  have hclose : ∀ (I₁ I₂ : Fintype fib) (N₁ N₂ : Nonempty fib),
      CloseTo (((@PMF.uniformOfFintype fib I₁ N₁).map Subtype.val).map concreteIBEBitVec)
        (((@PMF.uniformOfFintype fib I₂ N₂).map Subtype.val).map concreteIBEBitVec) 0 := by
    intro I₁ I₂ N₁ N₂
    cases Subsingleton.elim I₁ I₂
    exact CloseTo.refl _
  exact hclose _ _ _ _

private theorem concreteIBE_hsyn :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind fun A =>
        (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind fun A =>
        (gpvSyndromeDist concreteIBED A).map (A, ·)) ((1 / 32768 : ℝ≥0) : ℝ≥0∞) := by
  refine Game.closeTo_iff_forall_advantage_map_le.mpr fun f => ?_
  let pkPair : DualRegev.PublicKey 1 36 8 →
      _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8)) :=
    fun pk => (pk.matrix, pk.syndrome)
  let ePK : (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8))) ≃
      DualRegev.PublicKey 1 36 8 :=
    ⟨fun p => ⟨p.1, p.2⟩, pkPair, fun _ => rfl, fun _ => rfl⟩
  have hL :
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind (fun A =>
          (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)) =
        (PMF.uniformOfFintype (DualRegev.PublicKey 1 36 8)).map pkPair := by
    rw [PMF.uniformOfFintype_bind_map Prod.mk, ← PMF.uniformOfFintype_map_equiv ePK.symm,
      PMF.map_comp]
    rfl
  have hR :
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind (fun A =>
          (gpvSyndromeDist concreteIBED A).map (A, ·)) =
        ((ProbComp.eval (DualRegev.keyGen 1 36 8)).map Prod.fst).map pkPair := by
    simp only [DualRegev.keyGen, DualRegev.publicKeyOf, ProbComp.eval_bind, ProbComp.eval_pure,
      LWE.eval_sampleMatrix, ProbComp.eval_replicateFin, ProbComp.eval_uniform,
      PMF.pi_uniformOfFintype, PMF.map_bind, PMF.pure_map, pkPair, gpvSyndromeDist,
      gpvJointDist, concreteIBED, PMF.map_comp, Function.comp_def]
    rfl
  rw [hL, hR, PMF.map_comp, PMF.map_comp, Game.advantage_eq_nnDist, ← NNReal.coe_le_coe,
    coe_nnDist, dist_comm]
  have hdist : dist ((ProbComp.eval (DualRegev.keyGen 1 36 8)).map Prod.fst)
      (PMF.uniformOfFintype (DualRegev.PublicKey 1 36 8)) ≤ (1 / 32768 : ℝ) := by
    refine (DualRegev.dist_keyGen_uniform_le 1 36 8).trans_eq ?_
    have hpow : (2 : ℝ) ^ (8 * 1) / (2 : ℝ) ^ 36 = ((1 : ℝ) / 16384) ^ 2 := by norm_num
    rw [hpow, Real.sqrt_sq (by positivity)]
    norm_num
  exact (PMF.dist_map_le _ _ (f ∘ pkPair)).trans (hdist.trans_eq (by norm_num))

private theorem concreteIBE_hkey :
    CloseTo ((ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))))
      ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
  let μM := PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))
  let badSet : Set (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :=
    {A | ¬ concreteIBEGoodMatrix A}
  have hbad_le : μM.toOuterMeasure badSet ≤ ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
    let E : Set (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8))) :=
      {p | gpvSyndromeDist concreteIBED p.1 p.2 = 0}
    have hsyn0 :
        (μM.bind fun A => (gpvSyndromeDist concreteIBED A).map (A, ·)).toOuterMeasure E = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun p => ?_
      by_cases hp : p ∈ E
      · simp only [Set.indicator_of_mem hp, PMF.bind_apply, PMF.map_apply, tsum_eq_zero_iff,
          mul_eq_zero, ite_eq_right_iff]
        intro A
        right
        intro u hpu
        subst hpu
        exact hp
      · simp [Set.indicator_of_notMem hp]
    have hleft :
        μM.toOuterMeasure badSet * (256 : ℝ≥0∞)⁻¹ ≤
          (μM.bind fun A =>
            (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure E := by
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun A => ?_
      by_cases hA : A ∈ badSet
      · rw [Set.indicator_of_mem hA]
        gcongr
        have hex : ∃ u, gpvSyndromeDist concreteIBED A u = 0 := by
          obtain ⟨u, hu⟩ := not_forall.mp hA
          refine ⟨u, ?_⟩
          simp only [gpvSyndromeDist, gpvJointDist, concreteIBED, PMF.map_comp,
            Function.comp_def, PMF.map_apply]
          exact tsum_eq_zero_iff.mpr fun b => ite_eq_right fun heq => hu ⟨b, heq.symm⟩
        obtain ⟨u, hu⟩ := hex
        have hsing : ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)) (A, u) =
            (256 : ℝ≥0∞)⁻¹ := by
          simp [PMF.map_apply, Prod.mk.injEq, PMF.uniformOfFintype_apply]
        calc (256 : ℝ≥0∞)⁻¹
            = ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure
                {(A, u)} :=
              by rw [PMF.toOuterMeasure_apply_singleton, hsing]
          _ ≤ ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure E :=
              ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure.mono
                (Set.singleton_subset_iff.mpr hu)
      · simp [Set.indicator_of_notMem hA]
    have hmul := (hleft.trans (concreteIBE_hsyn E)).trans_eq (by rw [hsyn0, zero_add])
    have hrhs : ((1 / 32768 : ℝ≥0) : ℝ≥0∞) =
        ((1 / 128 : ℝ≥0) : ℝ≥0∞) * (256 : ℝ≥0∞)⁻¹ := by
      rw [show (256 : ℝ≥0∞) = ((256 : ℝ≥0) : ℝ≥0∞) by norm_cast, ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_mul, ENNReal.coe_inj]
      norm_num
    rw [hrhs, mul_comm (μM.toOuterMeasure badSet),
      mul_comm ((1 / 128 : ℝ≥0) : ℝ≥0∞)] at hmul
    exact (ENNReal.mul_le_mul_iff_right (a := (256 : ℝ≥0∞)⁻¹) (by simp) (by simp)).mp hmul
  have hsymm : CloseTo μM ((ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst)
      ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
    rw [closeTo_iff_tsum_tsub_le]
    have hfst : (ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst =
        μM.map concreteIBERepair := by
      simp only [concreteIBETrapdoor, ProbComp.eval_bind, ProbComp.eval_pure,
        LWE.eval_sampleMatrix, PMF.map_bind, PMF.pure_map, Function.comp_def, μM]
      rfl
    rw [hfst]
    calc ∑' A, (μM A - (μM.map concreteIBERepair) A)
        ≤ ∑' A, Set.indicator badSet μM A := by
          refine tsum_le_tsum fun A => ?_
          by_cases hA : A ∈ badSet
          · rw [Set.indicator_of_mem hA]; exact tsub_le_self
          · rw [Set.indicator_of_notMem hA]
            have hgood : concreteIBEGoodMatrix A := by
              simpa [badSet] using hA
            have hrep : concreteIBERepair A = A := by classical simp [concreteIBERepair, hgood]
            have hle : μM A ≤ (μM.map concreteIBERepair) A := by
              simpa [hrep] using PMF.le_map_apply μM concreteIBERepair A
            exact (tsub_eq_zero_of_le hle).le
      _ = μM.toOuterMeasure badSet := (PMF.toOuterMeasure_apply μM badSet).symm
      _ ≤ ((1 / 128 : ℝ≥0) : ℝ≥0∞) := hbad_le
  exact hsymm.symm

private theorem concreteIBE_noise_ne_uniform :
    LWE.noiseLaw 8 1 ≠ PMF.uniformOfFintype (ZMod (2 ^ 8)) := by
  intro heq
  have h2 := congrArg (fun p : PMF (ZMod (2 ^ 8)) => p (2 : ZMod (2 ^ 8))) heq
  have h0 : LWE.noiseLaw 8 1 (2 : ZMod (2 ^ 8)) = 0 := by
    simp only [LWE.noiseLaw, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun z => ?_
    by_cases hz : z ∈ (ProbComp.eval (ProbComp.sampleCenteredBinomial 1)).support
    · have habs : z.natAbs ≤ 1 :=
        (ProbComp.mem_support_sampleCenteredBinomial_iff 1 z).mp hz
      have hne : (2 : ZMod (2 ^ 8)) ≠ (z : ZMod (2 ^ 8)) := by
        have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      simp [hne]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]
  rw [h0, PMF.uniformOfFintype_apply] at h2
  exact absurd h2.symm (by simp [ENNReal.inv_eq_zero])

private noncomputable def sampleConcreteIBEAdv :
    GPVIBEAdversary 1 36 8 (Fin 2) where
  choose A := do
    let u₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inr 0)
    return ⟨1, false, true, [decide (A 0 0 = 0) != decide (u₀ 0 = 0)]⟩
  guess st ct := do
    let sk₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
    return DualRegev.decrypt sk₀ ct != (st.headD false && decide (ct.vector 0 = 0))

private theorem sampleConcreteIBEAdv_queryBounded :
    sampleConcreteIBEAdv.QueryBounded 1 1 := by
  refine ⟨fun _ => ?_, fun _ _ => ?_⟩
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inr (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inl (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- **Simultaneously Decryptable, Non-Uniform-Noise Concrete Adaptive ROM IND-ID-CPA Witness**:
at `n = 1, m = 36, w = 8, bound = 1, η = 1`, `concreteIBETrapdoor` simultaneously satisfies
`SamplesShortPreimages 1`, `(gpvIBE concreteIBETrapdoor 1 H).Correct` (margin `148 < 256`),
non-uniform `LWE.noiseLaw 8 1`, and the idealized adaptive ROM IND-ID-CPA bound
`gpvIBE_ideal_ind_id_cpa_advantage_le` against input-reading `sampleConcreteIBEAdv` with total
additive statistical slack `261 / 16384 < 1`. -/
private theorem witness_gpvIBE_ind_id_cpa :
    concreteIBETrapdoor.SamplesShortPreimages 1 ∧
      (∀ {ID : Type} (H : ID → Fin 1 → ZMod (2 ^ 8)), (gpvIBE concreteIBETrapdoor 1 H).Correct) ∧
      LWE.noiseLaw 8 1 ≠ PMF.uniformOfFintype (ZMod (2 ^ 8)) ∧
      Game.advantage (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv false)
          (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv true) ≤
        (261 / 16384 : ℝ≥0) + 4 * gpvIBELWEProb 1 1 concreteIBED sampleConcreteIBEAdv ∧
      (261 / 16384 : ℝ≥0) < 1 := by
  have hcorr : ∀ {ID : Type} (H : ID → Fin 1 → ZMod (2 ^ 8)),
      (gpvIBE concreteIBETrapdoor 1 H).Correct := fun H =>
    gpvIBE_correct concreteIBETrapdoor H (by decide) concreteIBETrapdoor_short (by decide)
  have hbound :=
    gpvIBE_ideal_ind_id_cpa_advantage_le (η := 1) concreteIBETrapdoor concreteIBED
      sampleConcreteIBEAdv sampleConcreteIBEAdv_queryBounded concreteIBE_hkey concreteIBE_hpre
      concreteIBE_hsyn
  refine ⟨concreteIBETrapdoor_short, hcorr, concreteIBE_noise_ne_uniform, hbound.trans_eq ?_, by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  rw [← NNReal.coe_inj]
  push_cast
  ring

/-- **ROM `Extract(id)` Memoization Boundary Witness**: repeated `Extract(0)` queries through
`gpvIBEHandler` always return identical cached preimages (never resampling `gpvIBE.keyGen`). -/
private theorem witness_gpvIBE_extract_memoized
    (hDist : PMF (Fin 1 → ZMod (2 ^ 8)))
    (kSampler : (Fin 1 → ZMod (2 ^ 8)) → PMF (Fin 36 → ℤ)) :
    let prog : ProbOracleComp (GPVIBEOracleSpec 1 36 8 (Fin 2)) Bool := do
      let k₁ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      let k₂ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      return decide (k₁ = k₂)
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog ⟨[], []⟩).map Prod.fst =
      PMF.pure true := by
  simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    gpvIBEHandler, memoize, PMF.map_bind, PMF.bind_map, PMF.bind_const]

/-- **ROM `Extract(idStar)` Disqualification Boundary Witness**: an adversary querying
`Extract(idStar)` in Phase 2 is disqualified (`false`) for either `bit`, giving zero advantage. -/
private theorem witness_gpvIBE_extract_idStar_disqualified :
    let adv : GPVIBEAdversary 1 36 8 (Fin 2) :=
      { choose := fun _ => pure ⟨1, false, true, []⟩
        guess := fun _ _ => do
          let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 1)
          return true }
    Game.advantage (gpvIBEGame concreteIBETrapdoor 1 adv false)
        (gpvIBEGame concreteIBETrapdoor 1 adv true) = 0 := by
  intro adv
  have hfalse (bit : Bool) : gpvIBEGame concreteIBETrapdoor 1 adv bit = PMF.pure false := by
    simp [gpvIBEGame, gpvIBEGameCore, adv, gpvIBEHandler, memoize, Function.comp_def,
      PMF.map, PMF.bind_const]
  rw [hfalse false, hfalse true, Game.advantage_self]

/-- **Phase-1-Queried Target Slot Boundary Witness**: exercises `gpvTargetSlot` and
`gpvIsTargetKey` both when `idStar` is queried in Phase 1 (reverse-chronological index `< q_1`)
and when `idStar` is unqueried (fallback slot `q_1`). -/
private theorem witness_gpvIBE_phase1_target_slot :
    gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 1 = ⟨0, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 0 = ⟨1, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 2 = ⟨2, by decide⟩ ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨0, by decide⟩ : Fin 3) 0 = true ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨1, by decide⟩ : Fin 3) 1 = true := by
  decide
