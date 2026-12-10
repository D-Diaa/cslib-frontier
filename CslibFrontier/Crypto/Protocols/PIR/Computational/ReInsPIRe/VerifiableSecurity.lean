/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Verifiable

import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Field.ZMod

/-!
# vReinsPIRe: Computational Soundness and Client Privacy

Security of the linear-MAC verifiable ReInsPIRe protocol of `ReInsPIRe.Verifiable` against a
server that sees the encrypted query:

* `vReinsPIReClientViewAt` / `vReinsPIReClientView`: the client view is the InspiRING client-view
  ensemble (`InspiRING.clientViewEnsemble`: key bundle plus encrypted LWE queries) of the flattened
  plaintext `vReinsPIRePlainMsg`, for a fixed or uniformly sampled MAC key `(M, γ)`.
* `vReinsPIRe_computational_soundness_le`: a malicious server cheats with probability at most
  `(1 / p) ^ κ_mac` plus its advantage between the real cheating game and the ideal one, in which it
  sees the key-independent `vReinsPIReDummyView` (reduction to
  `vReinsPIRe_statistical_soundness_le`).
* `vReinsPIRe_computational_soundness_negligible_of_automorphCircularSecure`: under
  `InspiRING.AutomorphCircularSecure` and rank-1 `DecisionModuleLWEWith`, that advantage is
  negligible.
* `vReinsPIRe_client_private_of_automorphCircularSecure`: the client views for any two target
  indices are computationally indistinguishable under the same assumptions.

## Scope

The views are the exact-law ensembles `InspiRING.clientViewEnsemble`, not the PPT samplers of
`ReInsPIRe.Security`. The asymptotic statements keep `κ_mac`, `N`, `W`, and `D` fixed as the
security parameter grows, and require the server's cheating predicate to be PPT for every fixed MAC
key. Circular security and decision Module-LWE are explicit hypotheses. Concrete parameter
instantiation and the digest-integrity model are not formalized (tracked under #12909); no
primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIRePlainMsg`
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReClientViewAt`,
  `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReClientView`,
  `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReDummyView`
* `Cslib.Crypto.Protocols.PIR.Computational.vReinsPIReCheatGame`

## Main results (in `Cslib.Crypto.Protocols.PIR.Computational`)

* `vReinsPIRe_computational_soundness_le`
* `vReinsPIRe_computational_soundness_negligible_of_automorphCircularSecure`
* `vReinsPIRe_client_private_of_automorphCircularSecure`

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [L. de Castro and K. Lee, *VeriSimplePIR: Verifiability in SimplePIR at No Online Cost for
  Honest Servers*][deCastroLee2024], USENIX Security 2024.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators NNReal

/-- Flattened `(1 + κ_mac) * N` plaintext message of the vReinsPIRe query in `ZMod (q κ)`: entry
`(c, r)` is `(vReinsPIRePlainVec M γ iStar c r).val * ⌊q κ / p⌋`. -/
@[expose] def vReinsPIRePlainMsg (F : ReInsPIReFamily) (N κ_mac : ℕ)
    (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N)
    (κ : ℕ) : Fin ((1 + κ_mac) * N) → ZMod (F.q κ) := fun idx =>
  (((vReinsPIRePlainVec M γ iStar (finProdFinEquiv.symm idx).1
    (finProdFinEquiv.symm idx).2).val * (F.q κ / F.p) : ℕ) : ZMod (F.q κ))

/-- Client view of vReinsPIRe for fixed MAC key `(M, γ)` and target `iStar`: the InspiRING
client-view ensemble (key bundle plus encrypted queries) of `vReinsPIRePlainMsg`. -/
@[expose] noncomputable def vReinsPIReClientViewAt (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (N κ_mac : ℕ) (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p))
    (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N) (κ : ℕ) : PMF (List Bool) :=
  InspiRING.clientViewEnsemble F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
    (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k)
    (fun k => F.queryErrorLaw ((1 + κ_mac) * N) k) (vReinsPIRePlainMsg F N κ_mac M γ iStar) κ

/-- Client view of vReinsPIRe with a uniformly sampled MAC key `(M, γ)`. -/
@[expose] noncomputable def vReinsPIReClientView (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [NeZero F.p] (N κ_mac : ℕ) (iStar : Fin N) (κ : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) × (Fin κ_mac → ZMod F.p))).bind
    fun mg => vReinsPIReClientViewAt F N κ_mac mg.1 mg.2 iStar κ

/-- Ideal reference view: the InspiRING client view of the all-zero message, independent of the
MAC key. -/
@[expose] noncomputable def vReinsPIReDummyView (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (N κ_mac : ℕ) (κ : ℕ) : PMF (List Bool) :=
  InspiRING.clientViewEnsemble F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
    (fun k => F.secretLaw k) (fun k => F.kskErrorLaw k)
    (fun k => F.queryErrorLaw ((1 + κ_mac) * N) k) (fun _ _ => 0) κ

/-- Cheating game: sample a uniform MAC key `(M, γ)`, give the server a view drawn from
`qDist M γ`, and accept iff its reply `(y, z)` has `y ≠ D iStar` yet passes `vReinsPIReVerify`. -/
@[expose] noncomputable def vReinsPIReCheatGame {p κ_mac N W : ℕ} [NeZero p]
    (D : Matrix (Fin N) (Fin W) (ZMod p)) (iStar : Fin N)
    (qDist : Matrix (Fin κ_mac) (Fin N) (ZMod p) → (Fin κ_mac → ZMod p) → PMF (List Bool))
    (A : List Bool → PMF ((Fin W → ZMod p) × (Fin κ_mac → Fin W → ZMod p))) : Game :=
  (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod p) × (Fin κ_mac → ZMod p))).bind
    fun mg => (qDist mg.1 mg.2).bind fun qW => (A qW).map fun yz =>
      decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 yz.1 yz.2 = true)

/-- **Computational soundness (concrete)**: any malicious server `A` cheats with probability at most
`(1 / p) ^ κ_mac` plus its advantage in distinguishing the real cheating game from the ideal one in
which it sees the key-independent `vReinsPIReDummyView`. -/
theorem vReinsPIRe_computational_soundness_le (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    [Fact F.p.Prime] {κ_mac N W : ℕ} (D : Matrix (Fin N) (Fin W) (ZMod F.p)) (iStar : Fin N)
    (κ : ℕ) (A : List Bool → PMF ((Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p))) :
    let realCheat := vReinsPIReCheatGame D iStar
      (fun M γ => vReinsPIReClientViewAt F N κ_mac M γ iStar κ) A
    let idealCheat := vReinsPIReCheatGame D iStar (fun _ _ => vReinsPIReDummyView F N κ_mac κ) A
    (Game.succProbability realCheat : ℝ) ≤
      (1 / (F.p : ℝ)) ^ κ_mac + Game.advantage realCheat idealCheat := by
  intro realCheat idealCheat
  have htri : (Game.succProbability realCheat : ℝ) ≤
      (Game.succProbability idealCheat : ℝ) + (Game.advantage realCheat idealCheat : ℝ) := by
    rw [Game.coe_advantage]
    linarith [le_abs_self ((Game.succProbability realCheat : ℝ) - Game.succProbability idealCheat)]
  refine htri.trans (add_le_add ?_ le_rfl)
  let dummyOut := (vReinsPIReDummyView F N κ_mac κ).bind A
  let pVerify : ((Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p)) → PMF Bool :=
    fun yz => (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) ×
      (Fin κ_mac → ZMod F.p))).map fun mg => decide (yz.1 ≠ D iStar ∧
        vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 yz.1 yz.2 = true)
  have hideal_comm : idealCheat = dummyOut.bind pVerify := by
    dsimp only [idealCheat, vReinsPIReCheatGame, dummyOut, pVerify, PMF.map]
    rw [PMF.bind_comm, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun qW => ?_)
    rw [PMF.bind_comm]
    rfl
  have hpoint (yz : (Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p)) :
      (pVerify yz true).toReal ≤ (1 / (F.p : ℝ)) ^ κ_mac := by
    obtain ⟨y', z'⟩ := yz
    by_cases hy : y' = D iStar
    · simp [pVerify, hy, PMF.map_apply]
    have hev : pVerify (y', z') true = (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N)
        (ZMod F.p) × (Fin κ_mac → ZMod F.p))).toOuterMeasure
          {mg | vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true} := by
      classical
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun mg => ?_
      by_cases hv : vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true <;>
        simp [hy, hv]
    rw [hev]
    exact vReinsPIRe_statistical_soundness_le D iStar y' z' hy
  rw [hideal_comm, Game.coe_succProbability]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc (dummyOut.bind pVerify) true
      = ∑' yz, dummyOut yz * pVerify yz true := PMF.bind_apply _ _ _
    _ ≤ ∑' yz, dummyOut yz * ENNReal.ofReal ((1 / (F.p : ℝ)) ^ κ_mac) :=
        tsum_le_tsum fun yz => mul_le_mul_of_nonneg_left
          ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr
            (hpoint yz)) (by positivity)
    _ = ENNReal.ofReal ((1 / (F.p : ℝ)) ^ κ_mac) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem computableInPolyTime_vReinsPIRePlainMsg (F : ReInsPIReFamily)
    (hq : ComputableInPolyTime F.q encUnary encNat) (N κ_mac : ℕ)
    (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p) (iStar : Fin N) :
    ComputableInPolyTime
      (fun κ => InspiRING.msgCoeffs (vReinsPIRePlainMsg F N κ_mac M γ iStar κ))
      encUnary (encList encNat) := by
  let vals : List ℕ := List.ofFn fun idx : Fin ((1 + κ_mac) * N) =>
    (vReinsPIRePlainVec M γ iStar (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).val
  have heq : (fun κ => InspiRING.msgCoeffs (vReinsPIRePlainMsg F N κ_mac M γ iStar κ)) =
      fun κ => (List.range ((1 + κ_mac) * N)).map fun idx =>
        (vals.getD idx 0 * (F.q κ / F.p)) % F.q κ := by
    funext κ
    apply List.ext_getElem (by simp [InspiRING.msgCoeffs]) fun idx hidx _ => ?_
    have hlt : idx < (1 + κ_mac) * N := by simpa [InspiRING.msgCoeffs] using hidx
    rw [List.getElem_map, List.getElem_range]
    simp only [InspiRING.msgCoeffs, List.getElem_ofFn, vReinsPIRePlainMsg, ZMod.val_natCast]
    simp [vals, List.getD_eq_getElem?_getD, hlt]
  rw [heq]
  have hvals : ComputableInPolyTime (fun _ : ℕ × ℕ => vals) (encProd encUnary encUnary)
      (encList encNat) := .const vals
  realize_ppt

private theorem computableInPolyTime_zeroMsg (F : ReInsPIReFamily) {Q : ℕ} :
    ComputableInPolyTime (fun κ => InspiRING.msgCoeffs (fun _ : Fin Q => (0 : ZMod (F.q κ))))
      encUnary (encList encNat) := by
  have heq : (fun κ => InspiRING.msgCoeffs (fun _ : Fin Q => (0 : ZMod (F.q κ)))) =
      fun _ => List.replicate Q 0 := by
    funext κ
    exact List.ext_getElem (by simp [InspiRING.msgCoeffs]) fun _ _ _ => by
      simp [InspiRING.msgCoeffs]
  rw [heq]
  exact .const _

/-- Averaging over a fixed finite uniform key preserves negligible advantage. -/
private theorem negligible_advantage_uniform_bind {α : Type*} [Fintype α] [Nonempty α]
    (g₁ g₂ : α → ℕ → Game) (h : ∀ a, Negligible fun κ => Game.advantage (g₁ a κ) (g₂ a κ)) :
    Negligible fun κ => Game.advantage ((PMF.uniformOfFintype α).bind fun a => g₁ a κ)
      ((PMF.uniformOfFintype α).bind fun a => g₂ a κ) := by
  refine negligible_of_le (Negligible.sum Finset.univ fun a _ => h a) fun κ => ?_
  refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun x => Game.advantage (g₁ x κ) (g₂ x κ))
    (fun _ _ => bot_le) (Finset.mem_univ a)

/-- Intermediate step toward asymptotic vReinsPIRe soundness under
`InspiRING.AutomorphCircularSecure` and rank-1 `DecisionModuleLWEWith`: for any server `A` whose
cheating predicate is PPT for every fixed MAC key, the real-versus-ideal cheating advantage in
`vReinsPIRe_computational_soundness_le` is negligible. -/
theorem vReinsPIRe_computational_soundness_negligible_of_automorphCircularSecure
    (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [Fact F.p.Prime] {κ_mac N W : ℕ}
    (D : Matrix (Fin N) (Fin W) (ZMod F.p)) (iStar : Fin N) (hF : F.IsPolyTime)
    (hcirc : InspiRING.AutomorphCircularSecure F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ))
    (hlwe : DecisionModuleLWEWith (fun _ => (1 + κ_mac) * N) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ))
    (A : ℕ → List Bool → ProbComp ((Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p)))
    (hA : ∀ (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p),
      IsPPT encBool (fun κ qW => (fun yz =>
        decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest M D) γ yz.1 yz.2 = true)) <$>
        A κ qW)) :
    Negligible fun κ => Game.advantage
      (vReinsPIReCheatGame D iStar (fun M γ => vReinsPIReClientViewAt F N κ_mac M γ iStar κ)
        (fun qW => ProbComp.eval (A κ qW)))
      (vReinsPIReCheatGame D iStar (fun _ _ => vReinsPIReDummyView F N κ_mac κ)
        (fun qW => ProbComp.eval (A κ qW))) := by
  let pred (M : Matrix (Fin κ_mac) (Fin N) (ZMod F.p)) (γ : Fin κ_mac → ZMod F.p)
      (yz : (Fin W → ZMod F.p) × (Fin κ_mac → Fin W → ZMod F.p)) : Bool :=
    decide (yz.1 ≠ D iStar ∧ vReinsPIReVerify (vReinsPIReDigest M D) γ yz.1 yz.2 = true)
  have hrew (qDist : Matrix (Fin κ_mac) (Fin N) (ZMod F.p) → (Fin κ_mac → ZMod F.p) →
      PMF (List Bool)) (κ : ℕ) :
      vReinsPIReCheatGame D iStar qDist (fun qW => ProbComp.eval (A κ qW)) =
        (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) ×
          (Fin κ_mac → ZMod F.p))).bind fun mg =>
            distinguishingGame (qDist mg.1 mg.2) fun qW => pred mg.1 mg.2 <$> A κ qW := by
    refine congrArg (PMF.bind _) (funext fun mg => ?_)
    simp only [pred, distinguishingGame_eq_bind, ProbComp.eval_map]
    rfl
  simp only [hrew]
  exact negligible_advantage_uniform_bind _ _ fun mg =>
    InspiRING.fixedQueries_indistinguishable_of_automorphCircularSecure F.m
      (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ) (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 iStar)
      (fun _ _ => 0) hF.d_poly (.const _) hF.ℓ_poly hF.q_poly
      (computableInPolyTime_vReinsPIRePlainMsg F hF.q_poly N κ_mac mg.1 mg.2 iStar)
      (computableInPolyTime_zeroMsg F) hcirc hlwe _ (hA mg.1 mg.2)

/-- Intermediate step toward vReinsPIRe query privacy under `InspiRING.AutomorphCircularSecure`
and rank-1 `DecisionModuleLWEWith`: the vReinsPIRe client views for any two target indices are
computationally indistinguishable. -/
theorem vReinsPIRe_client_private_of_automorphCircularSecure (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] [NeZero F.p]
    {κ_mac N : ℕ} (i₀ i₁ : Fin N) (hF : F.IsPolyTime)
    (hcirc : InspiRING.AutomorphCircularSecure F.m (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ))
    (hlwe : DecisionModuleLWEWith (fun _ => (1 + κ_mac) * N) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ)) :
    ComputationallyIndistinguishable
      (vReinsPIReClientView F N κ_mac i₀) (vReinsPIReClientView F N κ_mac i₁) := by
  intro adv hadv
  have hrew (i : Fin N) (κ : ℕ) :
      distinguishingGame (vReinsPIReClientView F N κ_mac i κ) (adv κ) =
        (PMF.uniformOfFintype (Matrix (Fin κ_mac) (Fin N) (ZMod F.p) ×
          (Fin κ_mac → ZMod F.p))).bind fun mg =>
            distinguishingGame (vReinsPIReClientViewAt F N κ_mac mg.1 mg.2 i κ) (adv κ) := by
    simp only [distinguishingGame_eq_bind, vReinsPIReClientView]
    exact PMF.bind_bind _ _ _
  simp only [hrew]
  exact negligible_advantage_uniform_bind _ _ fun mg =>
    InspiRING.fixedQueries_indistinguishable_of_automorphCircularSecure F.m
      (fun _ => (1 + κ_mac) * N) F.q F.bDec F.ℓ (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + κ_mac) * N) κ) (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 i₀)
      (vReinsPIRePlainMsg F N κ_mac mg.1 mg.2 i₁) hF.d_poly (.const _) hF.ℓ_poly hF.q_poly
      (computableInPolyTime_vReinsPIRePlainMsg F hF.q_poly N κ_mac mg.1 mg.2 i₀)
      (computableInPolyTime_vReinsPIRePlainMsg F hF.q_poly N κ_mac mg.1 mg.2 i₁) hcirc hlwe adv hadv

end Cslib.Crypto.Protocols.PIR.Computational
