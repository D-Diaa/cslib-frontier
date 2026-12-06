/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Core
import CslibFrontier.Languages.Probabilistic.Oracle.OneShotDraw
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Sampling Bridge between Fair-Coin (`sampleExp`) and Ideal-Sampling PVW08 OT Protocol

Connects the fair-coin (`PrimeOrderGroupFamily.sampleExp`), state-sanitized protocol
`pvwOTProtocol` and fixed-CRS machine `pvwFixedCRSMachineSampled` — for a shifted-key variant of
[PeikertVaikuntanathanWaters2008] (Sections 3–5) — to their exact-sampling counterparts
`pvwOTProtocolIdeal` and `pvwFixedCRSMachine` (`pvwUnifExp`) in the static-corruption, pull-based,
single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port model (#8377 / #5293). The
sanitized `sampleExp` protocol is built so that strict-PPT (`IsPPT`) certificates can be proved;
no `IsPPT` statement or computational emulation theorem is proved in this module.

## Key mechanism

Every post-initialization draw in `pvwFixedMachineWith` is write-once (`recvChoice`, `senderCT`).
`eval_run_presample_once` delegates to `ProbOracleComp.runWith_map_fst_presample_oneShot` to factor
a single write-once `ProbComp R` draw out of a parameterized closed `Machine` under an unused
initial flag (`used s₀ = false`), post-use monotonicity and independence, and an unused-state
no-draw-vs-single-draw support decomposition. Applying it to each write-once slot and stripping
`sanitizePVWState` on canonical reachable states yields the unconditional per-corruption statistical
switching bounds `advantage_pvwFixedCRSMachineSampled_le`
(`((if 1 ∈ C then 0 else 1) + (if 0 ∈ C then 0 else 4)) / 2 ^ κ`, i.e. `5 / 2 ^ κ`, `1 / 2 ^ κ`,
`4 / 2 ^ κ`, `0` on `∅`, `{0}`, `{1}`, `{0, 1}`) and `advantage_pvwOTProtocol_ideal_le`
(`(2 + (if 1 ∈ C then 0 else 1) + (if 0 ∈ C then 0 else 4)) / 2 ^ κ`, i.e. `7 / 2 ^ κ`, `3 / 2 ^ κ`,
`6 / 2 ^ κ`, `2 / 2 ^ κ`) for arbitrary (even unbounded) environments `Z`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocol_eq_fixedCRS`: fixed-CRS reduction for the
  fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` over any client program type `α`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwFixedCRSMachineSampled_le`,
  `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: statistical switching bounds from
  `PrimeOrderGroupFamily.sampleExp` + `sanitizePVWState` to ideal `pvwUnifExp`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (dual-mode cryptosystems, generic UC
  OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability PVWOTInternal
open scoped NNReal

/-! ### Generic one-shot pre-sampling and same-type machine equivalence -/

private theorem eval_run_eq_of_same_type {Query α S : Type} {spec : Query → Type}
    (init₁ init₂ : ProbComp S)
    (h₁ h₂ : (q : Query) → StateT S (ProbOracleComp OracleSpec.empty) (spec q))
    (inv : S → Prop)
    (hinit : init₁.eval = init₂.eval)
    (hinitInv : ∀ s ∈ init₂.eval.support, inv s)
    (hpres : ∀ q s, inv s → ∀ p ∈ (Machine.closeEval ((h₂ q).run s)).support, inv p.2)
    (heq : ∀ q s, inv s →
      Machine.closeEval ((h₁ q).run s) = Machine.closeEval ((h₂ q).run s))
    (prog : ProbOracleComp spec α) :
    (({ State := S, init := init₁, handle := h₁ } : Machine OracleSpec.empty spec).run prog).eval =
    (({ State := S, init := init₂, handle := h₂ } : Machine OracleSpec.empty spec).run prog).eval :=
  Machine.eval_run_eq_of_kernel
    { State := S, init := init₁, handle := h₁ } { State := S, init := init₂, handle := h₂ }
    inv PMF.pure
    (fun q s hs => by
      rw [PMF.pure_bind, heq q s hs]
      simp only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure])
    hpres (by rw [PMF.bind_pure, hinit]) hinitInv prog

private theorem eval_run_presample_once {Query α S R : Type} {spec : Query → Type}
    (step : ProbComp R → (q : Query) → StateT S (ProbOracleComp OracleSpec.empty) (spec q))
    (samp : ProbComp R) (used : S → Bool) (s₀ : S) (hu₀ : used s₀ = false)
    (hmono : ∀ q st, used st = true →
      ∀ p ∈ (Machine.closeEval ((step samp q).run st)).support, used p.2 = true)
    (hused : ∀ q st, used st = true → ∀ r ∈ samp.eval.support,
      Machine.closeEval ((step (pure r) q).run st) = Machine.closeEval ((step samp q).run st))
    (hbranch : ∀ q st, used st = false →
      ((∀ r ∈ samp.eval.support, Machine.closeEval ((step (pure r) q).run st) =
          Machine.closeEval ((step samp q).run st)) ∧
        ∀ p ∈ (Machine.closeEval ((step samp q).run st)).support, used p.2 = false) ∨
      (Machine.closeEval ((step samp q).run st) =
          samp.eval.bind (fun r => Machine.closeEval ((step (pure r) q).run st)) ∧
        ∀ r ∈ samp.eval.support,
          ∀ p ∈ (Machine.closeEval ((step (pure r) q).run st)).support, used p.2 = true))
    (prog : ProbOracleComp spec α) :
    (({ State := S, init := pure s₀, handle := step samp } :
        Machine OracleSpec.empty spec).run prog).eval =
      samp.eval.bind fun r =>
        (({ State := S, init := pure s₀, handle := step (pure r) } :
          Machine OracleSpec.empty spec).run prog).eval := by
  have hrun (s : ProbComp R) := SSP.eval_run_eq_runWith_of_pure_init
    ({ State := S, init := pure s₀, handle := step s } : Machine OracleSpec.empty spec) s₀
    (ProbComp.eval_pure s₀) prog
  rw [hrun samp]
  simp_rw [hrun]
  exact ProbOracleComp.runWith_map_fst_presample_oneShot
    (fun q st => Machine.closeEval ((step samp q).run st))
    (fun r q st => Machine.closeEval ((step (pure r) q).run st))
    samp.eval used s₀ hu₀ hmono hused hbranch prog

/-! ### Fixed-CRS reduction for `pvwOTProtocol` -/

private noncomputable abbrev fixedCRSWithSampleS (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) : Machine OracleSpec.empty PVWExecSpec :=
  paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ) ({} : PVWState)
    fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle

private theorem closeEval_pvwOTProtocol_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((pvwOTProtocol F d κ C).handle (.inl (i, x))).run (st, crs)) =
      (evalPVWFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
        (((pvwOTHybridAt F (d κ) κ C).handle (.inl (i, x))).run st) crs).map
        (fun ((r, st'), crs') => (r, ((st', crs') : PVWState × PVWCRS))) :=
  Machine.closeEval_comp_handle (hybridWrap (pvwOTHybridAt F (d κ) κ C))
    (fcrsMach (pvwCRS F.toPrimeOrderGroupFamily d) κ C) (.inl (i, x)) st crs

private theorem pvwStepWith_ocrs_irrel_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (sR : ProbComp ℕ) (sE : ProbComp (ℕ × ℕ × ℕ × ℕ)) (crs : PVWCRS)
    (i : Fin 2) (x : OTInput Bool) (st : PVWState)
    (h : (match x with
      | .choose _ => decide (i ∈ C) || decide (i = 0) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).recvChoice.isSome
      | _ => true) = true) :
    pvwStepWith F desc C sR sE none (.inl (i, x)) st =
      pvwStepWith F desc C sR sE (some crs) (.inl (i, x)) st := by
  dsimp only [pvwStepWith]
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
  · by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte]
    · simp only [hi, hi0, ↓reduceIte]
      cases x with
      | send _ | query => rfl
      | choose b =>
        simp only [hi, hi0, decide_false, Bool.false_or] at h
        cases hrc : (sanitizePVWState _ _ st).recvChoice with
        | none => simp only [hrc, Option.isSome_none, Bool.false_eq_true] at h
        | some _ => rfl

private theorem pvwStepWith_ocrs_irrel_inr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (sR : ProbComp ℕ) (sE : ProbComp (ℕ × ℕ × ℕ × ℕ)) (crs : PVWCRS)
    (nq : PVWNetQ) (st : PVWState)
    (h : (match nq with
      | .deliverPK _ => decide ((0 : Fin 2) ∈ C) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderMsgs.isNone ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
            st).senderCT.isSome
      | _ => true) = true) :
    pvwStepWith F desc C sR sE none (.inr nq) st =
      pvwStepWith F desc C sR sE (some crs) (.inr nq) st := by
  dsimp only [pvwStepWith]
  cases nq with
  | readPK | readCT | deliverCT _ | abort => rfl
  | deliverPK pk =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
    · simp only [h0, decide_false, Bool.false_or] at h
      simp only [h0, ↓reduceIte]
      cases hsm : (sanitizePVWState _ _ st).senderMsgs <;>
        cases hct : (sanitizePVWState _ _ st).senderCT <;> try rfl
      simp only [hsm, hct, Option.isNone_some, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true] at h

private theorem fixedCRSS_step_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inl (i, x))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle (.inl (i, x))).run (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem _ _ hi]
    simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
      pvwFixedMachineWith, pvwStepWith, hi, ↓reduceIte, StateT.run, hst, Machine.closeEval_map,
      Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
    change Machine.closeEval (((pvwOTProtocol F d κ C).handle (.inl (i, x))).run (st, crs)) = _
    rw [closeEval_pvwOTProtocol_inl]
    dsimp only [pvwOTHybridAt, pvwOTHybridWith, fixedCRSWithSampleS, paramInitMachine,
      pvwFixedCRSMachineSampled, pvwFixedMachineWith, StateT.run]
    cases x with
    | send _ | query =>
      rw [evalPVWFcrs_sample, pvwStepWith_ocrs_irrel_inl F (d κ) C _ _ crs i _ st rfl]
      simp only [Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp, Function.comp_def]
      rfl
    | choose b =>
      by_cases hc : (decide (i ∈ C) || decide (i = 0) ||
          (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ))
            st).recvChoice.isSome) = true
      · simp only [hc, ↓reduceIte, evalPVWFcrs_sample,
          pvwStepWith_ocrs_irrel_inl F (d κ) C _ _ crs i (.choose b) st hc,
          Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp, Function.comp_def]
        rfl
      · have hi0 : i ≠ 0 := fun h0 => by
          simp only [h0, decide_true, Bool.or_true, Bool.true_or, not_true_eq_false] at hc
        have hi1 : i = 1 := by fin_cases i <;> [exact (hi0 rfl).elim; rfl]
        subst hi1
        simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPVWFcrs_bind,
          evalPVWFcrs_query_of_notMem _ κ hi, PMF.pure_bind, evalPVWFcrs_sample,
          Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp, Function.comp_def]
        rfl

private theorem fixedCRSS_step_inr_inl (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool) (st : PVWState) (crs : PVWCRS)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle (.inr (.inl (i, x)))).run
        (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle (.inr (.inl (i, x)))).run
        (st, crs)) := by
  by_cases hi : i ∈ C
  · rw [closeEval_corruptRouter_inr_inl_mem C (pvwOTProtocol F d κ C) hi x (st, crs)]
    change (Machine.closeEval (((pvwOTProtocol F d κ C).handle (.inl (i, x))).run (st, crs))).map
        _ = _
    rw [closeEval_pvwOTProtocol_inl]
    cases x <;>
      simp only [pvwOTHybridAt, pvwOTHybridWith, pvwStepWith, hi, decide_true, Bool.true_or,
        ↓reduceIte, StateT.run, evalPVWFcrs_sample, ProbComp.eval_pure, PMF.pure_map,
        fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled, pvwFixedMachineWith,
        hst, map_pure, Machine.closeEval_pure] <;> rfl
  · refine (closeEval_corruptRouter_inr_inl_notMem C _ hi x _).trans ?_
    simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
      pvwFixedMachineWith, StateT.run, hst, map_pure, Machine.closeEval_pure]
    rfl

private theorem fixedCRSS_step_net (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PVWNetQ) (st : PVWState) (crs : PVWCRS) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs)) := by
  refine (closeEval_corruptRouter_pvwNet (pvwOTHybrid F d) (pvwCRS F.toPrimeOrderGroupFamily d)
    κ C nq st crs).trans ?_
  change (evalPVWFcrs (pvwCRS F.toPrimeOrderGroupFamily d) κ C
    (((pvwOTHybridAt F (d κ) κ C).handle (.inr nq)).run st) crs).map
    (fun ((r, st'), crs') => (.inr (.inl r), ((st', crs') : PVWState × PVWCRS))) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle
        (.inr (.inr (.inl nq)))).run (st, crs))
  dsimp only [pvwOTHybridAt, pvwOTHybridWith, fixedCRSWithSampleS, paramInitMachine,
    pvwFixedCRSMachineSampled, pvwFixedMachineWith, StateT.run]
  cases nq with
  | readPK | readCT | deliverCT _ | abort =>
    rw [evalPVWFcrs_sample, pvwStepWith_ocrs_irrel_inr F (d κ) C _ _ crs _ st rfl]
    simp only [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
  | deliverPK pk =>
    by_cases hc : (decide ((0 : Fin 2) ∈ C) ||
        (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ))
          st).senderMsgs.isNone ||
        (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ))
          st).senderCT.isSome) = true
    · simp only [hc, ↓reduceIte, evalPVWFcrs_sample,
        pvwStepWith_ocrs_irrel_inr F (d κ) C _ _ crs (.deliverPK pk) st hc, Machine.closeEval_map,
        Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    · have h0 : (0 : Fin 2) ∉ C := fun hm => by
        simp only [hm, decide_true, Bool.true_or, not_true_eq_false] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPVWFcrs_bind,
        evalPVWFcrs_query_of_notMem _ κ h0, PMF.pure_bind, evalPVWFcrs_sample,
        Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def]

private theorem mem_support_eval_pure_sanitized {β : Type} (B q : ℕ) (r : β) (st : PVWState)
    {y : β × PVWState} (hy : y ∈ (pure (r, sanitizePVWState B q st) : ProbComp _).eval.support) :
    sanitizePVWState B q y.2 = y.2 := by
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  exact sanitizePVWState_idem B q st

private theorem mem_support_eval_bind_pure_sanitized {α β : Type} (B q : ℕ) (s : ProbComp α)
    (r : α → β) (f : α → PVWState) {y : β × PVWState}
    (hy : y ∈ (s >>= fun a => pure (r a, sanitizePVWState B q (f a))).eval.support) :
    sanitizePVWState B q y.2 = y.2 := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  rcases hy with ⟨a, _, rfl⟩
  exact sanitizePVWState_idem B q (f a)

private theorem pvwStepWith_sanitized (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (sR : ProbComp ℕ) (sE : ProbComp (ℕ × ℕ × ℕ × ℕ))
    (ocrs : Option PVWCRS) (q) (st : PVWState)
    {y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR q × PVWState}
    (hy : y ∈ (pvwStepWith F desc C sR sE ocrs q st).eval.support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  dsimp only [pvwStepWith] at hy
  generalize sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
    st = stS at hy
  rcases stS with ⟨sm, ct, rc, ro⟩
  rcases q with ⟨i, inp⟩ | (⟨⟩ | pk | ⟨⟩ | ctq | ⟨⟩) <;> dsimp only at hy
  · split_ifs at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases inp <;> cases sm <;> exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases inp with
      | query | send _ => exact mem_support_eval_pure_sanitized _ _ _ _ hy
      | choose b =>
        cases rc <;> cases ocrs <;>
          first
            | exact mem_support_eval_pure_sanitized _ _ _ _ hy
            | exact mem_support_eval_bind_pure_sanitized _ _ _ _ _ hy
  · exact mem_support_eval_pure_sanitized _ _ _ _ hy
  · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases sm <;> cases ct <;> cases ocrs <;>
        try exact mem_support_eval_pure_sanitized _ _ _ _ hy
      dsimp only at hy
      split_ifs at hy <;>
        first
          | exact mem_support_eval_pure_sanitized _ _ _ _ hy
          | (simp only [pvwSampleEncPairWith, bind_assoc, pure_bind] at hy
             exact mem_support_eval_bind_pure_sanitized _ _ _ _ _ hy)
  · exact mem_support_eval_pure_sanitized _ _ _ _ hy
  · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases ro <;> cases rc <;> try exact mem_support_eval_pure_sanitized _ _ _ _ hy
      split_ifs at hy <;> exact mem_support_eval_pure_sanitized _ _ _ _ hy
  · split_ifs at hy
    · exact mem_support_eval_pure_sanitized _ _ _ _ hy
    · cases ro <;> exact mem_support_eval_pure_sanitized _ _ _ _ hy

private theorem pvwFixedMachineWith_handle_sanitized (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) (C : Finset (Fin 2)) (sR : ProbComp ℕ)
    (sE : ProbComp (ℕ × ℕ × ℕ × ℕ)) (q) (st : PVWState) {y : PVWExecSpec q × PVWState}
    (hy : y ∈ (Machine.closeEval (((pvwFixedMachineWith F desc crs C sR sE).handle q).run
      st)).support) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) y.2 = y.2 := by
  rcases q with ⟨i, inp⟩ | _ | nq | _ | _
  case inl =>
    simp only [pvwFixedMachineWith, StateT.run, Machine.closeEval_sample] at hy
    exact pvwStepWith_sanitized F desc C sR sE (some crs) (.inl (i, inp)) st hy
  case inr.inr.inl =>
    simp only [pvwFixedMachineWith, StateT.run, Machine.closeEval_sample, ProbComp.eval_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact pvwStepWith_sanitized F desc C sR sE (some crs) (.inr nq) st hz
  all_goals
    simp only [pvwFixedMachineWith, StateT.run, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact sanitizePVWState_idem _ _ st

private theorem fixedCRSS_step (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C : Finset (Fin 2)) (q) (st : PVWState) (crs : PVWCRS)
    (hcrs : pvwClampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) crs = crs)
    (hst : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ))
      (F.order (d κ)) st = st) :
    Machine.closeEval (((corruptRouter C (pvwOTProtocol F d κ C)).handle q).run (st, crs)) =
      Machine.closeEval (((fixedCRSWithSampleS F d κ C).handle q).run (st, crs)) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | fq
  · exact fixedCRSS_step_inl F d κ C i x st crs hst
  · exact fixedCRSS_step_inr_inl F d κ C i x st crs hst
  · exact fixedCRSS_step_net F d κ C nq st crs
  · refine (closeEval_corruptRouter_fcrs (pvwOTHybrid F d) (pvwCRS F.toPrimeOrderGroupFamily d)
      κ C fq st crs).trans ?_
    rcases fq with ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
      simp only [fixedCRSWithSampleS, paramInitMachine, pvwFixedCRSMachineSampled,
        pvwFixedMachineWith, StateT.run, hcrs, hst, map_pure, Machine.closeEval_pure] <;> rfl

/-- Running the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` with `dummyAdversary`
is identically distributed to sampling `crs` from `pvwCRS` and running `pvwFixedCRSMachineSampled`
on that fixed `crs`. -/
theorem eval_exec_pvwOTProtocol_eq_fixedCRS {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C : Finset (Fin 2)) (prog : ProbOracleComp PVWExecSpec α) :
    ((corruptRouter C (pvwOTProtocol F d κ C)).run prog).eval =
      (pvwCRS F.toPrimeOrderGroupFamily d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachineSampled F (d κ) crs κ C).run prog).eval := by
  let M₁ := corruptRouter C (pvwOTProtocol F d κ C)
  let M₂ := fixedCRSWithSampleS F d κ C
  let castS : M₂.State → M₁.State := fun s => s
  let Inv : M₂.State → Prop := fun p =>
    pvwClampCRS (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) p.2 = p.2 ∧
      sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound (d κ)) (F.order (d κ)) p.1 = p.1
  have heq : (M₁.run prog).eval = (M₂.run prog).eval :=
    Machine.eval_run_eq_of_kernel M₁ M₂ Inv (fun s => PMF.pure (castS s))
      (fun q ⟨st, crs⟩ hs => by
        have hstep : Machine.closeEval ((M₁.handle q).run (castS (st, crs))) =
            Machine.closeEval ((M₂.handle q).run (st, crs)) :=
          fixedCRSS_step F d κ C q st crs hs.1 hs.2
        rw [PMF.pure_bind, hstep]
        simp only [PMF.pure_map]
        exact (PMF.bind_pure _).symm)
      (fun q ⟨st, crs⟩ hs y hm => by
        have hm' : y ∈ (Machine.closeEval ((fun x => (x.1, (x.2, crs))) <$>
            ((pvwFixedCRSMachineSampled F (d κ) crs κ C).handle q).run st)).support := hm
        rw [Machine.closeEval_map] at hm'
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm'
        exact ⟨hs.1, pvwFixedMachineWith_handle_sanitized F (d κ) crs C _ _ q st hz⟩)
      (by
        simp only [M₁, M₂, castS, corruptRouter, pvwOTProtocol, compose, Machine.comp, hybridWrap,
          pvwOTHybrid, pvwOTHybridAt, pvwOTHybridWith, fcrs, IdealFunctionality.toProtocol,
          fixedCRSWithSampleS, paramInitMachine, ProbComp.eval_bind, ProbComp.eval_map,
          ProbComp.eval_pure, PMF.pure_bind, PMF.bind_pure, ← PMF.bind_pure_comp]
        rfl)
      (fun s hs => by
        have hs' : s ∈ (ProbComp.eval ((fun p => (({} : PVWState), p)) <$>
          pvwCRS F.toPrimeOrderGroupFamily d κ)).support := hs
        rw [ProbComp.eval_map] at hs'
        obtain ⟨crs, hcrs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
        obtain ⟨α, y, rfl⟩ := exists_exponents_of_mem_support_pvwCRS _ _ _ hcrs
        exact ⟨pvwClampCRS_crsOfExponents _ _ _ _ _, rfl⟩) prog
  exact heq.trans (eval_run_paramInitMachine (pvwCRS F.toPrimeOrderGroupFamily d κ)
    ({} : PVWState) (fun crs => (pvwFixedCRSMachineSampled F (d κ) crs κ C).handle) prog)

/-! ### Switching `pvwFixedCRSMachineSampled` ↔ `pvwFixedCRSMachine` -/

private theorem pvwStepWith_flags_pure {β : Type} (B qOrd : ℕ) (r : β) (st st' : PVWState)
    (hrc : st'.recvChoice.isSome = st.recvChoice.isSome)
    (hct : st'.senderCT.isSome = st.senderCT.isSome) {P₁ P₂ : Prop} {y : β × PVWState}
    (hy : y ∈ (pure (r, sanitizePVWState B qOrd st') : ProbComp _).eval.support) :
    (st.recvChoice.isSome = true → y.2.recvChoice.isSome = true) ∧
      (st.senderCT.isSome = true → y.2.senderCT.isSome = true) ∧
      (P₁ → st.recvChoice.isSome = false → y.2.recvChoice.isSome = false) ∧
      (P₂ → st.senderCT.isSome = false → y.2.senderCT.isSome = false) := by
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  simp only [sanitizePVWState, Option.isSome_map, hrc, hct]
  exact ⟨id, id, fun _ => id, fun _ => id⟩

private theorem pvwStepWith_flags_bind_choose {B qOrd : ℕ} (b : Bool)
    (s : ProbComp ℕ) (f : ℕ → PVWState) (st : PVWState) (P₂ : Prop)
    (hrc : ∀ r, (f r).recvChoice.isSome = true)
    (hct : ∀ r, (f r).senderCT.isSome = st.senderCT.isSome)
    {y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR (.inl (1, .choose b)) ×
      PVWState}
    (hy : y ∈ (s >>= fun r => pure (none, sanitizePVWState B qOrd (f r))).eval.support) :
    (st.recvChoice.isSome = true → y.2.recvChoice.isSome = true) ∧
      (st.senderCT.isSome = true → y.2.senderCT.isSome = true) ∧
      ((∀ b', (Sum.inl (1, OTInput.choose b) : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) ≠
        .inl (1, .choose b')) → st.recvChoice.isSome = false → y.2.recvChoice.isSome = false) ∧
      (P₂ → st.senderCT.isSome = false → y.2.senderCT.isSome = false) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  rcases hy with ⟨r, _, rfl⟩
  simp only [sanitizePVWState, Option.isSome_map, hrc r, hct r]
  exact ⟨fun _ => trivial, id, fun h _ => (h b rfl).elim, fun _ => id⟩

private theorem pvwStepWith_flags_bind_ct {B qOrd : ℕ} (pk : PVWRecvMsg)
    (s : ProbComp PVWSendMsg) (f : PVWSendMsg → PVWState) (st : PVWState)
    (hrc : ∀ c, (f c).recvChoice.isSome = st.recvChoice.isSome)
    (hct : ∀ c, (f c).senderCT.isSome = true)
    {y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR (.inr (.deliverPK pk)) ×
      PVWState}
    (hy : y ∈ (s >>= fun c => pure (.ack, sanitizePVWState B qOrd (f c))).eval.support) :
    (st.recvChoice.isSome = true → y.2.recvChoice.isSome = true) ∧
      (st.senderCT.isSome = true → y.2.senderCT.isSome = true) ∧
      ((∀ b, (Sum.inr (.deliverPK pk) : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) ≠ .inl (1, .choose b)) →
        st.recvChoice.isSome = false → y.2.recvChoice.isSome = false) ∧
      ((∀ pk', (Sum.inr (.deliverPK pk) : (Fin 2 × OTInput Bool) ⊕ PVWNetQ) ≠
          .inr (.deliverPK pk')) →
        st.senderCT.isSome = false → y.2.senderCT.isSome = false) := by
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hy
  rcases hy with ⟨c, _, rfl⟩
  simp only [sanitizePVWState, Option.isSome_map, hrc c, hct c]
  exact ⟨id, fun _ => trivial, fun _ => id, fun h _ => (h pk rfl).elim⟩

private theorem pvwStepWith_flags (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (sR : ProbComp ℕ) (sE : ProbComp (ℕ × ℕ × ℕ × ℕ))
    (ocrs : Option PVWCRS) (q) (st : PVWState)
    {y : protocolSpec 2 (OTInput Bool) (OTOutput Bool) PVWNetQ PVWNetR q × PVWState}
    (hy : y ∈ (pvwStepWith F desc C sR sE ocrs q st).eval.support) :
    (st.recvChoice.isSome = true → y.2.recvChoice.isSome = true) ∧
      (st.senderCT.isSome = true → y.2.senderCT.isSome = true) ∧
      ((∀ b, q ≠ .inl (1, .choose b)) → st.recvChoice.isSome = false →
        y.2.recvChoice.isSome = false) ∧
      ((∀ pk, q ≠ .inr (.deliverPK pk)) → st.senderCT.isSome = false →
        y.2.senderCT.isSome = false) := by
  have hsR0 : (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
      st).recvChoice.isSome = st.recvChoice.isSome := by simp [sanitizePVWState]
  have hsE0 : (sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
      st).senderCT.isSome = st.senderCT.isSome := by simp [sanitizePVWState]
  dsimp only [pvwStepWith] at hy
  generalize hstS : sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
    (F.order desc) st = stS at hy
  rw [hstS] at hsR0 hsE0
  rcases stS with ⟨sm, ct, rc, ro⟩
  dsimp only at hsR0 hsE0
  rcases q with ⟨i, inp⟩ | (⟨⟩ | pk | ⟨⟩ | ctq | ⟨⟩) <;> dsimp only at hy
  · split_ifs at hy
    · exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
    · cases inp <;> cases sm <;> exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
    · cases inp with
      | query | send _ => exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
      | choose b =>
        cases rc <;> cases ocrs <;> try exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
        have hi1 : i = 1 := by fin_cases i <;> [contradiction; rfl]
        subst hi1
        exact pvwStepWith_flags_bind_choose b sR _ st _ (fun _ => rfl) (fun _ => hsE0) hy
  · exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
  · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] at hy
    · exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
    · cases sm <;> cases ct <;> cases ocrs <;>
        try exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
      dsimp only at hy
      split_ifs at hy <;>
        first
          | exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
          | exact pvwStepWith_flags_bind_ct pk _ _ st (fun _ => hsR0) (fun _ => rfl) hy
  · exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
  · by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hy
    · exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
    · cases ro <;> cases rc <;> try exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
      split_ifs at hy <;> exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
  · split_ifs at hy
    · exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy
    · cases ro <;> exact pvwStepWith_flags_pure _ _ _ st _ hsR0 hsE0 hy

private theorem pvwFixedMachineWith_flags (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (sR : ProbComp ℕ) (sE : ProbComp (ℕ × ℕ × ℕ × ℕ))
    (q) (st : PVWState) {y : PVWExecSpec q × PVWState}
    (hy : y ∈ (Machine.closeEval (((pvwFixedMachineWith F desc crs C sR sE).handle q).run
      st)).support) :
    (st.recvChoice.isSome = true → y.2.recvChoice.isSome = true) ∧
      (st.senderCT.isSome = true → y.2.senderCT.isSome = true) ∧
      ((∀ b, q ≠ .inl (1, .choose b)) → st.recvChoice.isSome = false →
        y.2.recvChoice.isSome = false) ∧
      ((∀ pk, q ≠ .inr (.inr (.inl (.deliverPK pk)))) → st.senderCT.isSome = false →
        y.2.senderCT.isSome = false) := by
  rcases q with ⟨i, inp⟩ | _ | nq | _ | _
  case inl =>
    simp only [pvwFixedMachineWith, StateT.run, Machine.closeEval_sample] at hy
    obtain ⟨h1, h2, h3, h4⟩ := pvwStepWith_flags F desc C sR sE (some crs) (.inl (i, inp)) st hy
    exact ⟨h1, h2, fun h => h3 (fun b he => h b (by cases he; rfl)),
      fun _ => h4 (fun _ h => by cases h)⟩
  case inr.inr.inl =>
    simp only [pvwFixedMachineWith, StateT.run, Machine.closeEval_sample, ProbComp.eval_map] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨h1, h2, h3, h4⟩ := pvwStepWith_flags F desc C sR sE (some crs) (.inr nq) st hz
    exact ⟨h1, h2, fun _ => h3 (fun _ h => by cases h),
      fun h => h4 (fun pk he => h pk (by cases he; rfl))⟩
  all_goals
    simp only [pvwFixedMachineWith, StateT.run, Machine.closeEval_pure] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    simp only [sanitizePVWState, Option.isSome_map]
    exact ⟨id, id, fun _ => id, fun _ => id⟩

private theorem pvwFixedMachineWith_presample_sR (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    (sE : ProbComp (ℕ × ℕ × ℕ × ℕ)) (s : ProbComp ℕ) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwFixedMachineWith F desc crs C s sE).run prog).eval =
      s.eval.bind fun r =>
        ((pvwFixedMachineWith F desc crs C (pure r) sE).run prog).eval := by
  refine eval_run_presample_once
    (fun sR => (pvwFixedMachineWith F desc crs C sR sE).handle) s (fun st => st.recvChoice.isSome)
    {} rfl (fun q st hu p hp => (pvwFixedMachineWith_flags F desc crs C s sE q st hp).1 hu)
    (fun q st hu r _ => ?_) (fun q st hu => ?_) prog
  · rcases q with ⟨i, x⟩ | _ | (⟨⟩ | _ | ⟨⟩ | _ | ⟨⟩) | _ | _ <;> try rfl
    dsimp only [pvwFixedMachineWith, pvwStepWith, StateT.run]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
    · by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
      · simp only [hi, hi0, ↓reduceIte]
        cases x with
        | send _ | query => rfl
        | choose _ =>
          cases hrc : st.recvChoice with
          | none => simp only [hrc, Option.isSome_none, Bool.false_eq_true] at hu
          | some _ => simp only [sanitizePVWState, hrc, Option.map_some]
  · by_cases hq : ∃ b, q = .inl (1, .choose b)
    · rcases hq with ⟨b, rfl⟩
      cases hrc : st.recvChoice with
      | some _ => simp only [hrc, Option.isSome_some, Bool.true_eq_false] at hu
      | none =>
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        refine Or.inr ⟨?_, fun r _ p hp => ?_⟩
        · simp only [pvwFixedMachineWith, pvwStepWith, StateT.run, h1, h10, ↓reduceIte,
            sanitizePVWState, hrc, Option.map_none, Machine.closeEval_sample, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind]
        · simp only [pvwFixedMachineWith, pvwStepWith, StateT.run, h1, h10, ↓reduceIte,
            sanitizePVWState, hrc, Option.map_none, Machine.closeEval_sample, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind, PMF.mem_support_pure_iff] at hp
          cases hp
          rfl
    · refine Or.inl ⟨fun r _ => ?_, fun p hp =>
        (pvwFixedMachineWith_flags F desc crs C s sE q st hp).2.2.1 (fun b h => hq ⟨b, h⟩) hu⟩
      rcases q with ⟨i, x⟩ | _ | (⟨⟩ | _ | ⟨⟩ | _ | ⟨⟩) | _ | _ <;> try rfl
      dsimp only [pvwFixedMachineWith, pvwStepWith, StateT.run]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte]
      · have hi1 : i = 1 := by fin_cases i <;> [exact (hi0 rfl).elim; rfl]
        subst hi1
        cases x with
        | choose b => exact (hq ⟨b, rfl⟩).elim
        | query | send _ => simp only [hi0, ↓reduceIte]

private theorem pvwFixedMachineWith_switch_sR (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (sE : ProbComp (ℕ × ℕ × ℕ × ℕ)) (κ : ℕ)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let Fp := F.toPrimeOrderGroupFamily
    Game.advantage
      ((pvwFixedMachineWith F desc crs C (Fp.sampleExp κ desc) sE).run prog).eval
      ((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc)) sE).run prog).eval ≤
      if (1 : Fin 2) ∈ C then 0 else 1 / 2 ^ κ := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte]
    have heq : ((pvwFixedMachineWith F desc crs C (F.toPrimeOrderGroupFamily.sampleExp κ desc)
          sE).run prog).eval =
        ((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc)) sE).run prog).eval := by
      refine eval_run_eq_of_same_type (pure ({} : PVWState)) (pure {}) _ _ (fun _ => True)
        rfl (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun q st _ => ?_) prog
      rcases q with ⟨i, x⟩ | _ | (⟨⟩ | _ | ⟨⟩ | _ | ⟨⟩) | _ | _ <;> try rfl
      by_cases hi : i ∈ C
      · dsimp only [pvwFixedMachineWith, pvwStepWith, StateT.run]
        simp only [hi, ↓reduceIte]
      · have hi0 : i = 0 := by fin_cases i <;> [rfl; exact (hi h1).elim]
        subst hi0
        dsimp only [pvwFixedMachineWith, pvwStepWith, StateT.run]
        simp only [hi, ↓reduceIte]
    rw [heq, Game.advantage_self]
  · simp only [h1, ↓reduceIte]
    rw [pvwFixedMachineWith_presample_sR F desc crs h1 sE _ prog,
      pvwFixedMachineWith_presample_sR F desc crs h1 sE _ prog]
    exact advantage_bind_sampleExp_pvwUnifExp_le F.toPrimeOrderGroupFamily κ desc _

private theorem pvwFixedMachineWith_presample_sE_deliverPK (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (sR : ProbComp ℕ)
    (s : ProbComp (ℕ × ℕ × ℕ × ℕ)) (pk : PVWRecvMsg) (st : PVWState) (hct : st.senderCT = none) :
    let step (e : ProbComp (ℕ × ℕ × ℕ × ℕ)) := Machine.closeEval
      (((pvwFixedMachineWith F desc crs C sR e).handle (.inr (.inr (.inl (.deliverPK pk))))).run st)
    ((∀ r ∈ s.eval.support, step (pure r) = step s) ∧
      ∀ p ∈ (step s).support, p.2.senderCT.isSome = false) ∨
    (step s = s.eval.bind (fun r => step (pure r)) ∧
      ∀ r ∈ s.eval.support, ∀ p ∈ (step (pure r)).support, p.2.senderCT.isSome = true) := by
  dsimp only
  cases hsm : st.senderMsgs with
  | none =>
    refine Or.inl ⟨fun _ _ => ?_, fun p hp => ?_⟩
    · simp only [pvwFixedMachineWith, pvwStepWith, StateT.run, h0, ↓reduceIte,
        sanitizePVWState, hsm]
    · simp only [pvwFixedMachineWith, pvwStepWith, StateT.run, h0, ↓reduceIte, sanitizePVWState,
        hsm, hct, Option.map_none, Machine.closeEval_sample, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.pure_map] at hp
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
      rfl
  | some msgs =>
    let B := F.toPrimeOrderGroupFamily.elemLenBound desc
    let qOrd := F.order desc
    let cond : Bool := if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
      else (sanitizePVWState B qOrd st).recvChoice.map (·.pk) == some pk
    have hstep (e : ProbComp (ℕ × ℕ × ℕ × ℕ)) :
        Machine.closeEval (((pvwFixedMachineWith F desc crs C sR e).handle
          (.inr (.inr (.inl (.deliverPK pk))))).run st) =
        if cond = true then
          e.eval.bind fun (s₀, t₀, s₁, t₁) =>
            PMF.pure (.inr (.inl .ack), sanitizePVWState B qOrd
              { sanitizePVWState B qOrd st with senderCT := some (pvwEncryptPair
                  F.toPrimeOrderGroupFamily desc (pvwClampCRS B crs) (pvwClampRecvMsg B pk)
                  s₀ t₀ s₁ t₁ msgs) })
        else PMF.pure (.inr (.inl .ack), sanitizePVWState B qOrd (sanitizePVWState B qOrd st)) := by
      dsimp only [pvwFixedMachineWith, pvwStepWith, StateT.run, cond, B, qOrd]
      simp only [h0, ↓reduceIte, sanitizePVWState, hsm, hct, Option.map_none]
      split_ifs <;>
        simp only [pvwSampleEncPairWith, Machine.closeEval_sample, ProbComp.eval_map,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
          PMF.pure_map]
    simp_rw [hstep]
    cases hok : cond with
    | true =>
      refine Or.inr ⟨?_, fun r _ p hp => ?_⟩
      · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        rfl
      · simp only [↓reduceIte, ProbComp.eval_pure, PMF.pure_bind] at hp
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
        rfl
    | false =>
      refine Or.inl ⟨fun _ _ => rfl, fun p hp => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
      simp only [sanitizePVWState, hct, Option.map_none, Option.isSome_none]

private theorem pvwFixedMachineWith_presample_sE (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (crs : PVWCRS) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (sR : ProbComp ℕ) (s : ProbComp (ℕ × ℕ × ℕ × ℕ)) (prog : ProbOracleComp PVWExecSpec Bool) :
    ((pvwFixedMachineWith F desc crs C sR s).run prog).eval =
      s.eval.bind fun r =>
        ((pvwFixedMachineWith F desc crs C sR (pure r)).run prog).eval := by
  refine eval_run_presample_once
    (fun sE => (pvwFixedMachineWith F desc crs C sR sE).handle) s (fun st => st.senderCT.isSome)
    {} rfl (fun q st hu p hp => (pvwFixedMachineWith_flags F desc crs C sR s q st hp).2.1 hu)
    (fun q st hu r _ => ?_) (fun q st hu => ?_) prog
  · rcases q with _ | _ | (⟨⟩ | pk | ⟨⟩ | _ | ⟨⟩) | _ | _
    case inr.inr.inl.deliverPK =>
      cases hct : st.senderCT with
      | none => simp only [hct, Option.isSome_none, Bool.false_eq_true] at hu
      | some _ =>
        dsimp only [pvwFixedMachineWith, pvwStepWith, StateT.run]
        simp only [h0, ↓reduceIte, sanitizePVWState, hct, Option.map_some]
        cases st.senderMsgs <;> rfl
    all_goals rfl
  · cases hct : st.senderCT with
    | some _ => simp only [hct, Option.isSome_some, Bool.true_eq_false] at hu
    | none =>
      rcases q with _ | _ | (⟨⟩ | pk | ⟨⟩ | _ | ⟨⟩) | _ | _
      case inr.inr.inl.deliverPK =>
        exact pvwFixedMachineWith_presample_sE_deliverPK F desc crs h0 sR s pk st hct
      all_goals
        exact Or.inl ⟨fun _ _ => rfl, fun p hp =>
          (pvwFixedMachineWith_flags F desc crs C sR s _ st hp).2.2.2 (fun _ h => by cases h) hu⟩

private theorem pvwFixedMachineWith_switch_sE (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : PVWCRS) (C : Finset (Fin 2)) (sR : ProbComp ℕ) (κ : ℕ)
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let Fp := F.toPrimeOrderGroupFamily
    Game.advantage
      ((pvwFixedMachineWith F desc crs C sR (pvwQuadSample (Fp.sampleExp κ desc))).run prog).eval
      ((pvwFixedMachineWith F desc crs C sR (pvwQuadSample (pvwUnifExp (F.order desc)))).run
        prog).eval ≤ if (0 : Fin 2) ∈ C then 0 else 4 / 2 ^ κ := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    have heq : ((pvwFixedMachineWith F desc crs C sR
          (pvwQuadSample (F.toPrimeOrderGroupFamily.sampleExp κ desc))).run prog).eval =
        ((pvwFixedMachineWith F desc crs C sR
          (pvwQuadSample (pvwUnifExp (F.order desc)))).run prog).eval := by
      refine eval_run_eq_of_same_type (pure ({} : PVWState)) (pure {})
        (pvwFixedMachineWith F desc crs C sR
          (pvwQuadSample (F.toPrimeOrderGroupFamily.sampleExp κ desc))).handle
        (pvwFixedMachineWith F desc crs C sR (pvwQuadSample (pvwUnifExp (F.order desc)))).handle
        (fun _ => True) rfl (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun q st _ => ?_) prog
      rcases q with _ | _ | (⟨⟩ | _ | ⟨⟩ | _ | ⟨⟩) | _ | _
      case inr.inr.inl.deliverPK =>
        dsimp only [pvwFixedMachineWith, pvwStepWith, StateT.run]
        simp only [h0, ↓reduceIte]
      all_goals rfl
    rw [heq, Game.advantage_self]
  · simp only [h0, ↓reduceIte]
    rw [pvwFixedMachineWith_presample_sE F desc crs h0 sR _ prog,
      pvwFixedMachineWith_presample_sE F desc crs h0 sR _ prog]
    exact advantage_bind_pvwQuadSample_le F.toPrimeOrderGroupFamily κ desc _

private structure PVWCanonInv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (st : PVWState) :
    Prop where
  hct : ∀ sm, st.senderCT = some sm →
    pvwClampSendMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) sm = sm
  hrc : ∀ rc, st.recvChoice = some rc →
    rc.rand < F.order desc ∧
      ∃ A B : F.Carrier desc, rc.pk = { a := F.encode desc A, b := F.encode desc B }

private theorem PVWCanonInv.sanitize {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {st : PVWState} (h : PVWCanonInv F desc st) :
    sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc) st = st := by
  cases st with
  | mk sm ct rc ro =>
    simp only [sanitizePVWState, PVWState.mk.injEq, true_and, and_true]
    exact ⟨by cases ct with | none => rfl | some s => simp [h.hct s rfl],
      by cases rc with
      | none => rfl
      | some r =>
        obtain ⟨hlt, A, B, hpk⟩ := h.hrc r rfl
        have hcl : pvwClampRecvMsg (F.toPrimeOrderGroupFamily.elemLenBound desc) r.pk = r.pk :=
          hpk ▸ pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B
        simp [Nat.mod_eq_of_lt hlt, hcl]⟩

private theorem pvwUnifExp_lt {q r : ℕ} [NeZero q] (hr : r ∈ (pvwUnifExp q).eval.support) :
    r < q := by
  simp only [pvwUnifExp, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨i, _, rfl⟩
  have hq := NeZero.pos q
  omega

private theorem pvwCanon_pure_same {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {α : Type} (a : α) {st : PVWState} (hst : PVWCanonInv F desc st) :
    PMF.pure (a, st) = PMF.pure (a, st) ∧
      ∀ p ∈ (PMF.pure (a, st)).support, PVWCanonInv F desc p.2 :=
  ⟨rfl, fun p hp => by
    rw [PMF.mem_support_pure_iff] at hp
    subst hp
    exact hst⟩

private theorem pvwCanon_pure_upd {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {α : Type} (a : α) {st : PVWState} (hst : PVWCanonInv F desc st)
    (sm : Option (OTMessages Bool)) (ro : Option (OTOutput Bool)) :
    PMF.pure (a, sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc)
      (F.order desc) (PVWState.mk sm st.senderCT st.recvChoice ro)) =
    PMF.pure (a, PVWState.mk sm st.senderCT st.recvChoice ro) ∧
    ∀ p ∈ (PMF.pure (a, PVWState.mk sm st.senderCT st.recvChoice ro)).support,
      PVWCanonInv F desc p.2 :=
  ⟨by rw [PVWCanonInv.sanitize (st := PVWState.mk sm st.senderCT st.recvChoice ro)
        ⟨hst.hct, hst.hrc⟩],
   fun p hp => by
     rw [PMF.mem_support_pure_iff] at hp
     subst hp
     exact ⟨hst.hct, hst.hrc⟩⟩

private theorem pvwQuadSample_closeEval_eq {α σ : Type} (u : ProbComp ℕ)
    (f₁ f₂ : ℕ → ℕ → ℕ → ℕ → α × σ) (Inv : σ → Prop)
    (heq : ∀ s₀ t₀ s₁ t₁, f₁ s₀ t₀ s₁ t₁ = f₂ s₀ t₀ s₁ t₁)
    (hinv : ∀ s₀ t₀ s₁ t₁, Inv (f₂ s₀ t₀ s₁ t₁).2) :
    (u.eval.bind fun s₀ => u.eval.bind fun t₀ => u.eval.bind fun s₁ => u.eval.bind fun t₁ =>
      PMF.pure (f₁ s₀ t₀ s₁ t₁)) =
      (u.eval.bind fun s₀ => u.eval.bind fun t₀ => u.eval.bind fun s₁ => u.eval.bind fun t₁ =>
        PMF.pure (f₂ s₀ t₀ s₁ t₁)) ∧
      ∀ p ∈ (u.eval.bind fun s₀ => u.eval.bind fun t₀ => u.eval.bind fun s₁ => u.eval.bind
        fun t₁ => PMF.pure (f₂ s₀ t₀ s₁ t₁)).support, Inv p.2 := by
  refine ⟨congrArg _ (funext fun s₀ => congrArg _ (funext fun t₀ =>
    congrArg _ (funext fun s₁ => congrArg _ (funext fun t₁ => congrArg PMF.pure (heq _ _ _ _))))),
    fun p hp => ?_⟩
  supp_cases hp
  exact hinv _ _ _ _

private theorem pvwFixedMachineWith_ideal_deliverPK_ok (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (C : Finset (Fin 2)) (pk : PVWRecvMsg)
    (st : PVWState) (hst : PVWCanonInv F desc st) (msgs : OTMessages Bool)
    (h0 : (0 : Fin 2) ∉ C) (hsm : st.senderMsgs = some msgs) (hct : st.senderCT = none)
    (hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
      else st.recvChoice.map (·.pk) == some pk) = true) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    Machine.closeEval (((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc))
      (pvwQuadSample (pvwUnifExp (F.order desc)))).handle (.inr (.inr (.inl (.deliverPK pk))))).run
        st) =
    Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
      (.inr (.inr (.inl (.deliverPK pk))))).run st) ∧
    ∀ p ∈ (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
      (.inr (.inr (.inl (.deliverPK pk))))).run st)).support, PVWCanonInv F desc p.2 := by
  have hcrs := pvwClampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
  rw [hst.sanitize]
  simp only [h0, ↓reduceIte, hsm, hct, hok]
  have hpk : ∃ A B : F.Carrier desc, pk = { a := F.encode desc A, b := F.encode desc B } := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem hok.1
      obtain ⟨B, _, hB⟩ := F.exists_decode_eq_some_of_isElem hok.2
      exact ⟨A, B, by cases pk; simp [hA, hB]⟩
    · simp only [h1, ↓reduceIte, beq_iff_eq] at hok
      cases hrc : st.recvChoice with
      | none => simp only [hrc, Option.map_none, reduceCtorEq] at hok
      | some rc =>
        simp only [hrc, Option.map_some, Option.some.injEq] at hok
        obtain ⟨_, A, B, hAB⟩ := hst.hrc rc hrc
        exact ⟨A, B, hok.symm.trans hAB⟩
  obtain ⟨A, B, rfl⟩ := hpk
  have hcl := pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B
  simp only [hcrs, hcl, pvwSampleEncPairWith, pvwQuadSample, pvwSampleEncPair,
    Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map]
  refine pvwQuadSample_closeEval_eq (pvwUnifExp (F.order desc)) _ _ (PVWCanonInv F desc)
    (fun s₀ t₀ s₁ t₁ => ?_) (fun s₀ t₀ s₁ t₁ => ?_)
  · have hst' : PVWCanonInv F desc { st with senderCT := some (pvwEncryptPair
        F.toPrimeOrderGroupFamily desc (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z)
        { a := F.encode desc A, b := F.encode desc B } s₀ t₀ s₁ t₁ msgs) } :=
      ⟨fun _ h => by
        cases h
        exact pvwClampSendMsg_encryptPair _ _ α y z A B s₀ t₀ s₁ t₁ msgs, hst.hrc⟩
    have hs' := hst'.sanitize
    rw [hsm] at hs'
    exact Prod.ext rfl hs'
  · exact ⟨fun _ h => by
      cases h
      exact pvwClampSendMsg_encryptPair _ _ α y z A B s₀ t₀ s₁ t₁ msgs, hst.hrc⟩

private theorem pvwFixedMachineWith_ideal_deliverPK (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (C : Finset (Fin 2)) (pk : PVWRecvMsg)
    (st : PVWState) (hst : PVWCanonInv F desc st) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    Machine.closeEval (((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc))
      (pvwQuadSample (pvwUnifExp (F.order desc)))).handle (.inr (.inr (.inl (.deliverPK pk))))).run
        st) =
    Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
      (.inr (.inr (.inl (.deliverPK pk))))).run st) ∧
    ∀ p ∈ (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
      (.inr (.inr (.inl (.deliverPK pk))))).run st)).support, PVWCanonInv F desc p.2 := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
    rw [hst.sanitize]
    simp only [h0, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_map]
    rw [hst.sanitize]
    exact pvwCanon_pure_same _ hst
  · cases hsm : st.senderMsgs <;> cases hct : st.senderCT
    case some.none msgs =>
      by_cases hok : (if (1 : Fin 2) ∈ C then F.isElem (desc, pk.a) && F.isElem (desc, pk.b)
          else st.recvChoice.map (·.pk) == some pk) = true
      · exact pvwFixedMachineWith_ideal_deliverPK_ok F desc α y z C pk st hst msgs h0 hsm hct hok
      · dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
        rw [hst.sanitize]
        simp only [h0, ↓reduceIte, hsm, hct, hok, Bool.false_eq_true, Machine.closeEval_sample,
          Machine.closeEval_pure, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
        rw [hst.sanitize]
        exact pvwCanon_pure_same _ hst
    all_goals
      dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
      rw [hst.sanitize]
      simp only [h0, ↓reduceIte, hsm, hct, Machine.closeEval_sample, Machine.closeEval_pure,
        ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
      rw [hst.sanitize]
      exact pvwCanon_pure_same _ hst

private theorem pvwFixedMachineWith_ideal_choose (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (C : Finset (Fin 2)) (i : Fin 2) (b : Bool)
    (st : PVWState) (hst : PVWCanonInv F desc st) (hi : i ∉ C) (hi0 : i ≠ 0)
    (hrc : st.recvChoice = none) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    Machine.closeEval (((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc))
      (pvwQuadSample (pvwUnifExp (F.order desc)))).handle (.inl (i, .choose b))).run st) =
    Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle (.inl (i, .choose b))).run st) ∧
    ∀ p ∈ (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
      (.inl (i, .choose b))).run st)).support, PVWCanonInv F desc p.2 := by
  have hcrs := pvwClampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
  rw [hst.sanitize]
  simp only [hi, hi0, ↓reduceIte, hrc]
  refine ⟨?_, fun p hp => ?_⟩
  · simp only [Machine.closeEval_sample, Machine.closeEval_bind, Machine.closeEval_pure,
      ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hlt := pvwUnifExp_lt hr
    have hst' : PVWCanonInv F desc { st with recvChoice := some ⟨b, r, pvwChoosePK
        F.toPrimeOrderGroupFamily desc
        (pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z) b r⟩ } :=
      ⟨hst.hct, fun _ heq => by
        cases heq
        refine ⟨hlt, ?_⟩
        rw [pvwChoosePK_crsOfExponents]
        cases b <;> exact ⟨_, _, rfl⟩⟩
    simp only [Nat.mod_eq_of_lt hlt, hcrs, hst'.sanitize]
  · erw [Machine.closeEval_bind, Machine.closeEval_sample, PMF.mem_support_bind_iff] at hp
    rcases hp with ⟨r, hr, hp⟩
    rw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hp
    subst hp
    refine ⟨hst.hct, fun _ heq => by
      cases heq
      refine ⟨pvwUnifExp_lt hr, ?_⟩
      rw [pvwChoosePK_crsOfExponents]
      cases b <;> exact ⟨_, _, rfl⟩⟩

private theorem pvwFixedMachineWith_ideal_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput Bool)
    (st : PVWState) (hst : PVWCanonInv F desc st) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    Machine.closeEval (((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc))
      (pvwQuadSample (pvwUnifExp (F.order desc)))).handle (.inl (i, x))).run st) =
    Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle (.inl (i, x))).run st) ∧
    ∀ p ∈ (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle
      (.inl (i, x))).run st)).support, PVWCanonInv F desc p.2 := by
  by_cases hi : i ∈ C
  · dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
    rw [hst.sanitize]
    simp only [hi, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_pure]
    rw [hst.sanitize]
    exact pvwCanon_pure_same _ hst
  · by_cases hi0 : i = 0
    · dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
      rw [hst.sanitize]
      subst hi0
      simp only [hi, ↓reduceIte]
      cases x <;> cases st.senderMsgs <;>
        simp only [Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_pure] <;>
        first | (rw [hst.sanitize]; exact pvwCanon_pure_same _ hst)
              | exact pvwCanon_pure_upd _ hst _ _
    · cases x with
      | choose b =>
        cases hrc : st.recvChoice with
        | none => exact pvwFixedMachineWith_ideal_choose F desc α y z C i b st hst hi hi0 hrc
        | some _ =>
          dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
          rw [hst.sanitize]
          simp only [hi, hi0, ↓reduceIte, hrc, Machine.closeEval_sample, Machine.closeEval_pure,
            ProbComp.eval_pure]
          rw [hst.sanitize]
          exact pvwCanon_pure_same _ hst
      | query | send _ =>
        dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
        rw [hst.sanitize]
        simp only [hi, hi0, ↓reduceIte, Machine.closeEval_sample, Machine.closeEval_pure,
          ProbComp.eval_pure]
        rw [hst.sanitize]
        exact pvwCanon_pure_same _ hst

private theorem pvwCanon_pure_map_same {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {α β : Type} (f : α → β) (a : α) {st : PVWState} (hst : PVWCanonInv F desc st) :
    Machine.closeEval (ProbOracleComp.sample ((fun p : α × PVWState => (f p.1, p.2)) <$>
        (pure (a, sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
          st) : ProbComp _))) = Machine.closeEval (pure (f a, st)) ∧
      ∀ p ∈ (Machine.closeEval (pure (f a, st))).support, PVWCanonInv F desc p.2 := by
  simp only [Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_map, hst.sanitize]
  exact ⟨trivial, (pvwCanon_pure_same (f a) hst).2⟩

private theorem pvwCanon_pure_map_upd {F : DecodablePrimeOrderGroupFamily} {desc : F.Desc}
    {α β : Type} (f : α → β) (a : α) {st : PVWState} (hst : PVWCanonInv F desc st)
    (sm : Option (OTMessages Bool)) (ro : Option (OTOutput Bool)) :
    Machine.closeEval (ProbOracleComp.sample ((fun p : α × PVWState => (f p.1, p.2)) <$>
        (pure (a, sanitizePVWState (F.toPrimeOrderGroupFamily.elemLenBound desc) (F.order desc)
          (PVWState.mk sm st.senderCT st.recvChoice ro)) : ProbComp _))) =
      Machine.closeEval (pure (f a, PVWState.mk sm st.senderCT st.recvChoice ro)) ∧
      ∀ p ∈ (Machine.closeEval (pure (f a, PVWState.mk sm st.senderCT st.recvChoice ro))).support,
        PVWCanonInv F desc p.2 := by
  simp only [Machine.closeEval_sample, Machine.closeEval_pure, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_map]
  exact pvwCanon_pure_upd (f a) hst sm ro

private theorem pvwFixedMachineWith_ideal_step (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (C : Finset (Fin 2)) (q) (st : PVWState)
    (hst : PVWCanonInv F desc st) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    Machine.closeEval (((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc))
      (pvwQuadSample (pvwUnifExp (F.order desc)))).handle q).run st) =
    Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle q).run st) ∧
    ∀ p ∈ (Machine.closeEval (((pvwFixedCRSMachine F desc crs C).handle q).run st)).support,
      PVWCanonInv F desc p.2 := by
  have hcrs := pvwClampCRS_crsOfExponents F.toPrimeOrderGroupFamily desc α y z
  let f : PVWNetR → RoutedNetR (OTOutput Bool) PVWFullNetR := fun r => .inr (.inl r)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq | ⟨i, ⟨⟩⟩ | ⟨⟩
  · exact pvwFixedMachineWith_ideal_inl F desc α y z C i x st hst
  · simp only [pvwFixedMachineWith, pvwFixedCRSMachine, StateT.run, Machine.closeEval_pure]
    rw [hst.sanitize]
    exact pvwCanon_pure_same _ hst
  · cases nq with
    | deliverPK pk => exact pvwFixedMachineWith_ideal_deliverPK F desc α y z C pk st hst
    | readPK | readCT =>
      dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
      rw [hst.sanitize]
      exact pvwCanon_pure_map_same f _ hst
    | deliverCT ct =>
      dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
      rw [hst.sanitize]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]
        exact pvwCanon_pure_map_same f _ hst
      · simp only [h1, ↓reduceIte]
        cases st.recvOut <;> cases hrc : st.recvChoice <;>
          try exact pvwCanon_pure_map_same f _ hst
        dsimp only
        split_ifs
        · rw [← hrc]
          exact pvwCanon_pure_map_upd f _ hst _ _
        · exact pvwCanon_pure_map_same f _ hst
    | abort =>
      dsimp only [pvwFixedMachineWith, pvwStepWith, pvwFixedCRSMachine, StateT.run]
      rw [hst.sanitize]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]
        exact pvwCanon_pure_map_same f _ hst
      · simp only [h1, ↓reduceIte]
        cases st.recvOut <;>
          first | exact pvwCanon_pure_map_same f _ hst | exact pvwCanon_pure_map_upd f _ hst _ _
  all_goals
    simp only [pvwFixedMachineWith, pvwFixedCRSMachine, StateT.run, Machine.closeEval_pure]
    rw [hcrs, hst.sanitize]
    exact pvwCanon_pure_same _ hst

/-- On any canonical CRS `pvwCRSOfExponents`, switching `pvwFixedCRSMachineSampled` (`sampleExp` +
sanitization) to `pvwFixedCRSMachine` (`pvwUnifExp`) changes the output distribution by at most
`((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`5 / 2 ^ κ`, `1 / 2 ^ κ`, `4 / 2 ^ κ`, `0` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem advantage_pvwFixedCRSMachineSampled_le (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp PVWExecSpec Bool) :
    let crs := pvwCRSOfExponents F.toPrimeOrderGroupFamily desc α y z
    Game.advantage ((pvwFixedCRSMachineSampled F desc crs κ C).run prog).eval
      ((pvwFixedCRSMachine F desc crs C).run prog).eval ≤
      ((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ := by
  dsimp only
  let Fp := F.toPrimeOrderGroupFamily
  let crs := pvwCRSOfExponents Fp desc α y z
  have hI : ((pvwFixedMachineWith F desc crs C (pvwUnifExp (F.order desc))
        (pvwQuadSample (pvwUnifExp (F.order desc)))).run prog).eval =
      ((pvwFixedCRSMachine F desc crs C).run prog).eval :=
    eval_run_eq_of_same_type (pure ({} : PVWState)) (pure {}) _ _ (PVWCanonInv F desc) rfl
      (fun s hs => by
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
        subst hs
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
      (fun q st hst p hp => (pvwFixedMachineWith_ideal_step F desc α y z C q st hst).2 p hp)
      (fun q st hst => (pvwFixedMachineWith_ideal_step F desc α y z C q st hst).1) prog
  rw [← hI]
  have h1 := pvwFixedMachineWith_switch_sR F desc crs C (pvwQuadSample (Fp.sampleExp κ desc)) κ prog
  have h2 := pvwFixedMachineWith_switch_sE F desc crs C (pvwUnifExp (F.order desc)) κ prog
  refine (Game.advantage_triangle _ _ _).trans ((add_le_add h1 h2).trans ?_)
  by_cases h1c : (1 : Fin 2) ∈ C <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
    simp only [h1c, h0, ↓reduceIte, zero_add, add_zero, zero_div, le_rfl]
  rw [← add_div]

/-- Switching the fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` to
`pvwOTProtocolIdeal` under `dummyAdversary` changes the output distribution by at most
`(2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ`
(`7 / 2 ^ κ`, `3 / 2 ^ κ`, `6 / 2 ^ κ`, `2 / 2 ^ κ` on `∅`, `{0}`, `{1}`, `{0, 1}`). -/
theorem advantage_pvwOTProtocol_ideal_le (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (Z : PVWEnvironment) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z κ z).eval ≤
      (2 + (if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ := by
  rw [exec_dummyAdversary, exec_dummyAdversary, eval_exec_pvwOTProtocol_eq_fixedCRS,
    eval_exec_pvwOTProtocolIdeal_eq_fixedCRS]
  let Fp := F.toPrimeOrderGroupFamily
  refine (Game.advantage_triangle _
    ((pvwRealCRS Fp d κ).eval.bind fun crs =>
      ((pvwFixedCRSMachineSampled F (d κ) crs κ C).run (Z κ z)).eval) _).trans ?_
  have h1 := advantage_bind_pvwCRS_pvwRealCRS_le Fp d κ fun crs =>
    ((pvwFixedCRSMachineSampled F (d κ) crs κ C).run (Z κ z)).eval
  have h2 : Game.advantage
      ((pvwRealCRS Fp d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachineSampled F (d κ) crs κ C).run (Z κ z)).eval)
      ((pvwRealCRS Fp d κ).eval.bind fun crs =>
        ((pvwFixedCRSMachine F (d κ) crs C).run (Z κ z)).eval) ≤
      ((if (1 : Fin 2) ∈ C then 0 else 1) + (if (0 : Fin 2) ∈ C then 0 else 4)) / 2 ^ κ := by
    rw [pvwRealCRS_eval]
    simp only [PMF.bind_bind, PMF.pure_bind]
    exact Game.advantage_bind_le_nnreal _ _ _ fun α => Game.advantage_bind_le_nnreal _ _ _ fun y =>
      advantage_pvwFixedCRSMachineSampled_le F (d κ) α y (α * y) κ C (Z κ z)
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← add_div, ← add_assoc]

end Cslib.Crypto.Protocols.UC
