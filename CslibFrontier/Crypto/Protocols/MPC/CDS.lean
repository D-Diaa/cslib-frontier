/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.PSM
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy

import CslibFrontier.Probability.PMF.Map

/-!
# Conditional Disclosure of Secrets (GIKM '98 / '00) and `AccessScheme` Bridges

Formalizes the unbundled multiparty Conditional Disclosure of Secrets (CDS) model of Gertner,
Ishai, Kushilevitz, and Malkin ([GertnerIshaiKushilevitzMalkin1998],
[GertnerIshaiKushilevitzMalkin2000]) with party-indexed input and message alphabets, together with
reductions from Private Simultaneous Messages (`PSMScheme`) and bidirectional bridges with secret
sharing (`Cslib.Crypto.Protocols.SecretSharing.AccessScheme`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.CDSScheme`, `CDSScheme.msg`, `CDSScheme.msgDist`,
  `CDSScheme.IsCorrect`, `CDSScheme.IsPrivate`: dependent-alphabet multiparty CDS protocol and
  correctness/privacy predicates.
* `Cslib.Crypto.Protocols.MPC.cdsOfPSM`, `cdsOfPSMBool`: reductions from conditional-release and
  1-bit `PSMScheme` to `CDSScheme`.
* `Cslib.Crypto.Protocols.MPC.cdsActiveCoalition`, `accessPred`, `cdsOfAccessScheme`,
  `cdsSupportPMF`, `accessSchemeOfCDS`, `accessSchemeOfCDSThreshold`: bidirectional translations
  between `AccessScheme` and silent-on-false `CDSScheme`.

## Main results

* `Cslib.Crypto.Protocols.MPC.cds_of_psm`, `cds_of_psm_bool`: correctness and perfect privacy of
  CDS built from conditional-release PSM.
* `Cslib.Crypto.Protocols.MPC.cds_of_accessScheme`: correctness, privacy, and silent inactive
  parties for `cdsOfAccessScheme`.
* `Cslib.Crypto.Protocols.MPC.accessScheme_of_cds_threshold`: threshold-`t` `AccessScheme` built
  from a silent-on-false threshold CDS satisfies `AccessScheme.PerfectlyPrivate`, zero mutual
  information on unauthorized coalitions (`card < t`), and zero conditional secret entropy on
  authorized coalitions (`t ≤ card`).

## Implementation notes

* `Cslib.Crypto.Protocols.PIR.Symmetric.GIKM.CDSScheme` models PIR compilers with uniform
  `Type 0` input/message alphabets and bundled `pred`/`correct`/`secure` fields. Here `CDSScheme`
  mirrors `PSMScheme` in supporting arbitrary universes and party-indexed `X M : ι → Type*` with
  separate `IsCorrect`/`IsPrivate` predicates, so `cdsOfAccessScheme` can emit `Option (Share i)`
  for arbitrary `AccessScheme Secret Key Party Share`.
* `accessSchemeOfCDS` restricts the key space of the induced `AccessScheme` to
  `{r : R // r ∈ cds.randDist.support}` (`cdsSupportPMF`) because `AccessScheme.correct`
  quantifies universally over all keys `k : Key`, whereas `CDSScheme.IsCorrect` guarantees decoding
  over `m ∈ (C.msgDist x s).support`.
* Bibliographic metadata for [GertnerIshaiKushilevitzMalkin1998] and
  [GertnerIshaiKushilevitzMalkin2000] was verified via Crossref / OpenAlex records; internal theorem
  and page locators are omitted and `CslibFrontierResults` registration is deferred.

## References

* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting data privacy in private information
  retrieval schemes*][GertnerIshaiKushilevitzMalkin1998], STOC 1998, pp. 151–160.
* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private
  Information Retrieval Schemes*][GertnerIshaiKushilevitzMalkin2000], J. Comput. Syst. Sci. 60(3),
  pp. 592–629, 2000.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-- Restrict a `PMF` to its support subtype. -/
@[expose] noncomputable def cdsSupportPMF {R : Type*} (p : PMF R) :
    PMF {r : R // r ∈ p.support} :=
  ⟨fun r => p r.val, by
    change HasSum (p ∘ Subtype.val) 1
    rw [hasSum_subtype_iff_indicator]
    convert PMF.hasSum_coe_one p using 1
    funext r
    by_cases hr : r ∈ p.support
    · simp [Set.indicator_of_mem hr]
    · simp [hr, (PMF.apply_eq_zero_iff p r).mpr hr]⟩

private theorem cdsSupportPMF_map_val {R : Type*} (p : PMF R) :
    (cdsSupportPMF p).map Subtype.val = p := by
  classical
  ext r
  rw [PMF.map_apply]
  by_cases hr : r ∈ p.support
  · rw [tsum_eq_single (⟨r, hr⟩ : {r : R // r ∈ p.support})]
    · simp only [↓reduceIte]
      rfl
    · intro x hx
      have hne : r ≠ x.val := fun h => hx (Subtype.ext h.symm)
      simp [hne]
  · have hzero : ∀ x : {r : R // r ∈ p.support},
        (if r = x.val then cdsSupportPMF p x else 0) = 0 := fun x => by
      have hne : r ≠ x.val := fun h => hr (h ▸ x.property)
      simp [hne]
    rw [tsum_congr hzero, tsum_zero]
    exact ((PMF.apply_eq_zero_iff p r).mpr hr).symm

/-- A Conditional Disclosure of Secrets (CDS) protocol with parties `ι`, input types `X`, message
types `M`, secret space `S`, and shared randomness distribution `randDist` over `R`
([GertnerIshaiKushilevitzMalkin1998], [GertnerIshaiKushilevitzMalkin2000]). -/
structure CDSScheme (ι : Type*) (X M : ι → Type*) (S R : Type*) where
  /-- Unified distribution of the common randomness shared by the parties. -/
  randDist : PMF R
  /-- Party `i`'s encoder given its input `x i`, the secret `s`, and shared randomness `r`. -/
  enc : ∀ i, X i → S → R → M i
  /-- Referee's decoder given public inputs `x` and received message tuple `m`. -/
  dec : (∀ i, X i) → (∀ i, M i) → S

namespace CDSScheme

variable {ι : Type*} {X M : ι → Type*} {S R : Type*}

/-- Deterministic message tuple produced on inputs `x`, secret `s`, and randomness `r`. -/
@[expose] def msg (C : CDSScheme ι X M S R) (x : ∀ i, X i) (s : S) (r : R) : ∀ i, M i :=
  fun i => C.enc i (x i) s r

/-- Message distribution induced by `C.randDist` on inputs `x` and secret `s`. -/
@[expose] noncomputable def msgDist (C : CDSScheme ι X M S R) (x : ∀ i, X i) (s : S) :
    PMF (∀ i, M i) :=
  C.randDist.map (C.msg x s)

/-- CDS correctness for predicate `P`: whenever `P x = true`, every supported message tuple
decodes to the secret `s`. -/
@[expose] def IsCorrect (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Bool) : Prop :=
  ∀ x s m, P x = true → m ∈ (C.msgDist x s).support → C.dec x m = s

/-- CDS perfect secret-hiding privacy for predicate `P`: whenever `P x = false`, any two secrets
induce the exact same message distribution. -/
@[expose] def IsPrivate (C : CDSScheme ι X M S R) (P : (∀ i, X i) → Bool) : Prop :=
  ∀ x s s', P x = false → C.msgDist x s = C.msgDist x s'

end CDSScheme

/-- Construct a `CDSScheme` for `P` from a `PSMScheme` computing
`fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none`. -/
@[expose] def cdsOfPSM {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S)) (s₀ : S) :
    CDSScheme ι X M S R where
  randDist := psm.randDist
  enc i xi s r := psm.enc i (xi, s) r
  dec _ m := (psm.dec m).getD s₀

/-- **GIKM PSM → CDS Reduction**: any correct and perfectly private PSM for the conditional release
function `if P x then some s else none` yields a correct and perfectly private CDS scheme for
`P` ([GertnerIshaiKushilevitzMalkin1998], [GertnerIshaiKushilevitzMalkin2000]). -/
theorem cds_of_psm {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S)
    (hcorr : psm.IsCorrect fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none)
    (hpriv : psm.IsPerfectlyPrivate
      fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) :
    (cdsOfPSM psm s₀).IsCorrect P ∧ (cdsOfPSM psm s₀).IsPrivate P := by
  refine ⟨fun x s m hPx hm => ?_, fun x s s' hPx => ?_⟩
  · have hdec := hcorr (fun i => (x i, s)) m hm
    simp only [cdsOfPSM, hdec, hPx, ↓reduceIte, Option.getD_some]
  · exact psm.msgDist_eq_of_isPerfectlyPrivate hpriv (by simp [hPx])

/-- Construct a 1-bit `CDSScheme` for `P` from a `PSMScheme` computing `P x && s`. -/
@[expose] def cdsOfPSMBool {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool) :
    CDSScheme ι X M Bool R where
  randDist := psm.randDist
  enc i xi s r := psm.enc i (xi, s) r
  dec _ m := psm.dec m

/-- **GIKM 1-Bit PSM → CDS Reduction**: any correct and perfectly private PSM for
`fun xs => P x && s` yields a correct and perfectly private 1-bit CDS scheme for `P`
([GertnerIshaiKushilevitzMalkin1998], [GertnerIshaiKushilevitzMalkin2000]). -/
theorem cds_of_psm_bool {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι)
    (hcorr : psm.IsCorrect fun xs => P (fun i => (xs i).1) && (xs i₀).2)
    (hpriv : psm.IsPerfectlyPrivate fun xs => P (fun i => (xs i).1) && (xs i₀).2) :
    (cdsOfPSMBool psm).IsCorrect P ∧ (cdsOfPSMBool psm).IsPrivate P := by
  refine ⟨fun x s m hPx hm => ?_, fun x s s' hPx => ?_⟩
  · have hdec := hcorr (fun i => (x i, s)) m hm
    simpa [cdsOfPSMBool, hPx] using hdec
  · exact psm.msgDist_eq_of_isPerfectlyPrivate hpriv (by simp [hPx])

/-- Coalition of parties whose indicator bit in `x : Party → Bool` is `true`. -/
@[expose] def cdsActiveCoalition {Party : Type*} [Fintype Party] (x : Party → Bool) :
    Finset Party :=
  Finset.univ.filter fun i => x i = true

/-- Indicator-set predicate of a monotone access structure `A`. -/
@[expose] def accessPred {Party : Type*} [Fintype Party] (A : AccessStructure Party)
    [DecidablePred A.authorized] (x : Party → Bool) : Bool :=
  decide (A.authorized (cdsActiveCoalition x))

/-- Construct a `CDSScheme` for the authorized-set predicate of an `AccessScheme` under any
allowed key source `μ`. Active parties reveal their share; inactive parties send `none`. -/
@[expose] def cdsOfAccessScheme {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share) (μ : PMF Key) :
    CDSScheme Party (fun _ => Bool) (fun i => Option (Share i)) Secret Key where
  randDist := μ
  enc i b s k := if b then some (scheme.share k s i) else none
  dec x m :=
    let S := cdsActiveCoalition x
    if h : ∀ i : S, (m i.val).isSome then
      scheme.reconstruct S fun i => (m i.val).get (h i)
    else
      scheme.reconstruct ∅ fun i => False.elim (Finset.notMem_empty i.val i.property)

/-- **`AccessScheme` → CDS Bridge**: every `AccessScheme` with an allowed source `μ ∈ sources`
induces a correct and perfectly private `CDSScheme` for `accessPred scheme.access`, and inactive
parties deterministically send `none`. -/
theorem cds_of_accessScheme {Secret Key Party : Type*} [Fintype Party]
    {Share : Party → Type*} (scheme : AccessScheme Secret Key Party Share)
    [DecidablePred scheme.access.authorized] {μ : PMF Key} (hμ : μ ∈ scheme.sources) :
    (cdsOfAccessScheme scheme μ).IsCorrect (accessPred scheme.access) ∧
      (cdsOfAccessScheme scheme μ).IsPrivate (accessPred scheme.access) ∧
      ∀ i s k, (cdsOfAccessScheme scheme μ).enc i false s k = none := by
  refine ⟨fun x s m hPx hm => ?_, fun x s₀ s₁ hPx => ?_, fun _ _ _ => rfl⟩
  · obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    have hauth : scheme.access.authorized (cdsActiveCoalition x) :=
      of_decide_eq_true hPx
    have hsome : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).isSome := fun i => by
      have hi : x i.val = true := (Finset.mem_filter.mp i.property).2
      simp [CDSScheme.msg, cdsOfAccessScheme, hi]
    change (if h : ∀ i : cdsActiveCoalition x,
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).isSome then
      scheme.reconstruct (cdsActiveCoalition x) fun i =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).get (h i)
      else _) = s
    have hview : (fun i : cdsActiveCoalition x =>
        ((cdsOfAccessScheme scheme μ).msg x s k i.val).get (hsome i)) =
        fun i : cdsActiveCoalition x => scheme.share k s i.val := by
      funext i
      have hi : x i.val = true := (Finset.mem_filter.mp i.property).2
      simp [CDSScheme.msg, cdsOfAccessScheme, hi]
    rw [dite_eq_left_of_eq_true (eq_true hsome), hview]
    exact scheme.correct k s (cdsActiveCoalition x) hauth
  · have hunauth : ¬ scheme.access.authorized (cdsActiveCoalition x) :=
      of_decide_eq_false hPx
    let lift : ((i : cdsActiveCoalition x) → Share i.val) → ∀ i : Party, Option (Share i) :=
      fun v i => if hi : x i = true then
        some (v ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) else none
    have hmsg (s : Secret) :
        (cdsOfAccessScheme scheme μ).msgDist x s =
          (scheme.viewDist μ (cdsActiveCoalition x) s).map lift := by
      rw [CDSScheme.msgDist, AccessScheme.viewDist, AccessStructure.viewDistOf, PMF.map_comp]
      refine congrArg (fun g => μ.map g) (funext fun k => funext fun i => ?_)
      by_cases hi : x i = true <;> simp [CDSScheme.msg, cdsOfAccessScheme, lift, hi]
    rw [hmsg s₀, hmsg s₁, scheme.viewDist_eq_of_not_authorized hμ hunauth s₀ s₁]

private theorem accessSchemeOfCDS_correct {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*}
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A))
    (k : {r : R // r ∈ cds.randDist.support}) (s : Secret) (S : Finset Party)
    (hauth : A.authorized S) :
    cds.dec (fun i => decide (i ∈ S))
      (fun i => if _ : i ∈ S then cds.enc i true s k.val else bot i) = s := by
  let x : Party → Bool := fun i => decide (i ∈ S)
  have hcoal : cdsActiveCoalition x = S := by
    ext i
    simp [cdsActiveCoalition, x]
  have hPx : accessPred A x = true := by
    simp [accessPred, hcoal, hauth]
  have hmsg : (fun i => if _ : i ∈ S then cds.enc i true s k.val else bot i) =
      cds.msg x s k.val := by
    funext i
    by_cases hi : i ∈ S <;> simp [CDSScheme.msg, x, hi, hsilent]
  rw [hmsg]
  exact hcorr x s (cds.msg x s k.val) hPx
    ((PMF.mem_support_map_iff _ _ _).mpr ⟨k.val, k.property, rfl⟩)

private theorem accessSchemeOfCDS_view_indist {Secret Party R : Type*} [Fintype Party]
    {M : Party → Type*}
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (hpriv : cds.IsPrivate (accessPred A))
    (P : PMF {r : R // r ∈ cds.randDist.support})
    (hP : P ∈ SourceClass.singleton (cdsSupportPMF cds.randDist))
    (S : Finset Party) (hunauth : ¬ A.authorized S) (s₀ s₁ : Secret) :
    AccessStructure.viewDistOf P (fun k s i => cds.enc i true s k.val) S s₀ =
      AccessStructure.viewDistOf P (fun k s i => cds.enc i true s k.val) S s₁ := by
  classical
  rw [Set.mem_singleton_iff.mp hP]
  let x : Party → Bool := fun i => decide (i ∈ S)
  have hcoal : cdsActiveCoalition x = S := by
    ext i
    simp [cdsActiveCoalition, x]
  have hPx : accessPred A x = false := by
    simp [accessPred, hcoal, hunauth]
  let proj : (∀ i : Party, M i) → ((i : S) → M i.val) := fun m i => m i.val
  have hview (s : Secret) :
      AccessStructure.viewDistOf (cdsSupportPMF cds.randDist)
        (fun k s' i => cds.enc i true s' k.val) S s =
        (cds.msgDist x s).map proj := by
    rw [AccessStructure.viewDistOf, CDSScheme.msgDist, PMF.map_comp]
    conv_rhs => rw [← cdsSupportPMF_map_val cds.randDist, PMF.map_comp]
    congr 1
    funext k i
    simp [CDSScheme.msg, proj, x, i.property]
  rw [hview s₀, hview s₁, hpriv x s₀ s₁ hPx]

/-- Construct an `AccessScheme` over an arbitrary monotone `AccessStructure` from a silent-on-false
correct and private `CDSScheme` for `accessPred A`. -/
noncomputable def accessSchemeOfCDS {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*}
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A))
    (hpriv : cds.IsPrivate (accessPred A)) :
    AccessScheme Secret {r : R // r ∈ cds.randDist.support} Party M where
  access := A
  sources := SourceClass.singleton (cdsSupportPMF cds.randDist)
  share k s i := cds.enc i true s k.val
  reconstruct S v :=
    cds.dec (fun i => decide (i ∈ S)) fun i => if hi : i ∈ S then v ⟨i, hi⟩ else bot i
  correct := accessSchemeOfCDS_correct A cds bot hsilent hcorr
  view_indist := accessSchemeOfCDS_view_indist A cds hpriv

private theorem accessSchemeOfCDS_access {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*}
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A))
    (hpriv : cds.IsPrivate (accessPred A)) :
    (accessSchemeOfCDS A cds bot hsilent hcorr hpriv).access = A := rfl

private theorem accessSchemeOfCDS_sources {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*}
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred A))
    (hpriv : cds.IsPrivate (accessPred A)) :
    (accessSchemeOfCDS A cds bot hsilent hcorr hpriv).sources =
      SourceClass.singleton (cdsSupportPMF cds.randDist) := rfl

/-- Threshold specialization of `accessSchemeOfCDS` for `AccessStructure.threshold Party t`. -/
@[expose] noncomputable def accessSchemeOfCDSThreshold {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] {M : Party → Type*} (t : ℕ)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred (AccessStructure.threshold Party t)))
    (hpriv : cds.IsPrivate (accessPred (AccessStructure.threshold Party t))) :
    AccessScheme Secret {r : R // r ∈ cds.randDist.support} Party M :=
  accessSchemeOfCDS (AccessStructure.threshold Party t) cds bot hsilent hcorr hpriv

/-- **CDS → Threshold `AccessScheme` Bridge**: a silent-on-false threshold-`t` `CDSScheme` induces
an `AccessScheme` for `AccessStructure.threshold Party t` satisfying posterior privacy
(`PerfectlyPrivate`), zero mutual information for coalitions of size `< t`, and zero conditional
secret entropy for coalitions of size `≥ t`. -/
theorem accessScheme_of_cds_threshold {Secret Party R : Type*} [Fintype Party]
    [DecidableEq Party] [Finite Secret] {M : Party → Type*} [∀ i, Finite (M i)] (t : ℕ)
    (cds : CDSScheme Party (fun _ => Bool) M Secret R)
    (bot : ∀ i, M i)
    (hsilent : ∀ i s r, cds.enc i false s r = bot i)
    (hcorr : cds.IsCorrect (accessPred (AccessStructure.threshold Party t)))
    (hpriv : cds.IsPrivate (accessPred (AccessStructure.threshold Party t))) :
    let scheme := accessSchemeOfCDSThreshold t cds bot hsilent hcorr hpriv
    scheme.access = AccessStructure.threshold Party t ∧
      scheme.PerfectlyPrivate ∧
      (∀ (S : Finset Party), S.card < t → ∀ secretDist : PMF Secret,
        mutualInfo (jointSecretView (cdsSupportPMF cds.randDist) scheme.share S secretDist) = 0) ∧
      (∀ (S : Finset Party), t ≤ S.card → ∀ secretDist : PMF Secret,
        conditionalEntropy
          ((jointSecretView (cdsSupportPMF cds.randDist) scheme.share S secretDist).map
            Prod.swap) = 0) := by
  let scheme := accessSchemeOfCDSThreshold t cds bot hsilent hcorr hpriv
  refine ⟨rfl, scheme.perfectlyPrivate, fun S hS secretDist => ?_, fun S hS secretDist => ?_⟩
  · exact scheme.mutualInfo_view_eq_zero
      (by dsimp only [scheme, accessSchemeOfCDSThreshold]
          rw [accessSchemeOfCDS_sources]
          exact Set.mem_singleton _)
      (by dsimp only [scheme, accessSchemeOfCDSThreshold]
          rw [accessSchemeOfCDS_access]
          simp [AccessStructure.threshold_authorized_iff]
          omega)
      secretDist
  · exact scheme.conditionalEntropy_secret_given_view_eq_zero (cdsSupportPMF cds.randDist)
      (by dsimp only [scheme, accessSchemeOfCDSThreshold]
          rw [accessSchemeOfCDS_access]
          simp [AccessStructure.threshold_authorized_iff, hS])
      secretDist

end Cslib.Crypto.Protocols.MPC
