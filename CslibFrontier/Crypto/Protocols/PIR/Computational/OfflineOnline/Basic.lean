/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Core

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Unified Offline-Online Single-Server cPIR: Stateless Bridge & List-Suffix Helpers

Re-exports the core `OfflineOnlineCPIR` interface from `OfflineOnline.Core` and provides:

1. Generic word-level adaptive suffix-list simulation helpers (`runStatelessSuffixList`,
   `isPPT_runStatelessSuffixList`, `eval_runStatelessSuffixList_eq_ofFn`,
   `eval_replicate_eq_ofFn_runIdealLoop`) reused by asymptotic multi-query privacy reductions.
2. The zero-setup, zero-hint embedding `SingleServerCPIR.toOfflineOnline`, proving exact
   correctness equivalence (`isCorrect_toOfflineOnline_iff`), wire bounds matching
   `SingleServerCPIR.HasCommBound`, and `Q`-query adaptive privacy lifting from
   `SingleServerCPIR.IsChosenIndexPrivate` and `SingleServerCPIR.IsCompPrivate` (plus
   sampler-free `Q = 1` lifting).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.runStatelessSuffixList`:
  list-indexed word-level adaptive suffix runner for stateless query samplers.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.toOfflineOnline`: zero-setup,
  zero-hint embedding of any `SingleServerCPIR` protocol into `OfflineOnlineCPIR`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnlineCPIR.isPPT_runStatelessSuffixList`,
  `eval_runStatelessSuffixList_eq_ofFn`, `eval_replicate_eq_ofFn_runIdealLoop`: uniform strict-PPT
  realizability and distributional equivalence for stateless adaptive suffix and prefix loops.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.hasSetupUploadBound_toOfflineOnline`,
  `hasHintBound_toOfflineOnline`, `hasUploadBound_toOfflineOnline`,
  `hasDownloadBound_toOfflineOnline`, `totalComm_le_of_hasCommBound_toOfflineOnline`: wire bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.isCorrect_toOfflineOnline_iff`:
  exact multi-query correctness equivalence with `SingleServerCPIR.IsCorrect`.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIR.toOfflineOnline_multiQueryAdvantage_le`
  and `toOfflineOnline_isMultiQueryCompPrivate_of_isChosenIndexPrivate`,
  `toOfflineOnline_isMultiQueryCompPrivate_of_isCompPrivate`,
  `toOfflineOnline_isMultiQueryCompPrivate_one_of_isChosenIndexPrivate`,
  `toOfflineOnline_isMultiQueryCompPrivate_one_of_isCompPrivate`: concrete and uniform strict-PPT
  multi-query adaptive privacy lifting.

## Scope and modeling boundaries

* Inherits the honest-but-curious server model and fixed database shape `(ι, β)` from
  `OfflineOnline.Core` and `SingleServerCPIR`, tracked under `#12909`.
* For `Q ≥ 2`, lifting `SingleServerCPIR.IsChosenIndexPrivate` / `IsCompPrivate` to
  `IsMultiQueryCompPrivate` assumes that `P.serverQuery` is uniform strict-PPT so the hybrid
  reduction can simulate prefix and suffix queries; for `Q = 1` no sampler hypothesis is needed.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 1. Generic Word-Level Adaptive Suffix & Prefix Helpers -/

namespace OfflineOnlineCPIR

variable {ι β : Type}

/-- `List.ofFn` is invariant under `Fin.cast`. -/
theorem ofFn_cast_eq {α : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (qs : Fin n₁ → α) :
    List.ofFn (fun j : Fin n₂ => qs (Fin.cast hn.symm j)) = List.ofFn qs := by
  subst hn
  rfl

private theorem choose_cast_eq {P : OfflineOnlineCPIR ι β} {κ Q n₁ n₂ : ℕ}
    (crs : P.CRS κ) (setupWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (hn : n₁ = n₂) (hn₁ : n₁ < Q) (hn₂ : n₂ < Q) (qs : Fin n₁ → List Bool) :
    strat.choose ⟨n₁, hn₁⟩ crs setupWire qs =
      strat.choose ⟨n₂, hn₂⟩ crs setupWire (fun j => qs (Fin.cast hn.symm j)) := by
  subst hn
  rfl

private theorem snoc_cast_eq {α : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (qs : Fin n₁ → α) (w : α) :
    (fun j : Fin (n₂ + 1) => Fin.snoc (α := fun _ => α) qs w (Fin.cast (by omega) j)) =
      Fin.snoc (α := fun _ => α) (fun j : Fin n₂ => qs (Fin.cast hn.symm j)) w := by
  subst hn
  rfl

/-- Splitting off the first query of `runStatelessSuffix` (generic over any `OfflineOnlineCPIR`). -/
theorem eval_runStatelessSuffix_cons {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    (crs : P.CRS κ) (setupWire : List Bool) (strat : AdaptiveQueryStrategy P κ Q)
    (qLaw : ι → ProbComp (List Bool))
    (m r : ℕ) (h : m + 1 + r ≤ Q) (h' : m + (r + 1) ≤ Q) (h0 : Fin m → List Bool) :
    (ProbComp.eval (qLaw (strat.choose ⟨m, by omega⟩ crs setupWire h0))).bind
      (fun q0 => (ProbComp.eval (runStatelessSuffix crs setupWire strat qLaw
        (m + 1) r h (Fin.snoc h0 q0))).map fun qs (j : Fin (m + (r + 1))) =>
          qs (Fin.cast (by omega) j)) =
    ProbComp.eval (runStatelessSuffix crs setupWire strat qLaw
      m (r + 1) h' h0) := by
  induction r with
  | zero =>
    simp only [runStatelessSuffix, pmf_norm]
    rfl
  | succ r ihr =>
    conv_lhs =>
      arg 2
      ext q0
      rw [runStatelessSuffix]
    conv_rhs => rw [runStatelessSuffix]
    simp only [pmf_norm]
    rw [← ihr (by omega) (by omega)]
    simp only [pmf_norm]
    refine congrArg (ProbComp.eval _).bind (funext fun q0 => ?_)
    refine congrArg (ProbComp.eval _).bind (funext fun qs => ?_)
    have hn : m + 1 + r = m + (r + 1) := by omega
    rw [choose_cast_eq crs setupWire strat hn h h' qs]
    refine congrArg (ProbComp.eval _).bind (funext fun w => ?_)
    exact congrArg PMF.pure (snoc_cast_eq hn qs w)

/-- List-indexed word-level adaptive suffix runner for a stateless query sampler
`qWordSamp κ crsWord idx`. -/
@[expose] def runStatelessSuffixList {ι : Type}
    (qWordSamp : ℕ → List Bool → ι → ProbComp (List Bool))
    (fs : List (ℕ × List Bool × List Bool × List (List Bool) → ι))
    (κ : ℕ) (crsWord setupWire : List Bool) (hist : List (List Bool)) :
    ProbComp (List (List Bool)) :=
  match fs with
  | [] => pure hist
  | f :: rest => do
      let qW ← qWordSamp κ crsWord (f (κ, crsWord, setupWire, hist))
      runStatelessSuffixList qWordSamp rest κ crsWord setupWire (hist ++ [qW])

/-- Uniform strict-PPT realizability of `runStatelessSuffixList` when `qWordSamp` is PPT and every
step function in `fs` is polynomial-time on `encAdaptiveInput`. -/
theorem isPPT_runStatelessSuffixList {ι : Type} {encIdx : ι ↪ List Bool}
    {qWordSamp : ℕ → List Bool → ι → ProbComp (List Bool)}
    (hqPPT : IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => qWordSamp p.1 p.2.1 p.2.2))
    (fs : List (ℕ × List Bool × List Bool × List (List Bool) → ι))
    (hfs : ∀ f ∈ fs, ComputableInPolyTime f encAdaptiveInput encIdx) :
    IsPPTOn encAdaptiveInput (encList encBits)
      (fun p => runStatelessSuffixList qWordSamp fs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  induction fs with
  | nil =>
    unfold encAdaptiveInput
    simp only [runStatelessSuffixList]
    realize_ppt
  | cons f rest ih =>
    have hf := hfs f List.mem_cons_self
    have hrest := ih fun g hg => hfs g (List.mem_cons_of_mem f hg)
    have harg : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List (List Bool) => (p.1, p.2.1, f p))
        encAdaptiveInput (encProd encUnary (encProd encBits encIdx)) := by
      have h1 : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool × List (List Bool) => p.1)
          encAdaptiveInput encUnary := by
        unfold encAdaptiveInput
        realize_ppt
      have h2 : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool × List (List Bool) => p.2.1)
          encAdaptiveInput encBits := by
        unfold encAdaptiveInput
        realize_ppt
      exact h1.prod (h2.prod hf)
    have hstep := hqPPT.preprocess harg
    have hrec : IsPPTOn (encProd encAdaptiveInput encBits) (encList encBits)
        (fun x => runStatelessSuffixList qWordSamp rest x.1.1 x.1.2.1 x.1.2.2.1
          (x.1.2.2.2 ++ [x.2])) := by
      refine hrest.preprocess
        (prepare := fun x : (ℕ × List Bool × List Bool × List (List Bool)) × List Bool =>
          (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2 ++ [x.2])) ?_
      unfold encAdaptiveInput
      realize_ppt
    simpa only [runStatelessSuffixList] using hstep.bind_with hrec

/-- Distributional equivalence between `runStatelessSuffixList` and `List.ofFn <$>
runStatelessSuffix`. -/
theorem eval_runStatelessSuffixList_eq_ofFn {P : OfflineOnlineCPIR ι β} {κ Q : ℕ}
    {crs : P.CRS κ} {crsWord setupWire : List Bool}
    {strat : AdaptiveQueryStrategy P κ Q}
    {qWordSamp : ℕ → List Bool → ι → ProbComp (List Bool)}
    {qLaw : ι → ProbComp (List Bool)}
    (hqEq : ∀ i, ProbComp.eval (qWordSamp κ crsWord i) = ProbComp.eval (qLaw i))
    {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List (List Bool) → ι}
    (hfs : ∀ k (hist : Fin k.val → List Bool),
      fs k (κ, crsWord, setupWire, List.ofFn hist) = strat.choose k crs setupWire hist)
    (m rem : ℕ) (hle : m + rem ≤ Q) (hist : Fin m → List Bool) :
    ProbComp.eval (runStatelessSuffixList qWordSamp
        (List.ofFn fun r : Fin rem => fs ⟨m + r.val, by omega⟩)
        κ crsWord setupWire (List.ofFn hist)) =
      (ProbComp.eval (runStatelessSuffix crs setupWire strat qLaw m rem hle hist)).map
        List.ofFn := by
  induction rem generalizing m with
  | zero =>
    simp only [List.ofFn_zero, runStatelessSuffixList, runStatelessSuffix, pmf_norm]
  | succ rem ih =>
    have h1 : (List.ofFn fun r : Fin (rem + 1) => fs ⟨m + r.val, by omega⟩) =
        fs ⟨m, by omega⟩ :: List.ofFn fun r : Fin rem => fs ⟨(m + 1) + r.val, by omega⟩ := by
      rw [List.ofFn_succ]
      congr 1
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.getElem_ofFn, Fin.val_succ]
      congr 2
      omega
    rw [h1]
    simp only [runStatelessSuffixList, hfs ⟨m, by omega⟩ hist, pmf_norm, hqEq]
    rw [← eval_runStatelessSuffix_cons crs setupWire strat qLaw m rem (by omega) hle hist]
    simp only [pmf_norm]
    refine congrArg (ProbComp.eval _).bind (funext fun qW => ?_)
    rw [← ofFn_snoc hist qW, ih (m + 1) (by omega) (Fin.snoc hist qW)]
    refine congrArg (PMF.map · _) (funext fun qs => ?_)
    exact (ofFn_cast_eq (by omega) qs).symm

private theorem eval_replicate_snoc (p : ProbComp (List Bool)) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate (k + 1) p) =
      (ProbComp.eval (OracleComp.replicate k p)).bind fun xs =>
        (ProbComp.eval p).map fun x => xs ++ [x] := by
  induction k with
  | zero => simp [OracleComp.replicate, pmf_norm]
  | succ k ih =>
    conv_lhs => rw [OracleComp.replicate_succ]
    conv_rhs => rw [OracleComp.replicate_succ]
    simp only [pmf_norm]
    refine congrArg (ProbComp.eval p).bind (funext fun a => ?_)
    rw [ih]
    simp only [pmf_norm, List.cons_append]

/-- `OracleComp.replicate k p` matches `List.ofFn <$> runIdealLoop p k`. -/
theorem eval_replicate_eq_ofFn_runIdealLoop (p : ProbComp (List Bool)) (k : ℕ) :
    ProbComp.eval (OracleComp.replicate k p) =
      (ProbComp.eval (runIdealLoop p k)).map List.ofFn := by
  induction k with
  | zero => simp [OracleComp.replicate, runIdealLoop, pmf_norm]
  | succ k ih =>
    rw [eval_replicate_snoc, ih, PMF.bind_map]
    simp only [runIdealLoop, pmf_norm, PMF.map, ofFn_snoc]

end OfflineOnlineCPIR

/-! ### 2. Embedding `SingleServerCPIR` into `OfflineOnlineCPIR` -/

namespace SingleServerCPIR

variable {ι β : Type}

private theorem ennreal_tsum_finset_sum {α γ : Type*} (s : Finset α) (f : α → γ → ℝ≥0∞) :
    ∑ a ∈ s, ∑' b, f a b = ∑' b, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih]
    exact (CompleteLattice.summable.tsum_add CompleteLattice.summable).symm

/-- Embed any stateless one-round `SingleServerCPIR` protocol into `OfflineOnlineCPIR` with
`CRS = Unit`, zero setup upload, and zero offline hint. -/
@[expose] def toOfflineOnline (P : SingleServerCPIR ι β) : OfflineOnlineCPIR ι β where
  CRS := fun _ => Unit
  ClientSetupState := fun _ => Unit
  ServerState := fun _ => Unit
  ClientState := fun _ => Unit
  QueryState := fun _ => List Bool
  sampleCRS := fun _ => pure ()
  clientSetup := fun _ _ => pure ((), [])
  serverPreprocess := fun _ _ _ _ => pure ((), [])
  clientInit := fun _ _ _ _ => ()
  query := fun κ _ i => do
    let (st, q) ← P.query κ i
    return ((), st, q)
  answer := fun κ D _ q => ((), P.answer κ D q)
  reconstruct := fun κ i _ st a => P.reconstruct κ i st a

private theorem mem_support_runTrace_toOfflineOnline_iff {P : SingleServerCPIR ι β} {κ Q : ℕ}
    {D : ι → β} {is : Fin Q → ι} {tr : ExecutionTrace P.toOfflineOnline κ Q} :
    tr ∈ (ProbComp.eval (P.toOfflineOnline.runTrace κ D Q is)).support ↔
      ∃ st ∈ (ProbComp.eval (P.toOfflineOnline.runAdaptiveLoop κ D () [] () ()
        (.ofStatic is) Q le_rfl)).support,
        tr = ⟨(), [], [], st.queryWires, st.answerWires, st.outputs⟩ := by
  have hrun : ProbComp.eval (P.toOfflineOnline.runTrace κ D Q is) =
      (ProbComp.eval (P.toOfflineOnline.runAdaptiveLoop κ D () [] () ()
        (.ofStatic is) Q le_rfl)).map
        (fun st => ⟨(), [], [], st.queryWires, st.answerWires, st.outputs⟩) := by
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace,
      toOfflineOnline, pmf_norm]
    rfl
  rw [hrun, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨st, hst, rfl⟩
    exact ⟨st, hst, rfl⟩
  · rintro ⟨st, hst, rfl⟩
    exact ⟨st, hst, rfl⟩

/-- `P.toOfflineOnline` sends zero setup upload bits. -/
theorem hasSetupUploadBound_toOfflineOnline (P : SingleServerCPIR ι β) :
    P.toOfflineOnline.HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [toOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `P.toOfflineOnline` sends zero offline hint bits. -/
theorem hasHintBound_toOfflineOnline (P : SingleServerCPIR ι β) :
    P.toOfflineOnline.HasHintBound 0 := by
  intro κ D crs cst0 setupWire sst0 hintWire _ _ hhint
  simp only [toOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hhint
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hhint)).2]

private theorem toOfflineOnline_wireBounds_aux {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (κ : ℕ) (D : ι → β) (Q : ℕ) (is : Fin Q → ι) :
    ∀ k (hk : k ≤ Q) (st : LoopState P.toOfflineOnline κ k),
      st ∈ (ProbComp.eval (P.toOfflineOnline.runAdaptiveLoop κ D () [] () ()
        (.ofStatic is) k hk)).support →
      ∀ j : Fin k, (st.queryWires j).length + (st.answerWires j).length ≤ B κ := by
  intro k hk st hst
  induction k with
  | zero =>
    intro j
    exact Fin.elim0 j
  | succ k ih =>
    simp only [OfflineOnlineCPIR.runAdaptiveLoop] at hst
    supp_cases hst with ⟨prev, hprev, r, hr, rfl⟩
    simp only [toOfflineOnline] at hr
    supp_cases hr with ⟨rq, hrq, hreq⟩
    rcases rq with ⟨qst, qW⟩
    rcases hreq with rfl
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [Fin.snoc_last, toOfflineOnline] using hB κ D (is ⟨k, hk⟩) qst qW hrq
    · simpa [Fin.snoc_castSucc] using ih (Nat.le_of_succ_le hk) prev hprev j'

/-- `P.toOfflineOnline` inherits per-query upload bound `B` from `P.HasCommBound B`. -/
theorem hasUploadBound_toOfflineOnline {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (Q : ℕ) : P.toOfflineOnline.HasUploadBound Q B := by
  intro κ D is tr htr k
  obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
  exact Nat.le_trans (Nat.le_add_right _ _)
    (toOfflineOnline_wireBounds_aux hB κ D Q is Q le_rfl st hst k)

/-- `P.toOfflineOnline` inherits per-query download bound `B` from `P.HasCommBound B`. -/
theorem hasDownloadBound_toOfflineOnline {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (Q : ℕ) : P.toOfflineOnline.HasDownloadBound Q B := by
  intro κ D is tr htr k
  obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
  exact Nat.le_trans (Nat.le_add_left _ _)
    (toOfflineOnline_wireBounds_aux hB κ D Q is Q le_rfl st hst k)

/-- Exact total wire bound `Q * B κ` for `P.toOfflineOnline` from `P.HasCommBound B`. -/
theorem totalComm_le_of_hasCommBound_toOfflineOnline {P : SingleServerCPIR ι β} {B : ℕ → ℕ}
    (hB : P.HasCommBound B) (κ : ℕ) (D : ι → β) (Q : ℕ) (is : Fin Q → ι)
    (tr : ExecutionTrace P.toOfflineOnline κ Q)
    (htr : tr ∈ (ProbComp.eval (P.toOfflineOnline.runTrace κ D Q is)).support) :
    tr.totalComm ≤ Q * B κ := by
  obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
  have hsum :
      ∑ k : Fin Q, ((st.queryWires k).length + (st.answerWires k).length) ≤ Q * B κ := by
    calc ∑ k : Fin Q, ((st.queryWires k).length + (st.answerWires k).length)
        ≤ ∑ _k : Fin Q, B κ :=
          Finset.sum_le_sum fun k _ => toOfflineOnline_wireBounds_aux hB κ D Q is Q le_rfl st hst k
      _ = Q * B κ := by simp
  simpa only [ExecutionTrace.totalComm, List.length_nil, zero_add] using hsum

private theorem eval_runSingle_toOfflineOnline (P : SingleServerCPIR ι β) (κ : ℕ)
    (D : ι → β) (i : ι) :
    ProbComp.eval (P.toOfflineOnline.runSingle κ D i) = ProbComp.eval (P.run κ D i) := by
  simp only [OfflineOnlineCPIR.runSingle, OfflineOnlineCPIR.runQueries,
    OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace,
    OfflineOnlineCPIR.runAdaptiveLoop, AdaptiveQueryStrategy.ofStatic,
    toOfflineOnline, SingleServerCPIR.run_eq, pmf_norm]
  refine congrArg (ProbComp.eval _).bind (funext fun r => ?_)
  exact congrArg PMF.pure (Fin.snoc_last (α := fun _ => β) _ Fin.elim0)

/-- Exact correctness equivalence between `P.toOfflineOnline.IsCorrect` and `P.IsCorrect`. -/
theorem isCorrect_toOfflineOnline_iff (P : SingleServerCPIR ι β) :
    P.toOfflineOnline.IsCorrect ↔ P.IsCorrect := by
  constructor
  · intro h κ D i
    have h1 := congrArg (PMF.map fun f : Fin 1 → β => f 0) (h 1 κ D (fun _ => i))
    have hrun : (ProbComp.eval (P.toOfflineOnline.runQueries κ D 1 (fun _ => i))).map
        (fun f => f 0) = ProbComp.eval (P.run κ D i) := by
      rw [← eval_runSingle_toOfflineOnline P κ D i]
      simp only [OfflineOnlineCPIR.runSingle, pmf_norm]
    simpa only [hrun, PMF.pure_map] using h1
  · intro h Q
    rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
    intro κ D is tr htr
    obtain ⟨st, hst, rfl⟩ := mem_support_runTrace_toOfflineOnline_iff.mp htr
    have hloop : ∀ k (hk : k ≤ Q) (s : LoopState P.toOfflineOnline κ k),
        s ∈ (ProbComp.eval (P.toOfflineOnline.runAdaptiveLoop κ D () [] () ()
          (.ofStatic is) k hk)).support →
        s.outputs = fun j => D (is ⟨j.val, by omega⟩) := by
      intro k hk s hs
      induction k with
      | zero =>
        funext j
        exact Fin.elim0 j
      | succ k ih =>
        simp only [OfflineOnlineCPIR.runAdaptiveLoop] at hs
        supp_cases hs with ⟨prev, hprev, r, hr, rfl⟩
        simp only [toOfflineOnline] at hr
        supp_cases hr with ⟨rq, hrq, rfl⟩
        have hstep : P.reconstruct κ (is ⟨k, hk⟩) rq.1 (P.answer κ D rq.2) = D (is ⟨k, hk⟩) := by
          have hmem : P.reconstruct κ (is ⟨k, hk⟩) rq.1 (P.answer κ D rq.2) ∈
              (ProbComp.eval (P.run κ D (is ⟨k, hk⟩))).support := by
            rw [SingleServerCPIR.run_eq, ProbComp.eval_bind, PMF.mem_support_bind_iff]
            exact ⟨rq, hrq, by simp⟩
          simpa [h κ D (is ⟨k, hk⟩)] using hmem
        funext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [Fin.snoc_last, toOfflineOnline, AdaptiveQueryStrategy.ofStatic, hstep]
        · simpa [Fin.snoc_castSucc] using congrFun (ih (Nat.le_of_succ_le hk) prev hprev) j'
    exact hloop Q le_rfl st hst

private theorem toOfflineOnline_stateless (P : SingleServerCPIR ι β) (κ : ℕ) :
    ∀ (crs : P.toOfflineOnline.CRS κ) (cst0 : P.toOfflineOnline.ClientSetupState κ)
      (_setupWire hintWire : List Bool) (i : ι),
      let cst := P.toOfflineOnline.clientInit κ cst0 crs hintWire
      (ProbComp.eval (P.toOfflineOnline.query κ cst i)).map (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (P.serverQuery κ i)).map (fun qW => (cst, qW)) := by
  intro crs cst0 setupWire hintWire i
  simp [toOfflineOnline, SingleServerCPIR.serverQuery_eq, pmf_norm]

/-- Concrete `Q`-query adaptive privacy bound for `P.toOfflineOnline` relative to any reference
index `iRef : ι`, obtained directly from `stateless_multiQueryAdvantage_le`. -/
theorem toOfflineOnline_multiQueryAdvantage_le (P : SingleServerCPIR ι β)
    (κ : ℕ) (D : ι → β) (Q : ℕ) (iRef : ι)
    (strat₀ strat₁ : AdaptiveQueryStrategy P.toOfflineOnline κ Q)
    (Adv : Unit × List Bool × (Fin Q → List Bool) → ProbComp Bool) :
    P.toOfflineOnline.multiQueryAdvantage κ D Q strat₀ strat₁ Adv ≤
      (∑ t : Fin Q,
        Game.advantage
          (P.toOfflineOnline.hybridStepGame κ Q strat₀ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t false)
          (P.toOfflineOnline.hybridStepGame κ Q strat₀ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t true)) +
      (∑ t : Fin Q,
        Game.advantage
          (P.toOfflineOnline.hybridStepGame κ Q strat₁ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t false)
          (P.toOfflineOnline.hybridStepGame κ Q strat₁ (fun _ => P.serverQuery κ)
            (fun _ => P.serverQuery κ iRef) Adv t true)) :=
  OfflineOnlineCPIR.stateless_multiQueryAdvantage_le (toOfflineOnline_stateless P κ)

/-! #### Asymptotic Multi-Query Adaptive Lifting for `SingleServerCPIR.toOfflineOnline` -/

private def stepChosenIndexAdversary {P : SingleServerCPIR ι β} {Q : ℕ}
    (iRef : ι) (fs : (k : Fin Q) → ℕ × List Bool × List Bool × List (List Bool) → ι)
    (t : Fin Q) (Adv : Crypto.Distinguisher) : ChosenIndexAdversary ι where
  choose κ := do
    let hist ← OracleComp.replicate t.val (P.serverQuery κ iRef)
    return ((fs t (κ, encUnit (), [], hist), iRef), encList encBits hist)
  guess κ st q_t := do
    let hist := (Decoder.list Decoder.bits).decode st
    let tailFs := List.ofFn fun r : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + r.val, by omega⟩
    let qs ← OfflineOnlineCPIR.runStatelessSuffixList (fun κ _ idx => P.serverQuery κ idx)
      tailFs κ (encUnit ()) [] (hist ++ [q_t])
    Adv κ (OfflineOnlineCPIR.encServerViewWords (encUnit (), [], qs))

private theorem isPPT_stepChosenIndexAdversary {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    {Q : ℕ}
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => P.serverQuery p.1 p.2))
    (iRef : ι) {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List (List Bool) → ι}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin Q) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv) :
    (stepChosenIndexAdversary (P := P) iRef fs t Adv).IsPPT encIdx := by
  have hqRef : IsPPTOn encUnary encBits (fun κ => P.serverQuery κ iRef) :=
    hQueryPPT.preprocess (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const iRef))
  have hrep := hqRef.replicate (ComputableInPolyTime.const t.val)
  have hfst : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => fs t (p.1, encUnit (), [], p.2))
      (encProd encUnary (encList encBits)) encIdx := by
    refine (hfs t).comp ?_
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  have hchoose : IsPPTOn encUnary (Encryption.encChoiceOut encIdx)
      (stepChosenIndexAdversary (P := P) iRef fs t Adv).choose := by
    unfold Encryption.encChoiceOut stepChosenIndexAdversary
    dsimp only
    simpa only [bind_pure_comp] using hrep.map_with
      (f := fun κ hist => ((fs t (κ, encUnit (), [], hist), iRef), encList encBits hist))
      ((hfst.prod (ComputableInPolyTime.const iRef)).prod
        ((ComputableInPolyTime.snd _ _).encoding_comp))
  have hqWrap : IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => P.serverQuery p.1 p.2.2) :=
    hQueryPPT.preprocess (prepare := fun p : ℕ × List Bool × ι => (p.1, p.2.2))
      ((ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have htail := OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := fun κ _ idx => P.serverQuery κ idx) hqWrap
    (List.ofFn fun r : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + r.val, by omega⟩)
    fun f hf => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hf
      exact hfs _
  have hdec := (Decoder.list Decoder.bits).computableInPolyTime
  have hguess : IsPPTOn Encryption.encGuessInput encBool
      (fun ⟨κ, st, q_t⟩ => (stepChosenIndexAdversary (P := P) iRef fs t Adv).guess κ st q_t) := by
    unfold Encryption.encGuessInput stepChosenIndexAdversary
    dsimp only
    have hprep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (p.1, encUnit (), ([] : List Bool), (Decoder.list Decoder.bits).decode p.2.1 ++ [p.2.2]))
        (encProd encUnary (encProd encBits encBits)) OfflineOnlineCPIR.encAdaptiveInput := by
      unfold OfflineOnlineCPIR.encAdaptiveInput
      realize_ppt
    refine (htail.preprocess hprep).bind_with (hAdv.on.preprocess
      (prepare := fun pair : (ℕ × List Bool × List Bool) × List (List Bool) =>
        (pair.1.1, OfflineOnlineCPIR.encServerViewWords (encUnit (), [], pair.2))) ?_)
    unfold OfflineOnlineCPIR.encServerViewWords
    realize_ppt
  exact ⟨hchoose, hguess⟩

private theorem isMultiQueryCompPrivate_toOfflineOnline_of_chosenIndex_step
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool} {Q : ℕ}
    (hPriv : P.IsChosenIndexPrivate encIdx)
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => P.serverQuery p.1 p.2))
    (iRef : ι) (strat : ∀ κ, AdaptiveQueryStrategy P.toOfflineOnline κ Q)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun _ => encUnit) encIdx strat)
    (t : Fin Q) (Adv : Crypto.Distinguisher) (hAdv : IsPPT encBool Adv) :
    Negligible (fun κ =>
      Game.advantage
        (P.toOfflineOnline.hybridStepGame κ Q (strat κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (P := P.toOfflineOnline) (fun _ => encUnit) v)) t false)
        (P.toOfflineOnline.hybridStepGame κ Q (strat κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (P := P.toOfflineOnline) (fun _ => encUnit) v)) t true)) := by
  choose fs hfs_pt hfs_eq using hstrat
  let A := stepChosenIndexAdversary (P := P) iRef fs t Adv
  have hA : A.IsPPT encIdx := isPPT_stepChosenIndexAdversary hQueryPPT iRef hfs_pt t hAdv
  have hEq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (P.chosenIndexGame A bit κ) =
        P.toOfflineOnline.hybridStepGame κ Q (strat κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (P := P.toOfflineOnline) (fun _ => encUnit) v)) t bit := by
    let u : P.toOfflineOnline.CRS κ := ()
    have h1 : ProbComp.eval (P.toOfflineOnline.sampleCRS κ) = PMF.pure u := ProbComp.eval_pure _
    have h2 : ∀ x, ProbComp.eval (P.toOfflineOnline.clientSetup κ x) =
        @PMF.pure (P.toOfflineOnline.ClientSetupState κ × List Bool) ((), []) :=
      fun _ => ProbComp.eval_pure _
    have hQeq : t.val + 1 + (Q - (t.val + 1)) = Q := by omega
    have htail (hist : Fin t.val → List Bool) (q_t : List Bool) :
        (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffixList
            (fun κ _ idx => P.serverQuery κ idx)
            (List.ofFn fun r : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + r.val, by omega⟩)
            κ (encUnit ()) [] (List.ofFn hist ++ [q_t]))).bind
          (fun a => ProbComp.eval (Adv κ (OfflineOnlineCPIR.encServerViewWords
            (encUnit (), [], a)))) =
        (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix (P := P.toOfflineOnline)
            u [] (strat κ) (P.serverQuery κ) (t.val + 1) (Q - (t.val + 1))
            hQeq.le (Fin.snoc hist q_t))).bind
          (fun qs => ProbComp.eval (Adv κ (OfflineOnlineCPIR.encServerViewWords
            (encUnit (), [], List.ofFn fun k => qs (Fin.cast hQeq.symm k))))) := by
      have hfs' : ∀ k (h : Fin k.val → List Bool),
          fs k (κ, encUnit (), [], List.ofFn h) = (strat κ).choose k u [] h :=
        fun k h => hfs_eq k κ u [] h
      rw [← ofFn_snoc hist q_t, OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn
        (qWordSamp := fun κ _ idx => P.serverQuery κ idx) (crsWord := encUnit ())
        (fun _ => rfl) hfs'
        (t.val + 1) (Q - (t.val + 1)) hQeq.le (Fin.snoc hist q_t), PMF.bind_map]
      refine congrArg (ProbComp.eval _).bind (funext fun qs => ?_)
      rw [OfflineOnlineCPIR.ofFn_cast_eq hQeq qs]
      rfl
    cases bit
    · simp only [SingleServerCPIR.chosenIndexGame_eq, A, stepChosenIndexAdversary,
        OfflineOnlineCPIR.hybridStepGame, OfflineOnlineCPIR.encodeMultiQueryServerView,
        Bool.false_eq_true, ↓reduceIte, pmf_norm, h1, h2,
        OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop, Decoder.decode_enc]
      refine congrArg (ProbComp.eval _).bind (funext fun hist => ?_)
      have ht : fs t (κ, encUnit (), [], List.ofFn hist) = (strat κ).choose t u [] hist :=
        hfs_eq t κ u [] hist
      rw [ht]
      exact congrArg (ProbComp.eval _).bind (funext fun q_t => htail hist q_t)
    · simp only [SingleServerCPIR.chosenIndexGame_eq, A, stepChosenIndexAdversary,
        OfflineOnlineCPIR.hybridStepGame, OfflineOnlineCPIR.encodeMultiQueryServerView,
        ↓reduceIte, pmf_norm, h1, h2, OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop,
        Decoder.decode_enc]
      refine congrArg (ProbComp.eval _).bind (funext fun hist => ?_)
      exact congrArg (ProbComp.eval _).bind (funext fun q_t => htail hist q_t)
  simpa only [hEq false, hEq true] using hPriv A hA

/-- Lifting step: for any `SingleServerCPIR` protocol satisfying
`SingleServerCPIR.IsChosenIndexPrivate` whose `serverQuery` is PPT, `P.toOfflineOnline` satisfies
`IsMultiQueryCompPrivate` for every database `D` and query count `Q`. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_of_isChosenIndexPrivate
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsChosenIndexPrivate encIdx)
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => Prod.snd <$> P.query p.1 p.2))
    (D : ι → β) (Q : ℕ) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D Q := by
  have hQueryPPT' : IsPPTOn (encProd encUnary encIdx) encBits (fun p => P.serverQuery p.1 p.2) := by
    simpa only [SingleServerCPIR.serverQuery_eq] using hQueryPPT
  intro strat₀ strat₁ h0 h1 Adv hAdv
  cases Q with
  | zero =>
    have hEq (κ : ℕ) :
        (ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D 0 (strat₀ κ))).map
            (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit)) =
          (ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D 0 (strat₁ κ))).map
            (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit)) := by
      rw [OfflineOnlineCPIR.eval_multiQueryServerView, OfflineOnlineCPIR.eval_multiQueryServerView]
      rfl
    simpa only [hEq] using Game.Indistinguishable.refl
      (fun Adv κ => distinguishingGame
        ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D 0 (strat₁ κ))).map
          (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ))
      (IsPPT encBool) Adv hAdv
  | succ Q =>
    let iRef : ι := (strat₀ 0).choose ⟨0, Nat.zero_lt_succ Q⟩ () [] Fin.elim0
    let encV (κ : ℕ) :
        P.toOfflineOnline.CRS κ × List Bool × (Fin (Q + 1) → List Bool) → List Bool :=
      OfflineOnlineCPIR.encodeMultiQueryServerView (P := P.toOfflineOnline) (κ := κ)
        (fun _ => encUnit)
    let stepAdv (st : ∀ κ, AdaptiveQueryStrategy P.toOfflineOnline κ (Q + 1)) (t : Fin (Q + 1))
        (κ : ℕ) : ℝ≥0 :=
      Game.advantage
        (P.toOfflineOnline.hybridStepGame κ (Q + 1) (st κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef) (fun v => Adv κ (encV κ v)) t false)
        (P.toOfflineOnline.hybridStepGame κ (Q + 1) (st κ) (fun _ => P.serverQuery κ)
          (fun _ => P.serverQuery κ iRef) (fun v => Adv κ (encV κ v)) t true)
    have hbound (κ : ℕ) :
        Game.advantage
            (distinguishingGame
              ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D (Q + 1) (strat₀ κ))).map
                (encV κ)) (Adv κ))
            (distinguishingGame
              ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D (Q + 1) (strat₁ κ))).map
                (encV κ)) (Adv κ)) ≤
          (∑ t : Fin (Q + 1), stepAdv strat₀ t κ) + (∑ t : Fin (Q + 1), stepAdv strat₁ t κ) := by
      have hbind (st : AdaptiveQueryStrategy P.toOfflineOnline κ (Q + 1)) :
          distinguishingGame
              ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D (Q + 1) st)).map
                (encV κ)) (Adv κ) =
            (ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D (Q + 1) st)).bind
              fun v => ProbComp.eval (Adv κ (encV κ v)) := by
        rw [distinguishingGame_eq_bind]
        simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
      rw [hbind (strat₀ κ), hbind (strat₁ κ)]
      exact toOfflineOnline_multiQueryAdvantage_le P κ D (Q + 1) iRef (strat₀ κ) (strat₁ κ)
        (fun v => Adv κ (encV κ v))
    have hsum0 := negligible_finset_sum Finset.univ (stepAdv strat₀) fun t _ =>
      isMultiQueryCompPrivate_toOfflineOnline_of_chosenIndex_step hPriv hQueryPPT' iRef strat₀ h0
        t Adv hAdv
    have hsum1 := negligible_finset_sum Finset.univ (stepAdv strat₁) fun t _ =>
      isMultiQueryCompPrivate_toOfflineOnline_of_chosenIndex_step hPriv hQueryPPT' iRef strat₁ h1
        t Adv hAdv
    exact negligible_of_le (hsum0.add hsum1) hbound

private theorem isPPT_pairCondDistinguisher [DecidableEq ι] {encIdx : ι ↪ List Bool}
    {A : ChosenIndexAdversary ι} (hA : A.IsPPT encIdx) (p : ι × ι) :
    IsPPT encBool (fun κ q => do
      let ((i₀, i₁), st) ← A.choose κ
      if i₀ = p.1 ∧ i₁ = p.2 then A.guess κ st q else pure false) := by
  rcases hA with ⟨hchoose, hguess⟩
  unfold Encryption.encChoiceOut at hchoose
  unfold Encryption.encGuessInput at hguess
  have hcoord (proj : ι × ι → ι) (hproj : ComputableInPolyTime proj (encProd encIdx encIdx) encIdx)
      (target : ι) :
      ComputableInPolyTime
        (fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) =>
          decide (encIdx (proj x.2.1) = encIdx target))
        (encProd (encProd encUnary encBits) (encProd (encProd encIdx encIdx) encBits)) encBool :=
    ComputableInPolyTime.decide_eq'
      ((hproj.comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd _ _))).encoding_comp)
      (ComputableInPolyTime.const (encIdx target))
  have h1 := hcoord Prod.fst (ComputableInPolyTime.fst encIdx encIdx) p.1
  have h2 := hcoord Prod.snd (ComputableInPolyTime.snd encIdx encIdx) p.2
  have hdec : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) => decide (x.2.1.1 = p.1 ∧ x.2.1.2 = p.2))
      (encProd (encProd encUnary encBits) (encProd (encProd encIdx encIdx) encBits)) encBool := by
    simpa only [Function.comp_def, EmbeddingLike.apply_eq_iff_eq, Bool.decide_and] using
      ComputableInPolyTime.bool_and.comp (h1.prod h2)
  have hch := hchoose.preprocess (ComputableInPolyTime.fst encUnary encBits)
  have hcond : IsPPTOn
      (encProd (encProd encUnary encBits) (encProd (encProd encIdx encIdx) encBits)) encBool
      (fun x => if x.2.1.1 = p.1 ∧ x.2.1.2 = p.2 then A.guess x.1.1 x.2.2 x.1.2
        else pure false) :=
    IsPPTOn.ite hdec
      (hguess.preprocess
        (prepare := fun x : (ℕ × List Bool) × ((ι × ι) × List Bool) => (x.1.1, x.2.2, x.1.2))
        (by realize_ppt))
      (ComputableInPolyTime.const false).isPPTOn
  exact hch.bind_with hcond

/-- Helper: on any finite index type `ι`, static pairwise `SingleServerCPIR.IsCompPrivate` implies
adaptive `SingleServerCPIR.IsChosenIndexPrivate` for every index encoding `encIdx`. -/
theorem isChosenIndexPrivate_of_isCompPrivate_of_finite [Finite ι]
    {P : SingleServerCPIR ι β} (encIdx : ι ↪ List Bool) (hPriv : P.IsCompPrivate) :
    P.IsChosenIndexPrivate encIdx := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro A hA
  let Dpair (p : ι × ι) : Crypto.Distinguisher := fun κ q => do
    let ((i₀, i₁), st) ← A.choose κ
    if i₀ = p.1 ∧ i₁ = p.2 then A.guess κ st q else pure false
  have hsum_succ (bit : Bool) (κ : ℕ) :
      (Game.succProbability (ProbComp.eval (P.chosenIndexGame A bit κ)) : ℝ) =
        ∑ p : ι × ι, (Game.succProbability (distinguishingGame
          (ProbComp.eval (P.serverQuery κ (if bit then p.2 else p.1))) (Dpair p κ)) : ℝ) := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
      SingleServerCPIR.chosenIndexGame_eq, distinguishingGame_eq_bind, Dpair, pmf_norm]
    rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
    congr 1
    have hterm (p : ι × ι) :
        ((ProbComp.eval (P.serverQuery κ (if bit then p.2 else p.1))).bind fun q =>
          (ProbComp.eval (A.choose κ)).bind fun c =>
            ProbComp.eval (if c.1.1 = p.1 ∧ c.1.2 = p.2 then A.guess κ c.2 q else pure false)
          ) true =
        ((ProbComp.eval (A.choose κ)).bind fun c =>
          if c.1 = p then (ProbComp.eval (P.serverQuery κ (if bit then c.1.2 else c.1.1))).bind
            fun q => ProbComp.eval (A.guess κ c.2 q)
          else PMF.pure false) true := by
      rw [PMF.bind_comm]
      congr 1
      congr 1
      funext ⟨⟨i₀, i₁⟩, st⟩
      by_cases hp : (i₀, i₁) = p
      · subst hp
        simp
      · have hne : ¬ (i₀ = p.1 ∧ i₁ = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [hp, hne, PMF.bind_const]
    rw [Finset.sum_congr rfl fun p _ => hterm p]
    simp only [PMF.bind_apply]
    rw [ennreal_tsum_finset_sum]
    refine tsum_congr fun c => ?_
    rw [← Finset.mul_sum, Finset.sum_eq_single c.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hc
      exact (hc (Finset.mem_univ _)).elim
  have hle (κ : ℕ) :
      Game.advantage (ProbComp.eval (P.chosenIndexGame A false κ))
          (ProbComp.eval (P.chosenIndexGame A true κ)) ≤
        ∑ p : ι × ι,
          Game.advantage
            (distinguishingGame (ProbComp.eval (P.serverQuery κ p.1)) (Dpair p κ))
            (distinguishingGame (ProbComp.eval (P.serverQuery κ p.2)) (Dpair p κ)) := by
    rw [← NNReal.coe_le_coe, Game.coe_advantage, hsum_succ false κ, hsum_succ true κ,
      ← Finset.sum_sub_distrib, NNReal.coe_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun p _ => (Game.coe_advantage _ _).symm
  exact negligible_of_le (negligible_finset_sum Finset.univ _ fun p _ =>
    hPriv p.1 p.2 (Dpair p) (isPPT_pairCondDistinguisher hA p)) hle

/-- Lifting step: on any finite index type `ι`, static `SingleServerCPIR.IsCompPrivate` together
with a PPT server-query sampler implies `P.toOfflineOnline.IsMultiQueryCompPrivate` for every
database `D` and query count `Q`. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_of_isCompPrivate [Finite ι]
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsCompPrivate)
    (hQueryPPT : IsPPTOn (encProd encUnary encIdx) encBits (fun p => Prod.snd <$> P.query p.1 p.2))
    (D : ι → β) (Q : ℕ) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D Q :=
  toOfflineOnline_isMultiQueryCompPrivate_of_isChosenIndexPrivate
    (isChosenIndexPrivate_of_isCompPrivate_of_finite encIdx hPriv) hQueryPPT D Q

/-- Single-query (`Q = 1`) lifting step: `SingleServerCPIR.IsChosenIndexPrivate` implies `1`-query
`IsMultiQueryCompPrivate` of `P.toOfflineOnline` without requiring a PPT server-query sampler. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_one_of_isChosenIndexPrivate
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsChosenIndexPrivate encIdx) (D : ι → β) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D 1 := by
  intro strat₀ strat₁ h0 h1 Adv hAdv
  obtain ⟨f₀, hf₀, heq₀⟩ := h0 0
  obtain ⟨f₁, hf₁, heq₁⟩ := h1 0
  let A : ChosenIndexAdversary ι :=
    { choose := fun κ => pure ((f₀ (κ, encUnit (), [], []), f₁ (κ, encUnit (), [], [])), [])
      guess := fun κ _ q => Adv κ (OfflineOnlineCPIR.encServerViewWords (encUnit (), [], [q])) }
  have hA : A.IsPPT encIdx := by
    have harg : ComputableInPolyTime
        (fun κ : ℕ => (κ, encUnit (), ([] : List Bool), ([] : List (List Bool))))
        encUnary OfflineOnlineCPIR.encAdaptiveInput := by
      unfold OfflineOnlineCPIR.encAdaptiveInput
      realize_ppt
    refine ⟨?_, ?_⟩
    · unfold Encryption.encChoiceOut
      exact (((hf₀.comp harg).prod (hf₁.comp harg)).prod
        (ComputableInPolyTime.const [])).isPPTOn
    · unfold Encryption.encGuessInput
      refine hAdv.on.preprocess (prepare := fun p : ℕ × List Bool × List Bool =>
        (p.1, OfflineOnlineCPIR.encServerViewWords (encUnit (), [], [p.2.2]))) ?_
      unfold OfflineOnlineCPIR.encServerViewWords
      realize_ppt
  have hEq (bit : Bool) (κ : ℕ) :
      ProbComp.eval (P.chosenIndexGame A bit κ) =
        distinguishingGame
          ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D 1
            (if bit then strat₁ κ else strat₀ κ))).map
            (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView_of_stateless (toOfflineOnline_stateless P κ)]
    let u : P.toOfflineOnline.CRS κ := ()
    have h1 : ProbComp.eval (P.toOfflineOnline.sampleCRS κ) = PMF.pure u := ProbComp.eval_pure _
    have h2 : ∀ x, ProbComp.eval (P.toOfflineOnline.clientSetup κ x) =
        @PMF.pure (P.toOfflineOnline.ClientSetupState κ × List Bool) ((), []) :=
      fun _ => ProbComp.eval_pure _
    simp only [SingleServerCPIR.chosenIndexGame_eq, A, distinguishingGame_eq_bind,
      OfflineOnlineCPIR.runStatelessLoop, OfflineOnlineCPIR.encodeMultiQueryServerView,
      pmf_norm, h1, h2, ofFn_snoc, List.ofFn_zero, List.nil_append]
    cases bit
    · have h : f₀ (κ, encUnit (), [], []) =
          (strat₀ κ).choose ⟨0, Nat.zero_lt_one⟩ u [] Fin.elim0 := by
        have h' := heq₀ κ u [] Fin.elim0
        simp only [List.ofFn_zero] at h'
        exact h'
      simp only [Bool.false_eq_true, ↓reduceIte, h]
      rfl
    · have h : f₁ (κ, encUnit (), [], []) =
          (strat₁ κ).choose ⟨0, Nat.zero_lt_one⟩ u [] Fin.elim0 := by
        have h' := heq₁ κ u [] Fin.elim0
        simp only [List.ofFn_zero] at h'
        exact h'
      simp only [↓reduceIte, h]
      rfl
  simpa only [hEq false, hEq true, Bool.false_eq_true, ↓reduceIte] using hPriv A hA

/-- Single-query (`Q = 1`) compatibility step on finite index types:
`SingleServerCPIR.IsCompPrivate` implies `1`-query `IsMultiQueryCompPrivate` of `P.toOfflineOnline`
without requiring a PPT server-query sampler. -/
theorem toOfflineOnline_isMultiQueryCompPrivate_one_of_isCompPrivate [Finite ι]
    {P : SingleServerCPIR ι β} {encIdx : ι ↪ List Bool}
    (hPriv : P.IsCompPrivate) (D : ι → β) :
    P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D 1 :=
  toOfflineOnline_isMultiQueryCompPrivate_one_of_isChosenIndexPrivate
    (isChosenIndexPrivate_of_isCompPrivate_of_finite encIdx hPriv) D

end SingleServerCPIR

end Cslib.Crypto.Protocols.PIR.Computational
