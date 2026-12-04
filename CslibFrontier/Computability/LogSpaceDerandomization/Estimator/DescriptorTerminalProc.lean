/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer

/-!
# Terminal procedures of recursive descriptors

The three kinds of recursive descriptor use one request and reply alphabet. A terminal reply
is a Boolean. A product can also receive the inverse port of its left move. The final child
request is distinguished from the local source and midpoint tests and from the paired moves.
Its row call and endpoint map are reconstructed from the descriptor and caller's parameters.

## Main results

`runsTo` relates the common controller to the copy, product and single-child operations.
`proc_lengths` bounds its suspended frames and requests at a fixed inverse-port count.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.DescriptorTerminal

open Cslib.Probability Cslib.LogSpaceEstimation Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-- The recursive terminal controllers, selected after reconstructing the descriptor. -/
inductive Kind where
  /-- Preparation, direct and negative lines have one child. -/
  | single
  /-- A copy line projects into a parent row. -/
  | copy
  /-- A product makes a paired left move before visiting its right child. -/
  | product
  deriving DecidableEq, Fintype

/-- A request selects a local operation of one controller. -/
inductive Request (K : ℕ) where
  /-- A single-child source test or delegation. -/
  | single (request : CopyParentRead.Request)
  /-- A copy's entry, delegation or source restoration. -/
  | copy (request : CopyParentRead.Request)
  /-- A product's tests, paired moves or delegation. -/
  | product (request : ProductVisit.Request K)
  deriving Fintype

/-- An inverse port, a guard bit or a terminal result bit. -/
abbrev Reply (K : ℕ) := ProductVisit.Answer K Bool

/-- An exact descriptor is handled by the base leaf, with no recursive controller. -/
def kindOf {m : ℕ} : DescKind (Fin (m + 1)) → Option Kind
  | .exact => none
  | .copy _ _ => some .copy
  | .product => some .product
  | _ => some .single

/-- The single-child controller serves exactly the descriptors that read one port. -/
theorem kindOf_eq_single_iff {m : ℕ} (kind : DescKind (Fin (m + 1))) :
    kindOf kind = some .single ↔ kind.readsSinglePort := by
  rw [DescKind.readsSinglePort_iff]
  cases kind <;> simp [kindOf]

/-- Select the recursive controller from a numbered descriptor. The kind digit precedes
the group-dependent digits, so selection needs only the requested index. -/
def kindAt (m i : ℕ) : Option Kind :=
  kindOf (Desc.ofNat m 0 0 i).kind

/-- Decoding the other digits at the actual group and port bounds preserves controller
selection. -/
theorem kindAt_eq (m N d i : ℕ) :
    kindAt m i = kindOf (Desc.ofNat m N d i).kind := by
  rfl

/-- The only descriptor kind without a recursive controller is the exact line. -/
theorem kindAt_eq_none_iff (m N d i : ℕ) :
    kindAt m i = none ↔ (Desc.ofNat m N d i).kind = .exact := by
  rw [kindAt_eq m N d]
  cases (Desc.ofNat m N d i).kind <;> simp [kindOf]

/-- The dispatcher's kind selector uses linear space in the compact request index. -/
theorem kindAt_inSpace (m : ℕ) :
    ComputableInSpace (kindAt m) encNat (encOption (encFinite Kind))
      fun i => (encNat i).length :=
  budget_finite kindOf
    (encDesc_kind_budget (budget_descOfNat m (budget_const 0) (budget_const 0)
      (budget_id (.refl _))))

/-- This request extends the current terminal scope with the caller's endpoint check. -/
def Request.delegatesTerminal {K : ℕ} : Request K → Bool
  | .single .read | .copy .read | .product .right => true
  | _ => false

/-- The terminal request of the recursive controller selected by this descriptor kind. -/
def Kind.terminalRequest {K : ℕ} : Kind → Request K
  | .single => .single .read
  | .copy => .copy .read
  | .product => .product .right

/-- Each kind's terminal request delegates to the lower row. -/
theorem Kind.terminalRequest_delegates {K : ℕ} (κ : Kind) :
    (κ.terminalRequest (K := K)).delegatesTerminal = true := by
  cases κ <;> rfl

/-- Local guards and copy cursor operations that require no earlier table call. -/
inductive LocalOp where
  /-- Check the source of a single-child descriptor. -/
  | singleEnter
  /-- Leave the cursor of a single-child descriptor in place. -/
  | singleRestore
  /-- Check the copy source and enter its parent. -/
  | copyEnter
  /-- Restore a copy's source from the parent. -/
  | copyRestore
  /-- Check the source of a product. -/
  | productSource
  /-- Check the midpoint of a product. -/
  | productMidpoint
  deriving DecidableEq, Fintype

/-- Select a local operation. Paired moves and child delegations use other procedures. -/
def Request.localOp {K : ℕ} : Request K → Option LocalOp
  | .single .enter => some .singleEnter
  | .single .restore => some .singleRestore
  | .copy .enter => some .copyEnter
  | .copy .restore => some .copyRestore
  | .product .source => some .productSource
  | .product .midpoint => some .productMidpoint
  | _ => none

/-- Local operations never delegate a terminal visit. -/
theorem Request.delegatesTerminal_of_local {K : ℕ} {q : Request K} {op : LocalOp}
    (h : q.localOp = some op) : q.delegatesTerminal = false := by
  rcases q with q | q | q <;> cases q <;> cases h <;> rfl

/-- The left move starts at the outgoing row port. Its inverse carries the token returned
by that move. Requests outside this pair have no motion. -/
def Request.productMotion {K : ℕ} : Request K → Option (Option (Fin K))
  | .product .left => some none
  | .product (.undo token) => some (some token)
  | _ => none

/-- The forward midpoint request selects the outgoing port. -/
theorem Request.productMotion_left (K : ℕ) :
    (Request.product (.left : ProductVisit.Request K)).productMotion = some none := by
  simp only [Request.productMotion]

/-- A local guard or copy operation never invokes a paired row move. -/
theorem Request.productMotion_of_local {K : ℕ} {q : Request K} {op : LocalOp}
    (h : q.localOp = some op) : q.productMotion = none := by
  rcases q with q | q | q <;> cases q <;> cases h <;> rfl

/-- The terminal visit and the paired midpoint move are separate requests. -/
theorem Request.productMotion_of_delegate {K : ℕ} {q : Request K}
    (h : q.delegatesTerminal = true) : q.productMotion = none := by
  rcases q with q | q | q <;> cases q <;> cases h <;> rfl

variable {K m : ℕ}

private def Request.kind : Request K → Kind
  | .single _ => .single
  | .copy _ => .copy
  | .product _ => .product

private def Request.canDelegate (q : Request K) (κ : DescKind (Fin (m + 1))) : Bool :=
  q.delegatesTerminal && (kindOf κ == some q.kind)

/-- Reconstruct the lower row and endpoint check from a terminal delegation. A request
addressed to a different descriptor kind supplies no child. -/
noncomputable def Request.terminalChild (q : Request K) (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) : Option (Desc.TerminalReadCall m) :=
  if q.canDelegate D.kind then D.terminalReadCall p τ rounds N M d P σ else none

/-- The selected controller delegates to the descriptor's final child. -/
theorem Kind.terminalRequest_child (κ : Kind) (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    (h : kindOf D.kind = some κ) :
    (κ.terminalRequest (K := K)).terminalChild D p τ rounds N M d P σ =
      D.terminalReadCall p τ rounds N M d P σ := by
  unfold Request.terminalChild Request.canDelegate
  rw [Kind.terminalRequest_delegates, h]
  cases κ <;> rfl

/-- A successful request guard leaves precisely the descriptor's final child lookup. -/
theorem Request.terminalChild_eq_some (q : Request K) (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) {r : Desc.TerminalReadCall m}
    (h : q.terminalChild D p τ rounds N M d P σ = some r) :
    D.terminalReadCall p τ rounds N M d P σ = some r := by
  unfold terminalChild at h
  split at h
  · exact h
  · cases h

/-- A delegated child call decreases the clock by at least the caller's slack. -/
theorem Request.terminalChild_budget_add_slack_le (q : Request K)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : Desc.TerminalReadCall m}
    (h : q.terminalChild D p τ rounds N M d P σ = some r) : r.row.clock + d ≤ M := by
  exact D.terminalReadCall_budget_add_slack_le p τ rounds N M d P σ
    (q.terminalChild_eq_some D p τ rounds N M d P σ h)

/-- The clock spent by a delegated terminal child covers changes in its maximum exponent
and in the encoded size of its frame. -/
theorem Request.terminalChild_growth_add_clock_le (q : Request K)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) {r : Desc.TerminalReadCall m}
    (hoff : D.offset < 2 * d) (h : q.terminalChild D p τ rounds N M d P σ = some r) :
    r.row.task.maxExponent + r.row.clock ≤ τ.maxExponent + M ∧
      r.row.task.frameCost + RowTaskData.frameRate m * r.row.clock ≤
        τ.frameCost + RowTaskData.frameRate m * M := by
  exact D.terminalReadCall_growth_add_clock_le p τ rounds N M d P σ hoff
    (q.terminalChild_eq_some D p τ rounds N M d P σ h)

/-- Delegation preserves the canonical representation of the caller's field environment. -/
theorem Request.terminalChild_environment (q : Request K)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d : ℕ) {P : ℕ} [Fact P.Prime] (σ : Environment P 3)
    {r : Desc.TerminalReadCall m}
    (h : q.terminalChild D p τ rounds N M d P (ofEnv σ) = some r) :
    ∃ σ' : Environment P 3, r.row.environment = ofEnv σ' := by
  exact D.terminalReadCall_environment p τ rounds N M d σ
    (q.terminalChild_eq_some D p τ rounds N M d P (ofEnv σ) h)

/-- Decode a terminal child request within the shared register budget, without using the
shared cursor. This is the parameter transition of a terminal delegation. -/
theorem budget_terminalChild {α : Type} {enc : α ↪ List Bool} {B : α → ℕ} (p : EstimatorParams)
    (rounds N : ℕ) {q : α → Request K} {D : α → Desc m} {τ : α → RowTaskData m}
    {M d P roof : α → ℕ} {σ : α → EnvData 3}
    (hq : ComputableInSpace q enc (encFinite (Request K)) B)
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a => (q a).terminalChild (D a) {p with roof := roof a} (τ a)
      rounds N (M a) (d a) (P a) (σ a)) enc (encOption Desc.encTerminalReadCall) B :=
  budget_ite (budget_finite (fun (r, k) => r.canDelegate k)
      (budget_prod hq (encDesc_kind_budget hD)))
    (Desc.budget_terminalReadCall p rounds N hD hτ hM hd hs hP hσ hroof) (budget_const none)

private def terminal {R : Type} : R → ProductVisit.Answer K R := fun b => .inr (.inr b)

private def sendCopy {R : Type} : CopyParentRead.Answer R → ProductVisit.Answer K R
  | .inl b => .inr (.inl b)
  | .inr b => terminal b

private def decodeCopy {R : Type} : ProductVisit.Answer K R → CopyParentRead.Answer R
  | .inl _ => .inl false
  | .inr a => a

private theorem decodeCopy_sendCopy {R : Type} (a : CopyParentRead.Answer R) :
    decodeCopy (sendCopy (K := K) a) = a := by
  cases a <;> rfl

/-- The local operations return a guard bit and a cursor. Only copy entry and restoration
can change the cursor. -/
noncomputable def localResult (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (op : LocalOp) (x : ℕ) : Bool × ℕ :=
  match op with
  | .singleEnter => ((D.singleVisitCall p τ rounds N M d P σ x).isSome, x)
  | .singleRestore => (true, x)
  | .copyEnter =>
    let r := D.copyVisitEntry p τ rounds N M d P σ x
    (r.1, if r.1 then r.2 else x)
  | .copyRestore => (true, D.copyVisitRestore P x)
  | .productSource => (D.productVisitSource p τ M d P σ x, x)
  | .productMidpoint => (Desc.productVisitMidpoint (D.firstRowCall p τ rounds N M d P σ) P x, x)

/-- Local guards and copy movements preserve the cursor's field range. -/
theorem localResult_cursor_lt (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (op : LocalOp) {x : ℕ} (hx : x < P) :
    (localResult D p τ rounds N M d P σ op x).2 < P := by
  cases op with
  | copyEnter =>
    dsimp only [localResult]
    split
    · exact D.copyVisitEntry_cursor_lt p τ rounds N M d P σ hx
    · exact hx
  | copyRestore => exact D.copyVisitRestore_cursor_lt hx
  | singleEnter | singleRestore | productSource | productMidpoint => exact hx

/-- All local descriptor operations fit in the common register budget. -/
theorem budget_localResult {α : Type} {enc : α ↪ List Bool} {B : α → ℕ} (p : EstimatorParams)
    (rounds N : ℕ) {op : α → LocalOp} {D : α → Desc m} {τ : α → RowTaskData m}
    {M d P x roof : α → ℕ} {σ : α → EnvData 3}
    (hop : ComputableInSpace op enc (encFinite LocalOp) B)
    (hD : ComputableInSpace D enc encDesc B) (hτ : ComputableInSpace τ enc encRowTaskData B)
    (hM : ComputableInSpace M enc encNat B) (hd : ComputableInSpace d enc encNat B) (hs : d ≼ B)
    (hP : ComputableInSpace P enc encNat B) (hσ : ComputableInSpace σ enc (encEnvData 3) B)
    (hx : ComputableInSpace x enc encNat B) (hroof : ComputableInSpace roof enc encNat B) :
    ComputableInSpace (fun a => localResult (D a) {p with roof := roof a} (τ a)
      rounds N (M a) (d a) (P a) (σ a) (op a) (x a)) enc encCopyMove B := by
  let isOp (k : LocalOp) := budget_finite (encC := encBool) (fun u => decide (u = k)) hop
  have hsingle := Desc.budget_singleVisitCall p rounds N hD hτ hM hd hs hP hσ hx hroof
  have hcopy := Desc.budget_copyVisitEntry p rounds N hD hτ hM hd hs hP hσ hx hroof
  have hrestore := Desc.budget_copyVisitRestore hD hP hx
  have hsource := Desc.budget_productVisitSource p hD hτ hM hd hs hP hσ hx hroof
  have hfirst := budget_firstRowCall p rounds N hD hτ hM hd hs hP hσ hroof
  have hmid := Desc.budget_productVisitMidpoint hfirst hP hx
  refine (budget_ite (isOp .singleEnter) (budget_prod (budget_optionIsSome hsingle) hx)
    (budget_ite (isOp .copyEnter) (budget_prod hcopy.fst' (budget_ite hcopy.fst' hcopy.snd' hx))
      (budget_ite (isOp .copyRestore) (budget_prod (budget_const true) hrestore)
        (budget_ite (isOp .productSource) (budget_prod hsource hx)
          (budget_ite (isOp .productMidpoint) (budget_prod hmid hx)
            (budget_prod (budget_const true) hx)))))).of_enc_eq fun a => ?_
  cases op a <;> simp [localResult]

private noncomputable def relabel {Q A R : Type} [Finite Q] [Finite A] [Finite R]
    (p : Proc encUnit (encFinite Q) (encFinite A) (encFinite R))
    (tag : Q → Request K) (decode : ProductVisit.Answer K R → A) :
    Proc encUnit (encFinite (Request K)) (encFinite (ProductVisit.Answer K R))
      (encFinite (ProductVisit.Answer K R)) :=
  ((p.mapAns decode (of_finite decode)).map (terminal ∘ Prod.snd) (of_finite _)).mapAsk
    (tag ∘ Prod.snd) (of_finite _)

/-- Run a recursive descriptor with finite terminal results. Single-child descriptors never
change the source locally. For copies and products, the result determines whether to undo
the local move after the terminal call. -/
noncomputable def visitProc (K : ℕ) {R : Type} [Fintype R] (fallback : R)
    (restoreAfter : R → Bool) : Kind → Proc encUnit (encFinite (Request K))
      (encFinite (ProductVisit.Answer K R)) (encFinite (ProductVisit.Answer K R))
  | .single => relabel (CopyParentRead.proc fallback (fun _ => false)) .single decodeCopy
  | .copy => relabel (CopyParentRead.proc fallback restoreAfter) .copy decodeCopy
  | .product => relabel (ProductVisit.proc K fallback restoreAfter) .product id

/-- Follow a recursive descriptor to its terminal cursor, undoing local moves after rejection. -/
noncomputable abbrev proc (K : ℕ) := visitProc K false (!·)

/-- Interpret a descriptor's common requests with finite results and a shared state. The local
part performs the same tests and reversible moves for all terminal actions. -/
noncomputable def visitOracle {R S : Type} (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R) :
    Request K → S → ProductVisit.Answer K R × S
  | .single q, s =>
    (D.singleVisitOracle fallback p τ rounds N M d P σ o.cursor o.read q s).map sendCopy id
  | .copy q, s =>
    (D.copyVisitOracle fallback p τ rounds N M d P σ o.cursor o.move o.read q s).map sendCopy id
  | .product q, s =>
    D.productVisitOracle fallback p τ rounds N M d P σ o.cursor o.left o.read o.undo q s

section Interpretation

variable (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
  (rounds N M d P : ℕ) (σ : EnvData 3)

/-- The restoring oracle runs a descriptor's local test or motion on the shared cursor. -/
theorem visitOracle_local {S R : Type} (fallback : R)
    (o : DescriptorVisitOracle m K S R) {q : Request K} {op : LocalOp}
    (h : q.localOp = some op) (s : S) (hmove : o.move (o.cursor s) s = s) :
    visitOracle fallback D p τ rounds N M d P σ o q s =
      (let r := localResult D p τ rounds N M d P σ op (o.cursor s)
       (.inr (.inl r.1), o.move r.2 s)) := by
  have hs := D.singleVisitOracle_local fallback p τ rounds N M d P σ o.cursor o.read s
  have hc := D.copyVisitOracle_local fallback p τ rounds N M d P σ o.cursor o.move o.read s
  have hp := D.productVisitOracle_local fallback p τ rounds N M d P σ o.cursor o.left o.read
    o.undo s
  rcases q with q | q | q <;> cases q <;> cases h <;>
    simp only [visitOracle, localResult, hs.1, hs.2, hc.1, hc.2, hp.1, hp.2, Prod.map,
      sendCopy, id_eq, hmove]
  split <;> simp only [*]

/-- Every terminal delegation uses its reconstructed child and endpoint map. A missing
child returns the fallback and preserves the shared state. -/
theorem visitOracle_terminal {S R : Type} (fallback : R)
    (o : DescriptorVisitOracle m K S R) {q : Request K} (h : q.delegatesTerminal = true) (s : S) :
    visitOracle fallback D p τ rounds N M d P σ o q s =
      ((q.terminalChild D p τ rounds N M d P σ).elim (fallback, s)
        (fun r => o.read r.row r.endpoint s)).map (fun b => .inr (.inr b)) id := by
  rcases q with q | q | q <;> cases q <;> cases h
  all_goals
    cases hk : D.kind <;>
      simp [visitOracle, Desc.singleVisitOracle_read, Desc.copyVisitOracle_read,
        Desc.productVisitOracle_right, Request.terminalChild, Request.canDelegate,
        Request.delegatesTerminal, Request.kind, hk, kindOf, Prod.map, sendCopy]
  all_goals rfl

/-- Only the forward midpoint move and its inverse lack both a local operation and
a terminal delegation. -/
theorem Request.exists_productMotion {q : Request K}
    (hterminal : q.delegatesTerminal = false) (hlocal : q.localOp = none) :
    ∃ move, q.productMotion = some move := by
  rcases q with q | q | q <;> cases q <;>
    simp_all [Request.delegatesTerminal, Request.localOp, Request.productMotion]

/-- A paired request to the shared descriptor oracle takes both directions from the
same first row lookup. The forward answer returns the chosen inverse token. -/
theorem visitOracle_productMotion {S R : Type} (fallback : R)
    (o : DescriptorVisitOracle m K S R) {q : Request K} {inverse : Option (Fin K)}
    (h : q.productMotion = some inverse) (s : S) :
    let first := D.productLeftCall p τ rounds N M d P σ
    visitOracle fallback D p τ rounds N M d P σ o q s =
      inverse.elim
        ((first.bind (fun r => o.left r s)).elim (.inr (.inl false), s)
          (fun (token, z) => (.inl token, z)))
        (fun token => (.inr (.inl false), first.elim s (fun r => o.undo r token s))) := by
  have hm := D.productVisitOracle_motion fallback p τ rounds N M d P σ o.cursor o.left o.read
    o.undo inverse s
  rcases q with q | q | q <;> cases q <;> cases h <;>
    simpa only [visitOracle, Option.elim_none, Option.elim_some] using hm

variable (left : RowCallData m → ℕ → Option (Fin K × ℕ))
  (advance : RowCallData m → DescEndpointMap m → ℕ → Bool × ℕ)
  (undo : RowCallData m → Fin K → ℕ → ℕ)

/-- Interpret the common requests using the supplied earlier-row operations. Selection and
local cursor changes reuse the descriptor procedures. -/
noncomputable def oracle : Request K → ℕ → Reply K × ℕ :=
  visitOracle false D p τ rounds N M d P σ ⟨id, fun y _ => y, left, advance, undo⟩

/-- The local interpreter returns the controller oracle's guard and cursor without supplying
any child operation. -/
theorem oracle_local {q : Request K} {op : LocalOp} (h : q.localOp = some op) (x : ℕ) :
    oracle D p τ rounds N M d P σ left advance undo q x =
      (let r := localResult D p τ rounds N M d P σ op x
       (.inr (.inl r.1), r.2)) :=
  visitOracle_local D p τ rounds N M d P σ false
    ⟨id, fun y _ => y, left, advance, undo⟩ h x rfl

private theorem relabel_runs {S Q A R : Type} [Finite Q] [Finite A] [Finite R]
    (p : Proc encUnit (encFinite Q) (encFinite A) (encFinite R))
    (tag : Q → Request K) (decode : ProductVisit.Answer K R → A)
    {read : Q → S → A × S} {out : Request K → S → ProductVisit.Answer K R × S} {x : S} {r : R × S}
    (h : p.raw.RunsTo () read (p.start (), none) x r)
    (hout : ∀ q s, ((out (tag q) s).map decode id) = read q s) :
    let k := relabel p tag decode
    k.raw.RunsTo () out (k.start (), none) x (terminal r.1, r.2) := by
  have hr := (relabel p tag decode).runsTo_raw () out x
  have hvalue : ((relabel p tag decode).script ()).run out x = (terminal r.1, r.2) := by
    change (Script.mapAsk tag (((p.mapAns decode (of_finite decode)).script ()).bind
      fun b => Script.ret (terminal b))).run out x = _
    rw [Proc.run_mapAsk tag _ (oracle := fun q => out (tag q)) (fun _ _ => rfl), Script.run_bind]
    rw [Proc.run_mapAns p (of_finite decode) (fun q s => hout q s),
      (p.runsTo_raw () read x).unique h]
    rfl
  exact hvalue ▸ hr

/-- The result of the selected recursive descriptor operation. -/
noncomputable def value (κ : Kind) (x : ℕ) : Bool × ℕ :=
  match κ with
  | .single => D.singleTerminal false p τ rounds N M d P σ id advance x
  | .copy => D.copyTerminal p τ rounds N M d P σ advance x
  | .product => D.productTerminal p τ rounds N M d P σ left advance undo x

/-- The shared controller returns the terminal bit and final cursor of the chosen operation. -/
theorem runsTo (κ : Kind) (x : ℕ) :
    let k := proc K κ
    let r := value D p τ rounds N M d P σ left advance undo κ x
    k.raw.RunsTo () (oracle D p τ rounds N M d P σ left advance undo) (k.start (), none) x
      (.inr (.inr r.1), r.2) := by
  cases κ with
  | single =>
    refine relabel_runs _ .single decodeCopy
      (D.singleTerminal_runsTo false p τ rounds N M d P σ id advance x) fun q s => ?_
    simp only [oracle, visitOracle, Prod.map, decodeCopy_sendCopy, id_eq]
  | copy =>
    refine relabel_runs _ .copy decodeCopy
      (D.copyTerminal_runsTo p τ rounds N M d P σ advance x) fun q s => ?_
    simp only [oracle, visitOracle, Prod.map, decodeCopy_sendCopy, id_eq]
  | product =>
    exact relabel_runs _ .product id
      (D.productTerminal_runsTo p τ rounds N M d P σ left advance undo x) (fun _ _ => rfl)

end Interpretation

/-- The always-restoring controller runs the existing recursive visit with the shared reply
encoding. The kind check excludes exact descriptors, whose endpoint is handled by a leaf. -/
theorem restoring_runsTo {R S : Type} [Fintype R] (fallback : R)
    (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) (o : DescriptorVisitOracle m K S R) (s : S)
    {κ : Kind} (hκ : kindOf D.kind = some κ) :
    let k := visitProc K fallback (fun _ => true) κ
    let r := D.restoringVisit fallback p τ rounds N M d P σ o s
    k.raw.RunsTo () (visitOracle fallback D p τ rounds N M d P σ o) (k.start (), none) s
      (.inr (.inr r.1), r.2) := by
  cases hk : D.kind with
  | exact => simp [kindOf, hk] at hκ
  | copy i j =>
    have h : κ = .copy := by simpa [kindOf, hk, eq_comm] using hκ
    subst κ
    refine relabel_runs _ .copy decodeCopy (D.copyVisit_runsTo fallback p τ rounds N M d P σ
      o s hk) fun _ _ => ?_
    simp only [visitOracle, Prod.map, decodeCopy_sendCopy, id_eq]
  | product =>
    have h : κ = .product := by simpa [kindOf, hk, eq_comm] using hκ
    subst κ
    exact relabel_runs _ .product id (D.productVisit_runsTo fallback p τ rounds N M d P σ
      o s hk) (fun _ _ => rfl)
  | prep | direct | neg =>
    have h : κ = .single := by simpa [kindOf, hk, eq_comm] using hκ
    subst κ
    have hs := D.kind.readsSinglePort_iff.mpr (by simp [hk])
    refine relabel_runs _ .single decodeCopy
      (D.singleVisit_runsTo fallback p τ rounds N M d P σ o s hs) fun _ _ => ?_
    simp only [visitOracle, Prod.map, decodeCopy_sendCopy, id_eq]

/-- Both the frame and request have fixed encoded length for fixed result type and port count. -/
theorem proc_lengths (K : ℕ) {R : Type} [Fintype R] (fallback : R) (restoreAfter : R → Bool) :
    ∃ C : ℕ, ∀ κ (z : (visitProc K fallback restoreAfter κ).Z) q,
      ((visitProc K fallback restoreAfter κ).enc z).length +
        (encFinite (Request K) q).length ≤ C := by
  obtain ⟨Cs, hs⟩ := CopyParentRead.proc_lengths fallback (fun _ => false)
  obtain ⟨Cc, hc⟩ := CopyParentRead.proc_lengths fallback restoreAfter
  obtain ⟨Cp, hp⟩ := ProductVisit.proc_lengths K fallback restoreAfter
  refine ⟨Cs + Cc + Cp + Nat.card (Request K), fun κ z q => ?_⟩
  have hq := (length_encFinite_lt q).le
  cases κ with
  | single =>
    have hz := Nat.le_trans (Nat.le_add_right _ _) (hs z .enter)
    change ((CopyParentRead.proc fallback (fun _ => false)).enc z).length + _ ≤ _
    omega
  | copy =>
    have hz := Nat.le_trans (Nat.le_add_right _ _) (hc z .enter)
    change ((CopyParentRead.proc fallback restoreAfter).enc z).length + _ ≤ _
    omega
  | product =>
    have hz := Nat.le_trans (Nat.le_add_right _ _) (hp z .source)
    change ((ProductVisit.proc K fallback restoreAfter).enc z).length + _ ≤ _
    omega

end Matrix.HierarchyParams.H4RankEnvironment.DescriptorTerminal
