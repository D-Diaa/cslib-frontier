# Plan: `BPL ⊆ L` (hence `L = RL = BPL`) natively in cslib-frontier

Planning record, 2026-11-30, against main `de82d93da2`. No Lean was built and nothing was posted.
Paths are relative to `CslibFrontier/`. "External" means `openai/math` at `3344da59` (2026-11-24),
read as mathematics only. **V** = verified by reading the cited source; **I** = my inference.

## 1. Recommendation

Restart the proof on the space calculus, in our own definitions, with the architecture of the
external Lean route (one budget-indexed estimator, one simultaneous invariant), reusing what main
already has and deleting the unclosed estimator fragment as its replacement lands. No external code
is imported, translated or depended on.

**I found no credible mathematical shortening of the core** (the shared-environment estimator and
its error induction). The savings available are structural: about 19k lines already on main are
reusable, the external 9k-line program compiler is replaced by `recWith`, and the generality the
Lean route already drops stays dropped. Honest size: **25–38k new lines, about 18–22k deleted**,
low confidence (section 8).

## 2. Status of the claim

- **Not peer reviewed.** The source is an OpenAI preprint dated 2026-09-23 (106 pages), authored by
  an unreleased model. Fortnow's rewrite states it "is not a verification"; he checked the
  hierarchy algebra and the final decision step only (V: `fortnow/AI-Papers`,
  `L-equals-RL-equals-BPL-expository.tex`, section "What this note does and does not establish").
- **Machine checked.** `lean/OAI/Computability/Logspace` is 39 files, 43,045 lines, Mathlib only
  (V: counted). #474 records an independent build with axioms `propext`, `Classical.choice`,
  `Quot.sound` (not re-run here). A community re-check found the challenge and solution definitions
  byte-identical, bodies included, and notes that it does not show the model is the standard one
  (V: `mathcommunity/oai-math-revised` PR #57 and its `NOTES.md`).
- **Community status.** Web search found no erratum, refutation, or simpler proof. Wikipedia's RL
  page states the equality, citing the preprint. A talk "OpenAI's Proof That L = BPL" (Hoza, MIT
  CSAIL, 2026-11-17) is listed; I could not open the page (HTTP 403). An arXiv note (2610.17090)
  says the formal target is narrower than the paper (no compiler or explicit bounds), which matches
  `lean/docs/103.md` (V). Our own #7602 still calls `RL = L` "an open problem".
- **External statement** (V: `lean/ComparatorChallenges/LogspaceEquality.lean`): `L = RL ∧ RL = BPL`
  for `Set (List Bool)`. Machines have `h` read-only input heads with endmarkers, `w` binary
  two-way-infinite work tapes, and one fresh coin per step. Space is the number of distinct work
  positions visited, bounded by `c * clog₂(n+2)` on every word and every coin tape. `RL`/`BPL` carry
  an explicit polynomial clock `c * (n+2)^k` and count accepting coin strings of that length.
- **Ours** (V: `Computability/Complexity/Classes/LogSpace/Randomized.lean:287-301`,
  `Classes/LogSpace.lean:115`): `MultiTapePTM`, no clock in the definition (halting on every branch;
  the clock is derived, `exists_polyClock_of_mem_BPL`), bounds only on `enc a` for an arbitrary
  injective encoding, the same coin counting and thresholds. `L` is `ComputableInLogSpace`.
- **Match.** Same thresholds and coin convention. The models differ in input heads, encodings and
  the clock. I believe the classes coincide for `enc = id` on `List Bool` (I, unproved). The native
  theorem does not depend on this: it is proved against our definitions.

So: the result is machine checked in one external model and unrefereed. Library text should say
"formalized following an unrefereed, machine-checked preprint", not "a classical theorem".

## 3. What main has, component by component

| Component (external file) | Main | Status |
|---|---|---|
| Classes, `RL ⊆ BPL` (`Amplification`) | `Randomized.lean`, `Randomized/Amplification.lean:240` | done |
| Configuration matrix, time layer, paired ports (`ConfigurationGraph`) | `Randomized/PairedPorts.lean:708` `exists_pairedTimeLayerFamily_of_mem_BPL`; logspace ports in `ConfigurationGraph/FairCoin/PairedPorts/` | done |
| Correction-and-copy hierarchy (`ProbabilityHierarchy`, 1,305) | `LogSpaceDerandomization/PairwiseIndependentHash/HierarchyChannels.lean:221` `sub_hierarchyReward_le_radix`; closure is 10 files, 3,382 lines (V: import graph) | done |
| Spectral gap, fourth moments on slices (`AffineSampling`, 2,523) | `Probability/PairwiseIndependentHash/SliceFourthMoment.lean:83`, `ComponentGap.lean`, `Foundations/Combinatorics/Expander/*Shear*` | done |
| Atoms, sample means, compression (`ProbabilityAtoms`, `CompressionBounds`, `EstimatorOperations`) | `StochasticAtom`, `CorrectionAtom`, `TrueSampleMeans`, `SourceRelease`, `RootMetric/`, `RowCompression/` | partial: local lemmas, no consumer |
| Estimator and error induction (`HierarchicalEstimator.lean:2533` `error_estimate`, `EstimatorBounds`) | furthest point is `InitialPilotCompleted.lean`: first correction, one bin, common rate | **missing** |
| Catalytic identifier equality (`CatalyticComparison`) | `Catalytic/Comparison.lean`, `Catalytic/VertexEquality.lean` (7 local bits per frame) | mathematics done, no machine |
| Signed-digit streams (`DyadicArithmetic`) | `Foundations/Analysis/SignedDigitStream/`, `StreamArithmetic/` (4,013 lines, "uncompiled", #9181 open) | mathematics done, no machine |
| Incoming edges by contour traversal (`ContourTraversal`, `ContourPrograms`, `BoundedTours`, 3.1k) | nothing (V: grep) | **missing** |
| Program compiler (`CounterPrograms`, `QueryPrograms`, `RecursivePrograms`, `AllocationPrograms`, `FiniteFieldPrograms`, about 9k with the model files) | `InSpace/` calculus: `loopWith`, `bindWith`, `countWith`, `recWith`, `NatPrime`, `BinaryField*` | replaced, modulo section 4 |
| Realization and its correctness (the `*Evaluation`, `Estimator*` program files, about 20k) | nothing | **missing** |
| Decision (`ProbabilityDecision`, `Equality`) | `majorityWith`; bridge `mem_L_iff_mem_DSPACE` (`Classes/LogSpace.lean:140`) | missing, small |

Only one module outside the directory imports `LogSpaceDerandomization` (V): `StreamArithmetic/
EstimatorRecipes` uses `RowCompression`. The 33k lines are connected to no machine and no endpoint.

## 4. Why the old effort stalled, and what has changed

V: maintainer-side summary `#1444 (comment 6705409937)`, 2026-11-07, and `#1721` comment of
2026-11-04 ("size audit").

1. **Estimator accuracy and availability together.** The recursion was built from the paper's
   text as separate layers (canonical, task, request, raw, completed, normalized). One step (PREP)
   divides by a normaliser and magnifies child error by about `2^(16k)` for an unbounded rate `k`;
   the fix "give the child more budget" violates the termination check `m < M`. Several task kinds
   returned `none`. 447 comments in one week added bounded lemmas without a closing induction.
   **Not removed by any new machinery.** The external route closes it differently (V:
   `HierarchicalEstimator.lean:590-598, 694-707`): one evaluator `forecast M` by recursion on the
   budget, a gate `2a + 2u + A·r < M/8` that makes a task *unavailable* (value 0) until the budget
   pays for its rates and rank, and one invariant `Trust` for rows and vectors, proved by strong
   induction. That this gate resolves our PREP obstruction is **I**, and is pilot P2.
2. **Uniform allocation.** Constants were chosen per lemma. Externally one record fixes them before
   the induction (`Purse`, `askFor`). Not removed; a design rule for the restart.
3. **Catalytic comparison cost** (`B log B` bits). **Removed at the level of mathematics** by
   `Catalytic/VertexEquality.lean`, which landed after the stall report. Not yet on a machine.
4. **Space realization.** Then: nothing. Now `ComputableInSpace.recWith`
   (`InSpace/Recursion.lean:335`). I checked the statement, not assumed it:
   - *Telescoping:* yes. `hspace` asks `(encF saved).length + 1 + need child ≤ need c`, and the
     conclusion is `S + B + log n` with `need (init a) ≤ B a`. Level-dependent frames sum.
   - *Depth-independent constant:* yes; the constant is `12c₀ + 12k + 8|enc d| + 44` (line 396),
     from the certificates of `init` and `body` only.
   - *Same rule as the external one:* `Fare.pull q h q' := lb h + 1 + meter q' ≤ meter q`
     (V: external `RecursivePrograms.lean:625`).
   - *Borrowed memory:* **no primitive.** I believe a cursor and a catalytic vector can be threaded
     as part of the callee frame and the returned value, charged once, because only `saved` is
     charged per level (I, from the types; pilot P1).
   - *Not provided:* loops containing calls must be written as explicit phases in the frame;
     `+1` per level limits depth to `B`; time is existential.
   - Caution from #7602: the first Savitch migration onto `recWith` *grew* (1019 → 1091 lines) until
     register rules and `space` support were added (then 490).

## 5. Routes

Routes C (adapt external Lean) and D (temporary dependency or port) are excluded by the
maintainer's direction of 2026-11-30 and are not considered, including as intermediate stages.

| Route | New lines | Keeps of 33k | Risk | Verdict |
|---|---|---|---|---|
| A. Finish the old development as designed | 30k+ (draft #2454 alone was about 32k, unclosed) | all | Very high: obstruction 1 is in its design | No |
| **B. Restart on the calculus, external Lean architecture as mathematics, salvage** | 25–38k | 11–15k | High, but each obstruction has a known resolution | **Yes** |
| E. Better classical bounds first | — | — | — | No: Saks–Zhou is on main (`SaksZhou/DecisionSpace.lean:165`); Hoza's `log^{3/2}/√loglog` is a different technique and no step toward `L` (I) |

### Shortening candidates

| Idea | Status | Outcome |
|---|---|---|
| Prove only `RL ⊆ L` | sketched | **No material saving.** The estimator approximates a reward additively; one-sided error removes only `RL ⊆ BPL`, already on main. Breaks if a sign-only estimator exists; I know none. |
| Replace the compiler by `recWith` and the `space` tactic | checked (statement) | Saves most of about 9k external lines. Breaks if P1 fails. |
| Fixed precision, fourth moments, elementary gap, exact comparison, average not median, no explicit compiler bounds | checked: already the external Lean route; gap and comparison are on main | Kept. |
| Store values instead of digit streams | sketched | **Impossible at `O(log n)`**: a frame at slack `d` may keep `O(d)` bits but a value needs `Θ(M)`. Streams are intrinsic. |
| Replace the affine-slice sampler by Nisan or a generic expander on main | guess | No. The walk must preserve conditioning on retention slices; Nisan's seed is `log²`. |
| Reingold / `USTCON_mem_L`, regular-digraph connectivity (Reingold–Trevisan–Vadhan) | guess | No known reduction of the missing step; a different open direction. |
| Brute-force incoming edges instead of contours | sketched | Scanning all vertices needs an `O(log n)` counter per frame, hence `log²`. Contours stay. |
| Estimator first at `log²` with full frames, as a cross-check | sketched | Useful as an unlanded test of the mathematics; cannot land (the theorem exists: `BPL_subset_DSPACE_log2_sq`). |
| A literature proof shorter than the preprint | searched | None found. |

## 6. The existing 33k lines

Provisional; M0 confirms each group against the estimator design.

| Group | Lines | Decision |
|---|---|---|
| Exact hierarchy: `CorrectionHierarchy`, `CopyStage`, `FactorialTruncation`, `PilotCorrection`, `ColumnDetector`, `Detected*`, `HierarchyParams`, `PairwiseIndependentHash/{DetectorChannels,HierarchyChannels}` | 3.4k | **Reuse as is** |
| `RootMetric/`, `ProductError`, `SourceRelease`, `TrueSampleMeans`, `ConditionalProductMean`, `StochasticAtom`, `CorrectionAtom`, `AtomCutoffs` | about 3k | **Generalize**: restate once for the task type of M4 |
| `RowCompression/` and `RowCompression.lean` | 4.2k | **Reuse if** the M4 compression is the same two-coordinate scheme; external equivalent is 1.35k, so expect trimming |
| `NormalizedAtomRows/`, `PolynomialAtom*`, `HierarchyRankEnvironment`, cutoffs | about 8k | **Generalize or delete**, decided per file in M0; tied to the layered design |
| `InitialPilot*`, `Pilot*`, `*Tasks`, `*Recipe*`, `Hierarchy{Child,Estimated,Signed,Raw,Source,Shared}*`, `Routed*`, `SignedResidualBins`, `Estimator{Schedule,Precision}`, `HeavyCount*`, `*ProductMean`, `SamplerPrefix`, `FineOmission` | about 14k | **Delete as superseded** when M4's closure lands |

## 7. Milestones

Every milestone lands something with a second client. Rollups are planned from the start (#7523:
dependent layers integrated one at a time cost most of the NL = UL wall clock).

**M0. Audit and tracking issue (days).** Fix the estimator's task type, constants record and the
section 6 table. Kill: none.

**P1. Shared-state recursion and native catalytic equality (pilot, space risk; 0.8–1.5k).**
```lean
theorem ComputableInSpace.recWithState  -- derived from recWith; σ is charged once
  … : ComputableInSpace (fun a => run a (init a, s₀ a)) encA (encPair encB encS)
        fun a => S a + G a + B a + Nat.log2 (encA a).length
```
with `hspace` charging only the saved local frame. Acceptance: a native theorem that `D` nested
`Catalytic.vertexEq` tests on paired-port endpoints run in `O(log n + D)`. Second client: Cook–Mertz
TreeEval (`TreeEval/Space.lean:133`) moved off `ReadMachine`, which #7602 wants removed. **Kill:**
the per-level charge cannot be made `O(1)`, or the derivation needs a new machine argument; then
`recWith` must be generalized before anything else.

**P2. Estimator skeleton and the normalization step (pilot, mathematical risk; 1.5–3k, unlanded
draft until M4).** Our own definitions of the task type, the gate, `forecast`, and
```lean
structure Trusted (c : Constants) (M : ℕ) (t : Tick) : Prop  -- row and vector error ≤ bank * allowance M key
theorem trusted_forecast (M : ℕ) : Trusted c M (forecast M)  -- strong induction on M
```
with the normalization kind proved and the remaining kinds as explicit goals. Acceptance: the
three-node example of #1444 (comment 6705409937), rebuilt as a test, passes through the gate. **Kill:** two weeks without
the normalization step. Then stop and report; the route has no fallback for the mathematics.

**M3. Phase programs over `recWith` (1–2k).** Sequencing and bounded loops with calls, with frame
layout and `need` generated. Clients: `InSpace/NestedLoop.lean` and `Midpoint.lean` re-derived.
Kill: those clients do not shrink.

**M4. Estimator closure (critical path; 10–16k new, about 15–20k deleted).** `trusted_forecast` for
all kinds, then
```lean
theorem card_inaccurate_env_le (F : PairedTimeLayerFamily enc) (a : α) :
  8 * #{σ | 1/8 < |estimate F a σ - F.potential a (F.start a)|} ≤ Fintype.card (Env F a)
```
Reuses the hierarchy, `SliceFourthMoment`, atoms, compression. Reusable output: conditional-mean
sampling on retention slices. Rule from #1721: no helper lands without a consumer in the induction.

**M5. Streams on machines (#9181; 3–5k).** Each `StreamSchedule` as a phase program whose frames
obey `a·d + b·(t − j)`. Second client: weak (dyadic steps of Saks–Zhou, plausibly).

**M6. Reversible in-tree traversal (2.5–4k).** Enumerate predecessors in a functional graph with
one cursor (Cook–McKenzie; Lange–McKenzie–Tapp). Second client: reversible simulation of
deterministic space, plausible, not on main.

**M7. Realization (6–10k).** Each task kind as a phase program with potential `Φ = A·w + D·t`:
```lean
theorem estimateDigit_inSpace :
  ComputableInSpace (estimateDigit F) (encPair encTask encA) encDigit fun p => C * Nat.log2 (encA p.2).length
```

**M8. Decision (0.5–1k).** `BPL_subset_L : BPL enc ⊆ L enc`, `L_eq_RL`, `RL_eq_BPL` by `majorityWith`
over environments; results inventory, ROADMAP, removal of superseded steps.

Critical path: M0 → P2 → M4 → M7 → M8. Parallel: P1 → M3 → {M5, M6} alongside P2/M4. M7 needs
all of them.

## 8. Size and confidence

| | Lines |
|---|---|
| External proof | 43k (dense, undocumented) |
| Existing fragment | 33k, no endpoint |
| Reused from main | about 19k (3.4k hierarchy, about 15.7k elsewhere citing the preprint) plus the calculus |
| New on this plan | 25–38k |
| Deleted | 18–22k |

Confidence that new work stays under 40k: about one in three. The external mathematics is 13.6k
dense lines; our style has cost two to three times that so far. M4 and M7 are 70% of the estimate
and both are guesses calibrated on one data point each.

## 9. NL = UL machinery

Honestly: almost nothing. `RL ⊆ NL = UL` (`Classes/LogSpace/Hoza.lean:78`) is a nondeterministic
upper bound and says nothing about `L`. `NondeterministicQueryMachine`, `DoubleCounting` and
`InductiveCounting` are selector-driven machines with no role in a deterministic estimator. What
transfers is shared infrastructure (`ConfigurationGraph`, `BitsGetElem`) and the process lessons of
#7523 and #9465 (state a shared clock once; plan rollups).

## 10. What would make this fail

- The gate does not remove the PREP obstruction in our formulation (P2), or the invariant needs
  the external environment's exact shape (three channel roles), which forces a redesign of M4.
- Threaded state in `recWith` costs more than `O(1)` per level once real encodings are used (P1).
- M7 is a second proof of the estimator: if phase programs cannot share the definitions of M4,
  its size doubles.
- The external proof is correct only in its own model and some step uses multi-head input or
  all-word space bounds in a way our model does not allow (unlikely; I did not check).
- Review capacity: #1721 produced 447 comments in a week. Without rollups and a closing theorem per
  milestone this repeats.
- An error in the preprint that the external Lean statement avoids by a model detail. No evidence.

## 11. Decisions needed from the maintainer

1. Supersede the "not planned" disposition of #474/#1721 with a new tracking issue; the old phase
   plan stays retired.
2. Confirm the line on sources: reading the external Lean for the mathematics with citation (as
   `Catalytic/Comparison.lean` already does), no code.
3. Wording for an unrefereed, machine-checked source in docstrings and the results inventory.
4. Approve deleting about 18–22k lines on the schedule of section 6, and the order relative to
   #3352 (namespaces) and #7602 (`ReadMachine` removal).
5. Accept the two pilots as gates: no M4 or M7 work before P2 and P1 report.
