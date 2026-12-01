# The program of the estimator (2026-12-01, not for main)

## Layers that exist (branch feat/rl-space)
`InSpace/{CallRecursion,Script,Proc,FiniteSigma,ProcSystem}` (PR #9716), `InSpace/PredecessorTour`; `StreamArithmetic/{AutomatonProc,Automata,
MulProc,PrefixProc,RecipProc,RecipDigit,RankProc,SumProc}` (digits of one operation as a `Proc`: run lemma + length of saved frames);
`HierarchyRankEnvironmentWords` (conditional walk = average over words of sums over wraps, environment moved without identifiers);
`RowCompression/{Clamp,ClampedRow,Listing}`; `RootMetric/SlackRange`; `Estimator/ClampedTable` (`taskTable_eq_taskClamped`).

## Change to make: `ProcSystem`
`par : ((Req × List Frame) × α) → Par` (no state); `leaf : (((Req × List Frame) × σ) × α) → β × σ` (reads everything, linear space + log input).
Base moves read the input in a leaf.

## State, context, requests
- State: cursor (number below P) and catalytic register (`VertexCatState`).
- Context = full meaning of a request, a fold of the requests of the waiting frames (`step : Ctx → Req → Ctx`): task (row/vector), budget M,
  environment sigma, group i, leaf action, expression and position, clock.
- `spec : Ctx → State → Ans × State` by well-founded recursion: the run of the script of the context with `spec` on the stepped contexts.
  Then `calls_proc` needs no run hypothesis; correctness (`spec` digits represent the estimates) is a separate induction on the level.
- Answers are finite (digit, bit, port, token). Candidates (O(d) bits) are never answered; they are found by a loop over kept candidates in the
  frame of the asker, or bit by bit in a tour.

## Candidates of group i of a row
Old ordinal below `(K+1) 2^(128 d)` or a descriptor D = (signal, line, scale offset, budget offset, sign, word, wraps, ports <= 2).
Requests: `valid c`, `rep c`, `kept c` (rep and size test at fixed clock), `eq c c'` (64 visits, catalytic), `vis c` (visit the endpoint and do the
leaf action), digits of `w c nu` (SumProc over descriptors), `u`, `z` (expressions and ranks), `post c nu` (update, clamp).
Final: value of the row function at port p; narrow tables: gate (score tour) and multiplier (detectors at M-1) at the endpoint; moves `fwd p`,
`bwd token` (cap tour). Visits are nested frames with pure leaf actions only.
`WordFits` splits by channel: source tests at x (pure), terminal tests at the endpoint (leaf action), spectators at identifier 0 (pure).

## Numeric layer
Normalized expressions over [-1,1]: leaf, rational constant, scaled sum, product, max, min, reciprocal on [1/4,1]; compiled to nodes with one
`Proc` each. All row functions are such expressions (polynomial switches, rational ramp, clip).

## Split of the work
A numeric expressions; B environment arithmetic in linear space; C from the estimate to BPL in L (conditional on an evaluator);
D tours; E main program.

## Status (2026-12-01, later)
Merged into feat/rl-space: `feat/rl-env` (HierarchyRankEnvironment{Channels,Numbers,Data,Space}: words as numbers, environments as data, all
operations in linear space, tests split by channel), `feat/rl-num` (NumExpr, NumProc, NumFunctions, FrameBounds, ProcAnswer, HierarchyNumExpr,
`concreteParams`), `feat/rl-top` (EnvironmentCode, Decision, ShortRegisters, DecisionSpace: `BPL_subset_L_of_evaluator`, `BPL_eq_L_of_evaluator`,
`RL_eq_L_of_evaluator`; the only missing hypothesis is `EvaluatorInLogSpace`, entry points `EvaluatorInLogSpace.of_approx/of_lists`; needs dyadic
eta, zeta in `StartParams`). Mine: ProcSystem (leaf reads registers+input, par from frames+input), `ProcSystemEval` (`Meaning`, `value`, `calls`),
`ProcSearch` (any/all/nth), `SparseSum`, `WalkTerms`, `LineTerms` (PortSystem), `RowCompression/CandidateList` (PosList, reps, kept, order
statistics), `ClampedTable`. Running delegate: `feat/rl-desc` (increment = one SparseSum over descriptor numbers).
PRs: #9671, #9709 merged; #9710 <- #9711 and #9716 under review.

## Costs
Frame = own request q + state z. need(meaning) = A w + D c + K |q|: the request is paid by the caller. Per call show
|z| <= alpha d + beta (c-c'), |q'| <= alpha d + beta (c-c'), w - w' >= d, c' <= c + gamma d. Clock offsets: up in unary, down in binary.
Context length: |ctx'| <= |ctx| + C |q'| for ALL requests (par_space is for arbitrary stacks); M, clock in unary in the context.

## Units
Group i works in the unit U_i ~ 2 R_{i-1}; prior values are normalized by R_{i-1} (clamp), post values are scaled up to the unit R_i by a separate
node (SumProc with N = 1, v = 3d+..). Dynamic constants (floor rho_i, clamp bound R_i in unit U_i) are leaf streams (powers of two). So all
NumExpr are constants; rational scales (lineScale, midScale) are constant streams by long division.

## Kinds (row context (tau,M,sigma), cursor x)
ordEx i o; ordVis i o; candVis i c; dVis i D; kept i c; rep i c; validEq i c c'; eq i c c' (64 phases of candVis with leaf action);
valid i c; sizeTest i c (prefix word of a difference at fixed clock); num e pos (NumExpr nodes; leaves are digit goals);
rankU, rankK, rankFinal (RankProc over candidates, guarded by rep); w i c nu t (SumProc: prior + guarded terms); wTerm (valid, eq, digit);
term D nu t (scale * path value); pathVal; ordDig i o nu t (nth, then post); rowVal p t; narrow: gate digit (score tour), mult (detectors at M-1);
fwd p / bwd token (cap tour); nthBit i o b (for tours). Base edge visits are one leaf (compute y, act, cursor unchanged). Copy: leaves move the
cursor to the parent and back; identifiers do not change (`identifier_cons`), so leaf tests of the owner work with the leaf's suffix.

## Tours (instance of PredecessorTour)
Node = chain of requests (the same requests as visit frames; context = fold) + phase (start, down with partial bits, up, done). Down steps:
bits of the kept candidate (query nthBit), pure pushes, copy moves, product = paired move fwd on the left child, exact = base edge; up steps: pop
with copy completion. Start p: query class test, fails otherwise. Predecessors: un-pop any legal record, un-base (reverse port), drop last bit
(query), undo pure push, undo product by bwd token (guess), undo copy. Marks = starts, final = empty chain. Candidate index = a number.
Score tour: before moving, assemble the word q = clip floor(2^c score) digit by digit from the last place; final state carries q; loop q downwards.

## RawProc and tour adapter (done)
`InSpace/RawProc`: procedures without scripts, `RunsTo` (runs for given answers), `Proc.raw`, `Proc.runsTo_raw`; `ProcSystem.proc : κ → RawProc`.
`Tour.rawProc` uses `Tour.act` and takes explicit linear-space certificates for initialization and one step. Its `Saves` predicate gives the legal
saved frame and the request to budget in `Meaning.call`. For a bound on legal frame lengths and oracle answers realizing the graph,
`Tour.Oracle.runsTo_up/runsTo_down/runsTo_down_none` reuse the two-level `Runs` proofs and supply the tour cases of `Meaning.calls`
once the start frame and oracle are instantiated. The estimator's tour graph, its oracle agreement, and its space certificates remain to be built.
