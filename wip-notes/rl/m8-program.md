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
