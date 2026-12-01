# M7 design decisions (2026-12-01, not for main)

1. `recWithCalls` (`InSpace/CallRecursion`): body linear in (frame, stack, state) + log|a|; only saved frames are charged.
2. `Script`/`Follows.calls` (`InSpace/Script`): a procedure = decision tree of requests; `Follows` ties a `view : Z × Option β → (Z × Q) ⊕ R`
   to it. M3 = `Proc` combinators (ret, ask, bind, loop) with a `noop` request at every boundary, so a view never loops.
3. Frame = (request that created it, program state z). Parameters (task, clock, environment, owner) = fold over waiting frames.
4. Numeric nodes: online arithmetic over signed digits (main's `StreamArithmetic`: avg, max/min, mul, recip, rank). One frame per
   arithmetic node (no composition of schedules); nesting of nodes uses strata. Loop indices near the clock are stored as
   `(side, min i (c-i))`. Recip: early word only at places <= c/2; digits of the word by a separate node.
5. Spec by a well-founded induction on w: "if all requests with smaller w run to their spec, this one does".
6. Constants eta, zeta, theta, lineScale: need dyadic eta, zeta, theta (choose powers of 2 in `exists_trusted`), lineScale rational.
7. Cutoff of fine lines is now `2 (1+|h|)`: `Ready` is `8 u + M <= 8 roof`; P ~ 2^(L + M/8), endpoint `exists_start_estimate`.
8. Do not: replay vertices (space), Newton iteration by nested nodes (log M overshoot), bits with carries.

## Status 2026-12-01 (branch `feat/rl-space`, all proved)

- `InSpace/CallRecursion` (`Calls`, `recWithCalls`), `InSpace/Script` (`Script`, `Follows.calls`), `InSpace/Proc`
  (`Proc`: `ask`, `seq`, `map`, `comap`, `mapAsk`, `loop`, run lemmas; `loop.Saves` records that the item is one of the list).
- `StreamArithmetic/AutomatonProc` (digit automaton as `Proc`, `run_proc`, `length_saves_le`: 4 log(distance) + const),
  `StreamArithmetic/Automata` (`Dig`, `toDig`, avg/max/min with exact values by `stream_spec`).
- Next: (a) product: loops over bands k (descending) and window pairs, index stored as (side, min, i+j-s), accumulator mod
  2^(4+bandMargin k); reuse main's `mulApprox`, `bandFoldMod`, `bandWindowSum`. (b) negation, shifts, constants (automata).
  (c) reciprocal: early word (places <= c/2) as a separate node + products. (d) rank loop. (e) balanced sums: one frame per tree node.
  (f) dyadic eta, zeta, theta; clamp lemma E3 into `rowState`; descriptors = conditionalWalk (p2-space 4.1).
  (g) frames of the estimator, replay of parameters, spec by induction on w, tours (E2 done), decision.
- PRs: #9671 (recursion; waits for delta review and a coordinator decision on repeated whole reviews), #9709 <- #9710 <- #9711
  (estimator accuracy, endpoint `exists_start_estimate`). Deletion of superseded files (11k lines + tests) after #9711.

### Update: E4 settled
- `StreamArithmetic/MulProc`: `run_mulProc` (digits of `mulApprox`), `length_mulProc_le` (saved frame <= 20 (t+16-j) + 2b + 500).
  `Proc` now has `Res` (possible results) and loop invariants with the position; `forRange`, `forDown`, `saves_forRange`, `saves_forDown`.
  Lesson: store indices that are small when the place is near the clock (bands descending); clocks in unary in the parameters.
- Open: a `noop` request saves at most O(t) (bound for structural requests), not yet stated for products.

### Reciprocal (branch feat/rl-space)
- `PrefixProc` (early word, saved frame <= 6 j + 40), `RecipProc`: `alphaProc`, `betaProc` (digits of recipAlpha, recipBeta, with
  `run_*`, `length_*`), `scanProc` (residue mod 2^11 of the shifted prefix, reads the last 11 places only; saved frame <= 80).
- **Clocks inside a reciprocal at outer place k**: nodes alpha, beta have clock recipCutoff k = k/2 + 7 (they read x there, whatever
  place is asked); nodes half and prod must only be asked near k. So the average there must be windowed (`scanProc`, not the automaton
  that starts at place 0). A `beta` request from the product at place r saves 20 (u - r) <= 20 k, paid by the drop k - (k/2 + 7).
- Left: `halfProc` (windowed average of alpha and prod, two scans per residue), `recipProc` (window 11 at s + 8, divide by 128), suffix node
  (0 below the cutoff, else x). Use `recip64Approx_emod_sixteen` (private on main; make public) and `eval` lemmas as models.

### Numeric layer complete (2026-12-01, branch feat/rl-space)
- Average/max/min: `AutomatonProc`, `Automata`. Windowed average: `RecipDigit.halfProc`. Product: `MulProc`. Reciprocal:
  `PrefixProc`, `RecipProc` (alpha, beta, scan), `RecipDigit.recipProc` (requests carry a bit: stream of place t or t-1).
  Rank over indexed operands: `RankProc` (`cmpProc`, `cntProc`, `selProc`, `rankProc`; `run_rankProc`).
- Missing in this layer: saved-frame bounds of half, recip, rank (as in `length_mulProc_le`); bounds for `noop` requests;
  nodes: negation (digit map), suffix (0 below the cutoff), constants (rational with public data), shifts by 2^v (clip).
- Pattern for lemmas: never `rfl` across `.map`/`.seq` with numerals; use `script_map`, `script_seq`, `script_comap`, `run_ask`,
  `run_seqScript (r := ..) (s' := s) _ _ (by rw [script_comap]; exact ..) hn`; keep numerals behind a def (`divBase`, `cmpFin`).

### Next step: `ProcSystem` (one body from a finite family of procedures)
- Data: finite `κ`; `Req` encoded with `kind : Req → κ`; `procs k : Proc encPar encReq encB encB`; `par : replayed parameters of the
  frame in control from (waiting frames, its request, state, input)`, linear space.
- Frame = (request that created it, `Option` of a tagged program state `Σ k, (procs k).Z`); fresh frames have `none`.
  Body: compute par, dispatch on `kind req` (`finite_cases`), run `view` of that procedure (`Proc.again`), wrap requests as fresh frames.
  State-changing requests (moves, catalytic leaf actions) are procedures whose last step acts on the state: give `Proc` a state
  variant or handle "leaf kinds" separately: a leaf kind is a pure function (par, state) -> (answer, state) with no calls.
- Theorem: if for every request the script of its procedure, run with the oracle `spec`, gives `spec`, all saved frames satisfy
  `length + 1 + need(child) <= need(parent)`, and `need` is well founded through a rank, then `Calls` with the spec holds
  (induction on the rank, `Script.Follows.calls`), hence `recWithCalls`.
- Then instantiate: numeric nodes (done), structural nodes (existence, equality, walks), tours (`PredecessorTour`), leaf moves.

### `InSpace/ProcSystem` done (M3 complete)
- `ProcSystem` (kinds, procedures, leaves, parameters from waiting frames), `calls_proc`, `calls_leaf`, `body_space`, `computableInSpace`.
- Use: give `spec`, a rank on requests, and for each request the hypotheses of `calls_proc`; induct.
- Next: (1) a toy/first client that is also useful: formulas of streams (avg/max/mul tree) evaluated in space by depth, to test `ProcSystem`
  with numeric nodes and the clock potential; (2) the estimator: Req type, Par (task, clock, environment), kinds.
