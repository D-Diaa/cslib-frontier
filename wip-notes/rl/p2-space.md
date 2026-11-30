# P2-space: can the recursive estimator be evaluated in O(log n) space over the calculus?

Written mathematics only. No Lean was built. Branch read: `feat/rl-estimator-design` (`ec438b2d07`)
and `origin/feat/rl-shared-recursion` (`e09ae53a19`). Marks: **P** proved here by hand, **M** statement
on main (or on the named branch) read, **S** sketched, **B** believed. "Est" = `p2-estimator.md`,
"Rev" = `p2-review.md`, "paper" = the unrefereed preprint, "Ext" = external Lean (read at `Relay.Boots`,
`Fare.pull`, the head of `ContourTraversal` and file headers only; nothing copied).

## 0. Verdict in short

1. **I found no step that needs `omega(log n)` space.** The potential in section 3 satisfies the call
   inequality for every call type, *given* the record bounds of section 2. Those bounds are P for
   descriptors, list positions, equality tests and visits, S for arithmetic and for the two tours.
2. **One thing in the plan is broken as written.** With `recWithState` used as intended (frame on the
   stack, state shared), a visit to an endpoint `y` cannot evaluate a test that depends on the parameters
   of a frame further up the stack: the body does not see waiting frames. The test "is `y` in the slice
   and does this wrap fit" is of that kind and is unavoidable (section 4.4). Fix: let the body read the
   waiting frames (section 7). This is a corollary of `recWithState` (P on paper), not a new machine.
3. With readable waiting frames, parameters `M, stage, u, a, t, roles, suffixes, clock, environment` need
   **no storage and no potential**: they are a pure fold over the stack. The amortization asked for in Rev
   section 6 disappears. It is also possible without reading the stack (section 3.4, P), but then item 2 bites.
4. Three definitions must change before M7: the **clamp** (section 5), a **saturation field for the second
   signal** in `RowFunction` (missing today), and **ports** separated from values (section 8).
5. Est 2.9 leaves open whether a machine needs the gate `p > 0`. **It does not** (section 3.5), if the stage-0
   base is clamped when it is read.
6. Weakest: (i) the tours (artificial predecessor states, total semantics), (ii) the incoming rank with its
   score word, (iii) turning `QueryProg` schedules into programs with a record bound.

## 1. The recursive calls

Notation. `M` budget; `d = d_i = 2^(n-1-i)` slack of group `i`, `n = floor(log2 M)+1`, so `1 <= d <= M`.
`s = M - m` is the depth of a child budget. `S_0` denotes the number of strata (renamed from Rev; `S` is used
for prefixes). `t` is the *usage exponent* of a task, `c` a *clock* (digit place). Everything is for a fixed `sigma` at the top.

**Fact 1.1 (budgets). P.** In group `i` every included difference `Z_m - Z_{m-1}` has `d_i <= s <= 2 d_i`.
*Proof.* `m <= m_i(k) = M - max(d_i, cut k)` gives `s >= d_i`. For `i > 0`, `m > m_{i-1}(k) = M - max(2 d_i, cut k)`.
If `cut k >= 2d_i` the two ends agree or the range is empty; otherwise `s < 2d_i`. For `i = 0`, `s <= M-1 < 2 d_0`.
The term `Z_{m-1}` has depth `s+1 <= 2 d_i`. With `s >= cut k = 1 + 4|k-a|`, `|k-a| < d_i/2`. QED

**Fact 1.2 (descriptor). P.** One immediate path of group `i` is a tuple `D` = (formula term, sign, `s`, `k-a`,
copy symbols `(i,j)` if any, walk word, wraps, at most two child ports). The word has `2 lambda s <= 4 lambda d`
steps (`conditionalWalk` takes `walk^(2t)`, M). At `J = 3` one step is at most 6 bits for the move (`(J+1)H^2 = 64`, M),
1 for its direction, 1 for laziness, 1 for the wrap. So `|D| <= 40 lambda d + O(log d) + O(1) = O(d)`.

**Fact 1.3 (position). P.** A list position of group `i` is an ordinal below `compatibleCapacity = (K+1) 2^(64 d_i)` (M):
`64 d_i + O(1)` bits. At the last group it is `O(1)` bits.

Call types. "Level" is `(M, d, stratum)`; section 3 turns it into a number. `G` = the shared facilities.

| # | Call (caller -> callee) | Caller keeps while waiting | Bits kept | Budget, slack of callee |
|---|---|---|---|---|
| 1 | value of row entry at port `p` -> final row entry, rank, `1/c(w)` operands | arithmetic path, `p` | `O(1)+b(c-c')` | same, `d=1`, lower stratum |
| 2 | exists(port): class test `A`, `A_I` -> entry and rank digits at clock `O(1)` | `p`, phase | `O(1)` | same, 1, lower stratum |
| 3 | list entry / default at group `i`, clock `c` -> resolve, thresholds, uncompressed entry | ordinal or `D`, path | `O(d)+b(c-c')` | same, `d`, lower stratum |
| 4 | resolve ordinal -> presence flags and size tests for each candidate | loop index, count | `O(d)` | same, `d`, lower |
| 5 | thresholds `u`, `z'` (ranks over `2^{O(d)}` candidates) -> candidate digits, flags | 2 indices, count, best, comparator state, offset | `O(d)+b(c-c')` | same, `d`, lower |
| 6 | uncompressed entry = old entry + sum over matching `D` -> old entry; path digits; equality | tree path, candidate | `O(d)+b(c-c')` | same, `d`, lower, or group `i-1` |
| 7 | old entry, old default, old exists, old motion -> group `i-1` | ordinal | `O(d)` (the ordinal has `128 d + O(1)` bits) | same `M`, slack `2d` |
| 8 | representative flag (first valid with this endpoint, no old position equal) -> equality | 2 indices, flags | `O(d)` | same, `d`, lower |
| 9 | equality of endpoints of two candidates -> 64 visits | two candidates, phase (64), bit | `O(d)+7` | same, `d`, lower |
| 10 | outer validity of `D` -> constituent existence, one visit with a slice/wrap action | `D`, phase | `O(d)` | same, `d`, lower |
| 11 | path digit (direct line) -> child value | `D`, arithmetic path | `O(d)+b(c-c')` | `M' <= M-d`, 1 |
| 12 | path digit (product) -> left value; forward move; right value at `z`; inverse move | `D`, inverse port, path | `O(d)+b(c-c')` | `M' <= M-d`, 1 |
| 13 | path digit (copy line) -> detector digits for `r_i(x)`, child value | `D`, path | same | `M' <= M-d`, 1 |
| 14 | visit of `D` -> forward move of left factor; visit of child; inverse move | `D`, inverse port, phase, action tag (9 bits) | `O(d)` | `M' <= M-d`, 1 |
| 15 | visit of a list position -> resolve, then visit of old position (slack `2d`) or of `D` | ordinal, phase, action tag | `O(d)` | `2d`, or same |
| 16 | narrow value at port `p` -> forward move; own gate digit at `y`; detectors at `M-1`; inverse move | inverse port (`<= K_c`), path | `O(1)+b(c-c')` | same lower stratum, or `M-1` |
| 17 | preparation as second signal: lines of one scale `a` on slice `X_u, Y_t` -> child at `(u,a,t)`, phase prep | `D`, path | as 11 | `M' <= M-d`, 1 |
| 18 | forward / inverse paired move -> **cap tour** | tour state | section 4.2 | same, 1, lower |
| 19 | own incoming gate digit -> **score tour** | tour state, count `<= K_c` | section 4.3 | same, 1, lower |
| 20 | tour -> step query (test, digit, lower paired move) | chain of records, incidence | `A0 (w-w') + b(c-c')` | level of the step |
| 21 | vector value -> balanced sum of path digits | tree path, `D` (one-vertex slice) | `O(d)+b(c-c')` | `M' <= M-d`, 1, or prefix `2d` |
| 22 | detector trial `rk_J {score(x,y)}` -> score tour of the score task in the walked environment | `D`, path | as 11 | `M' <= M-d`, 1 |
| 23 | reward term -> `r_i(x)`, `W(x)`; or forward move, `W(z)`, inverse | `D`, inverse port, path | as 12 | `M' <= M-d`, 1 |
| 24 | top: `sigma` loop and the reward digit at clock `O(1)` | nothing recursive | `G` | `M_top`, 1 |

The table is meant to be complete for Est 1.5. I checked each row of the Est table of lines, the second channel,
the multiplier, the incoming gate and both vector kinds against it. Left factors are always corrections (capped); right
factors are bins or vectors and are only entered by terminal motion or visit. So no dense bin is ever traversed
backwards on its own. P (by inspection of Est 1.5).

**What is never stored.** An endpoint, a midpoint, a value with `Omega(M)` digits (exceptions: the early reciprocal
word and the score word, both paid by the clock), a threshold, a default, a parameter.

## 2. Frames: remarks on the entries of the table

- **Two listed candidates per position suffice. P.** Off-list positions equal `(z,0)`. If the `n`-th largest size over the
  retained set exceeds `z`, the `n` positions reaching it are listed; so `max z (kth over listed) = max z (kth over all)`,
  and `threshold`, `newDefault`, `firstRank` (all of the form `max z ...`, M) are computed from listed candidates
  and `z` alone. No explicit default copies are needed.
- **Off-list positions produce nothing. P.** The row function at `(z,0)` is 0: if `z <= e` by `entry_zero`; if `z > e > 3g`, then
  `firstRank >= z > g`, so `gate_zero`. So final ports are listed positions only.
- **The list is not canonical.** Main's `candidates` uses the exact comparison `u < size`, which no finite digit
  computation decides. Any set between `{2u < size}` and `{u < size}` represents the same row: `update_eq_default_of_size_le`
  (docstring statement: small entries become default), `card_candidates_lt` (**M**). Use a buffered test at
  error `rho/16`, which needs `O(d)` digits because `u >= rho_d = eta 2^{-10 d}` (M, `dyadicFloor`). The test is at a
  *fixed* clock, so list and ports do not depend on the surrounding clock. **P** given the stream bounds.
- **Holes.** Position lookups return an optional candidate; a hole has value 0 and no motion.
- **Positions with equal old endpoint** cannot occur: old positions are pairwise distinct by induction; new ones are
  representatives. **P**, with exact equality. (The paper's fingerprint collisions do not arise here.)

## 3. The potential

### 3.1 Level and potential

    w(M, d, s0) := K1 (1+M) - (K0 + s0) d        0 <= s0 <= S0,  1 <= d <= max 1 M
    Phi(w, c)   := A w + D c
    need(frame) := E(a) + Phi(w, c)              E(a) = O(log n): covers body budget and control length

with `K0 > S0 + 1`, `K1 > 2(K0 + S0 + 1)`. All constants depend only on the constants record. The stratum `s0` increases
going *down* (so `w` decreases). Entry to a task is `d = 1`, `s0 = 0`. Form as in the paper (Section 11, allowance).

**Lemma 3.1 (drops). P.** (a) same group, `s0' > s0`: `w - w' = (s0'-s0) d >= d`.
(b) previous prefix `(M,d,s0) -> (M,2d,s0')`: `w - w' = (K0 + 2 s0' - s0) d >= (K0 - S0) d > d`.
(c) child `(M,d,s0) -> (M',1,s0')`, `M' <= M-d`: `w - w' = K1 (M-M') - (K0+s0) d + (K0+s0') >= (K1-K0-S0) d > d`.
(d) multiplier at `M-1` from `d=1`: case (c). (e) `w >= K1 > 0` always, since `d <= max 1 M` and `K1 > K0 + S0`.
So every call has `Delta w >= d >= 1`. Direct substitution.

**Lemma 3.2 (one call). P.** Suppose a waiting frame has `|saved| <= alpha d + beta (c - c')` and `c' - c <= gamma d`
(`c, c'` clocks of caller and callee). If `D >= beta` and `A >= alpha + 1 + (D - beta) gamma`, then
`|saved| + 1 + need(child) <= need(parent)`.
*Proof.* `Phi(w,c) - Phi(w',c') = A Dw + D(c-c') = A Dw + beta(c-c') + (D-beta)(c-c') >= (A - (D-beta) gamma) d + beta (c-c')
>= (alpha+1) d + beta (c-c') >= |saved| + 1`. QED Structural calls (tests) have `c' = 0` and keep at most `alpha d + beta c`: same
lemma. A structural test then asks digits at clock `<= gamma d`: same lemma with `c = 0`.

**Lemma 3.3 (clocks). P.** `Psi = c + gamma w` does not increase along calls, since `c'-c <= gamma d <= gamma (w-w')`. So every
clock is `<= c_top + gamma w_top = O(M_top)`.

**Lemma 3.4 (resumption). P.** A resumed frame has the same `(w, c)`, hence the same `need`. (The second clause of `hspace`.)

**Initial need. P.** `M_top = O(log n)` (Est 1.6), `c_top = O(1)`: `need = E + A K1 (1+M_top) + O(1) = O(log n)`.
The constants are of the size `lambda * K0 * K1 * 64`; they must stay symbolic in Lean.

**Encoding. P.** A frame is a constant-depth nesting of `encPair`, so it costs at most a fixed factor on `alpha`, once per frame; the
stack list costs a factor 2 (`length_encList_le`, M). No factor compounds with depth.

**Depth. P.** `d = 1` levels nest `Theta(M)` deep with `O(1)` bits each; a budget step of size `d` costs the prefix chain
`1 + 2 + ... + d <= 2d`. This is what (b) and (c) encode.

### 3.2 The inequality per call type

| # | Delta w | `alpha, beta, gamma` from | Status |
|---|---|---|---|
| 1, 13 (recipes) | (a) or (c) | arithmetic, constant number of stages | S (section 6) |
| 2, 4, 8 | (a) | loop indices, 1.2, 1.3; `beta = 0` | **P** |
| 3 | (a) | 1.3 | **P** structural part, S digits |
| 5 | (a) | indices **P**; comparator path: state of `<= 25` values, offset `c+h-c'` in binary | S |
| 6 | (a), (b) | balanced average tree of depth `O(d)`, `gamma = O(1)` per tree level, so `O(d)` | S |
| 7 | (b) | 1.3: `128 d + O(1)` | **P** |
| 9 | (a) | 1.2, 1.3, `card_vertexLocalFrame = 2^7` (M) | **P** |
| 10 | (a) | 1.2 | **P** given 4.4 |
| 11, 17 | (c) | 1.2 | **P** structural, S digits |
| 12, 23 | (c), three calls in sequence (only one waiting at a time) | 1.2, port `<= K_c` | **P** structural, S digits |
| 14 | (c) | 1.2; inverse port; action tag is a constant | **P** |
| 15 | (b) or (a) | 1.3 | **P** |
| 16 | (a), (d) | port, path | **P** structural, S digits |
| 18 | (a) | constant: counts `<= K_c + 1`, incidence | S |
| 19 | (a) | count `<= K_c`, incidence; the score word is in the tour state | S |
| 20 | chain, Lemma 3.5 | | **P** from the chain invariant |
| 21, 22 | (a)-(c) | as 6, 11, 19 | S |

**Lemma 3.5 (chain in a tour). P.** A tour state is a chain of records `r_1, ..., r_q` with levels `w = w_0 > w_1 > ... > w_q` and
clocks `c_0, ..., c_q`, such that each record is legal: `|r_i| <= alpha d_i + beta (c_{i-1} - c_i)`, `c_i - c_{i-1} <= gamma d_i`,
`w_{i-1} - w_i >= d_i` (`d_i` the slack at which record `i` was created). A query from the top record goes to
`(w', c')` with the same relations. Then the total length kept is at most `alpha (w - w') + beta (c - c')`, and Lemma 3.2 with `alpha d` replaced
by `alpha (w-w')` gives the inequality. Extra copies of the top record multiply `alpha, beta` by a constant. *Legality is a pure
check on the chain* (Section 4.2), so the bound holds for artificial states too, **which is the whole point**.

**Same-budget work** is covered by strata. A valid order from top to bottom, with each call going strictly down:
narrow values and capped moves; cap tour; score tour; score and pre-incoming values; class tests `A`, `A_I`; final rank and entries
(= list entries of the last group); then inside group `i`: list entries and default, list motion and visit; resolve; thresholds and buffered tests; uncompressed
entries; representative flags; equality; outer-valid visits; outer validity; intrinsic visits, path digits, constituent existence; and from there only
(b) or (c). Two points need care, both satisfied: the visit inside *outer validity* is the intrinsic one (no validity test), and the
cap program tests class `A` only, never the gate or the cap. About 20 strata. **P** that the order is acyclic for the calls of
section 1 (by inspection); **B** that nothing was forgotten.

### 3.3 Parameters by replay (recommended)

Let the body see the waiting frames. Every parameter of the frame in control is a pure fold from the top:
`params (f :: rest) = child (params rest) (choice f)`. The fold uses `s, k-a`, term, copy symbols, word, wraps, role permutation
from the stored descriptors; it makes no calls; its accumulator (tuple, clock, environment `J x (4x2)` over `ZMod P`) is `O(log n)`
bits. So the drop of `a` to `l`, the reset `u -> l`, the choice `t' = max(a,k)`, and a fresh suffix cost nothing. **P** given 7.2.
The order "parent first" is needed for the fold; the stack is innermost first, so fold from the right, or reverse in `O(log n)` scratch.

### 3.4 Parameters threaded in the shared state (alternative, for the record)

Without replay each call must invert its parameter change. Extra frame bits and extra potential
`Q = c_a a + c_t t + c_u u + c_l stage + c_s (|suf_s| + |suf_t|)`, added to `need`:
- line at scale `k`: `a' = k`, `t' = max(a,k)`, `|k-a| < d/2`: store `k-a`; `a` grows by `<= d/2`, paid by `A Dw`.
  `t' <= t + d/2` because `a <= t`; store `t - t'` in `O(log(|t-t'|+2)) <= c_t (t - t') + O(d)`.
- `a -> l` (left factor, narrow): store `a - l` in binary; `c_a (a-l)` is released. Stage is at most `a + pad`, so `a - l >= -pad`.
- `u -> l`: `stage <= u`, so `u - l >= 0` is released. `u` never increases.
- fresh source or terminal suffix: the old suffix is stored literally; `c_s |suffix|` is released.
- copy line: stage drops by one, both suffixes grow by one symbol: `c_l >= 2 c_s + O(1)`.
- environment: each generator-with-wrap is a bijection of the environment (Lemma 4.1) and is undone from the stored word.
All inequalities **P** by the displayed differences; initial `Q = O(log n)` because `a,u,t <= roof = O(log n)`, `stage, |suffix| <= L = O(log n)`.
This settles that Rev's amortization is possible. It does not solve 4.4.

### 3.5 The gate is not needed for space. P (given the constants)

`a, u, t <= roof = O(log n)` comes from readiness, and replay stores none of them. The only place where a rate enters a *range* is the stage-0 base
`C_0/b_a = 2^{4a} C_0`, whose normalizing shift `4a` is not `O(d)` at `d = 1`. It is an exact public rational read through base ports, so
clamp it when read (`min(2^{4a} C_0, R_0)`, pure). With the gate on, `4a < M/8 <= d_0/4` and the clamp at group 0 already covers it. All other shifts by a
rate are *right* shifts (`16^(l-a)` in the copy share, `a > l`): they only lower the operand clock. `car = 2^h`, `|h| <= 2d`. `16^pad` is a constant.
So keep the gate only as a convenience (it makes closed tasks trivial).

## 4. Shared state and motions

State: `sigma_top` (read only), cursor (a base vertex and its copy symbols), catalytic memory `VertexCatState` (`O(log n)` bits, M `vertexCatBits_le`).
With replay nothing else. `val` in `recWithState` returns the state, so moves are ordinary calls: **restoration is not required by the calculus**.

| Move | Computable | Inverse | Space | Status |
|---|---|---|---|---|
| base edge, forward / backward | `PairedPorts` of the time layer family, logspace | paired port | scratch | **M** (`exists_pairedTimeLayerFamily_of_mem_BPL`) |
| copy projection `x_i -> x` | pop a symbol, stored in the frame (`O(1)`) | push | `O(1)` | P |
| capped correction `x -> z` | cap tour | cap tour, `O(1)` token | 4.2 | S |
| terminal motion `x -> y` through dense entries | chain of records, last call delegated | none on its own; only visits (retained chain) or tours | 3.5 | S |
| visit `x -> y -> x` with a pure action | calls 14, 15 | by retained records | `O(d)` per frame | **P** given the moves |
| environment change by word and wraps | pure | pure | 0 (replay) | **P** (4.1) |
| catalytic memory | changed only by the leaf action of an equality test; restored after 64 visits | | shared | **M** (`runExcursions_vertexEqProc`) |

### 4.1 Walk variants. **P**

**Lemma.** For a channel `A = (A_0, F)`, side `L <= P`, identifier `y` with `w = (A.eval y)` in `[0,L)^4`, and one affine generator `(g, v)` (transvection
`1 + E_ab`, its inverse, or translation `+- e_a`): the map of the slice used by `componentMove` through `sliceEquiv` is the restriction of
`T_eps : (A_0, F) |-> (g A_0 + v + L eps e_a, g F)` for the unique `eps` in `{-1,0,1}` with `0 <= (g w + v)_a + L eps < L` over the integers.
*Proof.* `sliceEquiv` sends `A` to `(F, w mod L)`; the move sends it to `(gF, gw+v mod L)`; only coordinate `a` changes, and it lies in `(-L, 2L)`, so its
representative is `(gw+v)_a + L eps`. The inverse of `sliceEquiv` recovers `A_0' = w' - y gF = g(A_0 + yF) + v + L eps e_a - y gF`. `T_eps` does not mention `y`
and is a bijection of all channels (frames go to frames since `g` is invertible). QED
For `L = P` different `eps` give the same map; the integer test still selects exactly one, so nothing is counted twice; for spectators fix `eps = 0` (no box test: the slice is full).
For a word, apply step by step; a tuple of wraps is *valid* for `(x,y)` if every intermediate box test holds (including the initial one). Hence

    conditionalWalk ... F sigma x y = average over words of ( sum over wrap tuples valid at (x,y,sigma) of F (T_{word,eps} sigma) x y ).

The wrap tuple is **guessed in the descriptor**, so the child's environment is independent of `x, y`. This is what makes backward motion possible. The equality
needs a Lean proof (about 200-400 lines); it is not on main. Tests on the source role are pure at `x`. Tests on the terminal role need `y`: section 4.4.

### 4.2 Cap tour (paired moves of corrections)

Program of a correction task: a state is (cursor, chain of records). Canonical start `(x, p)`, `p` a final position (`O(1)` values). Steps:
(1) at the start: test source membership and class `A`, failing otherwise; (2) replace the top record by a resolved one (one restoring query);
(3) paired lower move with token; (4) push the record of the terminal child; (5) base edge; (6) at the terminal vertex, pop records one at a time,
each with a pure label completion; (7) success state `(y, done)`. Deterministic, at most one query per step.

Traversal of the tree at a success state as in Cook-McKenzie: at each node the incidences are the successor and the candidate predecessors.
- **Candidates are macro steps. P.** A candidate predecessor replaces, pushes or pops *one whole record*. Its index has `O(d_i)` bits, where `d_i` is the slack
  of that record, and it is tested by a query from that record, so the index is within the factor-2 copies of Lemma 3.5. Inside the subtree of a candidate the index is *not* stored: it is recovered from
  the state when the traversal returns (the predecessor state *is* the candidate). Ext does the same (unbounded incidence alphabets, comment in `ContourTraversal`). This avoids the paper's bit-by-bit edits.
- **Guard.** A state is legal if its records are legal in the sense of Lemma 3.5 and describe permitted child tasks. Pure, by replay. Illegal candidates are not edges.
- **Artificial states.** A legal state need not occur in any designated run. Queries from it must terminate and return a defined value: they do, because all our semantics are total functions of (task, vertex, port) with zero/none for
  holes, unready tasks and wrong vertices (section 8). `Reach` must contain them.
- **Termination. P.** Only the tree component of a success state is traversed. In a partial functional graph the component of a sink is a finite tree; the rotation-and-flip cycle on its incidences is finite.
  Cycles elsewhere in the artificial part are never entered. Each single step is a query at lower `w`.
- **Counting. P.** Canonical starts in the component of `(y, done)` are exactly the valid class entries `(x, p)` ending at `y`. Count at most `K_c + 1` marks with a constant counter.
  More than `K_c`: not a move. Discarding is harmless: every class entry has auxiliary score 1, so the gate of `y` is closed (margins: `aux_full_near_Q_rho`, `aux_full_near_prep_rho`,
  `incomingGate_eq_zero`, M). Class: approximate entry `> 3 theta/8` and approximate rank `< theta/200`, errors `<= theta/10000`. It contains all main and preparation support (entry `> theta/2`, rank `< theta/300`, M), and its members have entry `> theta/4`, rank `< theta/100`, so score 1 (`polynomialAuxCutoff4_eq_one`, M). **P**
- **Inverse. P.** The inverse port is the rank of the mark counted from the success state; the inverse move walks that many marks and reads `(x,p)` from the state.

Status: traversal of an abstract functional graph **P**; that *our* programs can be put in this form with one query per step **S**. The candidate set of step (6): un-popping a record at `y` guesses a full
record of `O(d)` bits; the resulting state is legal or rejected. Exponential time, no extra space.

### 4.3 Score tour (incoming gate, detector trial)

The exact value needed is `kthLargest K_c` of scores over *all* retained `x'`, an unbounded index set, with exact digits. As in the paper: at clock `c`, quantize `q(x') = clip floor(2^c score^{[c+h]})`, program state
includes the partial sum of the score digits from the least significant place, then the full word while moving; success state `(y, q)`; loop `q` from `2^c` down to 0 with saturated count; result `N_c` has error `< 2`, and
`N_c - 2 N_{c-1}` is a digit.
- **Why not `q` as a parameter. P.** With `q` fixed outside, a frame would keep `c` bits over a digit query at clock about `c`: `beta(c-c') = O(1)`, so Lemma 3.2 fails at `d = 1`, and `Theta(M)` such frames would give `M^2`. The word must be *part of the state that is given up* when the traversal goes back to the digits.
- **Record at a digit query at place `j`: `O(1 + (c+h-j))`. P**: the signed partial sum over places above `j` in units `2^{-c-h}` is below `13 * 2^{c+h-j}`. The record during the motion is `c + O(1)` bits, with structural queries at clock 0: pays `beta c`. **P** from Lemma 3.5.
- Un-assembling guesses one digit (13 values) per step and checks it by a fresh query. Un-clipping guesses a word of `O(c)` bits in a pure step. Fine by the remark on indices.
- Coverage: class `A_I`: approximate entry `> theta/10`, approximate rank `< theta/40`, errors `<= theta/10000`. A positive auxiliary score has entry `> theta/8`, rank `< theta/50` (M), so it is in `A_I`; `K` members would force the rank above `theta/10 - theta/10000`, so there are fewer than `K`. **P**. (Same thresholds as the paper.)
- This is the most delicate program of the whole construction. **S**.

I looked for a replacement (fixed-precision gate, layer-cake counts, bit search with a threshold parameter). Each either loses exactness (the gate must be accurate to `2^{-p}`) or stores the threshold over a late digit query. None works.

### 4.4 Actions at an endpoint that belong to a caller: the broken point

A visit by owner `O` with descriptor `D` passes through child frames and reaches `y` at a leaf. Two kinds of action happen there.
1. *Equality phase*: `vertexEqProc.step p id(y)`. Needs the phase, the bit and the padded identifier of `y`. The identifier of `y` seen from the leaf with the leaf's terminal suffix equals the one seen from the owner with the owner's suffix, because a copy line
   moves the symbol from the vertex to the suffix (`identifier_cons`, M). So no ancestor data: fine with plain `recWithState`. **P**.
2. *Slice and wrap tests* of `D` on the terminal role: needs the **owner's** environment, rate `a` and word. The leaf's environment is the image of the owner's under all words in between. The frames in between hold them; the body cannot see them.

Attempts to avoid 2, all failing: return the identifier (`O(log n)` bits over the inverse moves, which are themselves recursive); bit-by-bit transfer (the test is not finite-state with `O(d)` memory); a second environment register (nested owners would have to save it);
a catalytic copy of `id(y)` (the linear part `A v(y)` transfers, the box threshold does not, at `O(1)` local bits); testing at the child's usage mask (covers only the last step of the word). I did not prove impossibility, so "broken" refers to the plan's formulation, not to the estimator.
**Fix:** readable waiting frames (7.2). Then the leaf replays to the owner (the nearest frame marked as owner of the action) and evaluates the test in scratch. `O(log n)` scratch, nothing stored. **P** given 7.2.

### 4.5 Remaining moves asked for

- *Midpoints.* `x -> z` by the cap tour; the frame keeps the token; the right child's task mentions `z` only through the cursor (its source suffix and rate are the public ones). **P**. The midpoint role is a spectator of the owner's walk (full side `P`): no test at `z` except the children's own masks. **P** from `pairSide` (M).
- *Product endpoints.* Delegation to the right child is the last call; afterwards only label completion. For a visit the token is kept and the inverse tour runs after the right child has returned. **P**.
- *Merging.* Calls 8, 9; candidates across lines, scales, words, budgets and the old list are compared by padded identifier. **P**, `64 * 2^{O(d)}` visits.
- *Midpoint and replay.* In a tour frame the fold of 3.3 runs over the chain inside the frame (a tag says whether the current state or the candidate is the active copy), so the waiting tour frame determines the callee's task.
- *Walk reversal.* Not needed as a separate operation: the backward traversal uses the *same* effective environment, because it is computed from the (guessed) descriptor (4.1). What must be reversible is only the cursor motion. **P**.
- *Own gate at same budget.* `x'` ranges over `X_u`; the score of `x'` reads the same task tuple at cursor `x'`. No new environment. **P**.

## 5. The range clamp (X3)

**Why it is needed. P.** At `d = 1` an unclamped entry can have an integer part of `Theta(M)` bits (coarse lines at `s` near `M` enter at group 0 with `car` up to `2^M` and survive as large entries). Normalizing by `2^{Theta(M)}` makes the operand clock
overshoot `Theta(M)` in a frame with slack 1; `gamma d` fails and the total is `M^2`. The second signal needs it too: its partial sums reach `Theta(M)`, i.e. `log M` bits per `d = 1` frame.

**Constants. P.** With `V = R_0^4` bounding values, `||Delta_i||_sup <= 12 D_0^2 (d_i+1)(2 d_i) * 16 * 2^{2 d_i} K V^2 <= 2^{D d_i}` (terms at one endpoint: at most 3 formula terms, `D_0^2` symbol pairs, two budgets per difference and a factor 2 for the
second signal; `d+1` scales, `2d` budgets; `car <= 16 * 2^{|h|}`, `|h| < 2d`; a product sums at most `K` midpoints; a walk is an average). `tail_i := sum_{j>i} ||Delta_j|| <= 2 * 2^{D d_i / 2}` (dyadic, `D >= 2`). `R_i := 2^{B d_i}`,
`B >= D + 2 + log2 L` gives `R_i >= L + tail_i`. The base term of 3.5 belongs to the initial state.

**Definition.** For `R >= 0`: `clampState R (z, T) := (min R z, fun y nu => max (-R) (min R (T y nu)))`.
`iterateC` is `iterate` with `clampState (R i)` after the `i`-th `advance`.

**Lemma 5.1 (clamp invariance). P.** Let `G > 0`, `L >= 3G`, `0 <= rho_i`, positive capacities `n_i, K`, `Delta_i : iota -> Fin 2 -> R` with `|Delta_i y nu| <= delta_i`,
`tail_i = sum_{i < j < m} delta_j`, `R_i >= L + tail_i`. Let both iterations start from states with `0 <= z` and the same `z < G`, coordinates equal or of the same sign and both of absolute value `>= L + tail_{-1}`. Let `H` be a `RowFunction H e g eta0 T R0 Lip` with
`g <= G`, `T <= L`, and additionally

    saturates₂ : (L <= v ∧ L <= v') ∨ (v <= -L ∧ v' <= -L)  →  H x v q = H x v' q .

Then after `m` groups, for every `y`,
`H (T y 0) (T y 1) (firstRank s K z T) = H (T^C y 0) (T^C y 1) (firstRank s K z^C T^C)`.

*Proof.* Invariant after group `i`: **(A)** `z, z^C >= G`, or **(B)** `z = z^C < G` and each coordinate is equal in the two states or has the same sign and both absolute values `>= L + tail_i`.
(A) is kept: `z' >= u >= z` (`le_newDefault`), and `min R_i z' >= G`.
(B): after adding `Delta`, coordinates are equal or same sign and `>= L + tail_i` in absolute value (`tail_{i-1} = tail_i + delta_i`). So `min(size, L)` agrees everywhere, hence `min(kthLargest n size, L)` agrees (`kthLargest_min`, M), hence `min(u, L)` agrees (`z, rho` are common).
If it is `>= G`, both `u >= G`, both new defaults are `>= G`: (A) after the clamp, as `R_i >= L >= G`. Otherwise `u = u^C < G`, `3u < 3G <= L`. `min(L, max(0, first coordinate))` agrees, so `min(kthLargest_K, L)` agrees (zero padding makes negative entries irrelevant), so `min(max z (kth_K), 3u)` and the new default agree, and it is `< 3G <= R_i`, so the clamp does not change it. If it is `>= G`: (A). Otherwise (B): at `y` with both coordinates equal, `update` agrees;
at `y` with a differing coordinate the size is `>= L > 3u` in both, so `update` is the identity there (`update_eq_self_of_three_mul_le`, M) and the coordinates keep their relation. Clamping one side to `R_i >= L + tail_i` keeps the relation.
End: in (A) both first ranks are `>= G >= g`: both outputs 0. In (B) `min(L, firstRank)` agrees; if `>= g` both are 0 (`g <= L`), else equal. First coordinates are equal, or both `>= L >= T` (`saturates`), or both `<= -L < e` (`entry_zero`). Second: equal, or `saturates₂`. QED

Simpler than the paper's version (no factors 10). The two hypotheses that main's structure does not give: `saturates₂` (true for `c(w/zeta)`, which is constant for `w >= zeta` and for `w <= zeta/2`; for one-signal functions trivial), and the sup bounds `delta_i`.
**Consequence. P.** `est^C = est` *exactly*, by strong induction on `M`: equal children give equal increments. So accuracy transfers with no new estimate. Put the clamp **into the definition** (R2 in section 8) and use Lemma 5.1 once to connect to the unclamped `iterate` in the compression theorem.
**Vectors. P.** Same for a clipped running sum: clamped and unclamped prefix agree or lie on the same side beyond `1 + tail`; the final clip to `[0,1]` gives equality.
Adversarial check: the lemma compares calculations with *identical* increments and the *same set `s`*. It would fail if the clamp were applied before ranks, or if increments were computed from a clamped *state* (they are not).

## 6. Digit streams

A child value is an exact real in a known range `2^{O(d)}` (constants at `d = 1`), given by digits in `{-6..6}`. A frame asks one digit at a time; the path to the needed digit is stored and all addresses are regenerated. Recomputation pattern: nothing is cached, a digit request re-runs the callee from scratch.

| Operation | Record above an operand digit at place `j` | Where on main | Status |
|---|---|---|---|
| max/min/abs/average, clip | comparator state (constant) and offset `c+h-j` in binary | `cmpPrefixProg`, `maxResProg`, `pairAvgResProg` | M semantics; record **P** by reading the schedule |
| rank over `2^{O(d)}` items | two indices, count, best, comparator state, offset: `O(d) + log(c-j)` | `zeroPaddedRankFoldProg` | same |
| sum of `2^r` terms | tree path `r`, `O(1)` per node; overshoot `O(1)` per level | `balancedAvgDigitProg` | same |
| product | `i, j` indices and an accumulator of `4 + margin(k)` bits; both places satisfy `c - max(i,j) >= Omega(min(i,j)) - O(1)` | `mulResProg` (bands) | record S; **index `idxI` runs from 0, so it must be stored as an offset** |
| reciprocal on `[1/4,1]` | early word of `<= c/2 + O(1)` bits kept only over places `<= c/2` | `recipChild`, `intPrefixProg` | S: the word must be recomputed per request, as main does (no sharing between the two virtual streams) |
| polynomial switches, products of cutoffs | fixed compositions | `polynomialTransition4Schedule` etc. | S |
| shift by `v`, `|v| = O(d)` | offset | `shiftClipResProg` | S |

Problem for M5: a `QueryProg` continuation is an arbitrary host function. The bounds above are visible only by reading each program. `StreamSchedule` records only lookahead. `AllowanceBound` (M) is the right inequality but attached to nothing. **What is needed:** a defunctionalized version:
a state type with an encoding, a pure `next : state x answer -> request + result`, and a field `length (state) <= alpha d + beta (c - j)` at each request. The semantics can then be proved by relating to the existing `QueryProg` (one simulation lemma per schedule). Estimated 60% reuse of the 4k lines. **B**.

Adversarial points, all fine: (i) validity and equality tests are at a fixed clock `O(d)`, so a list does not change with `c` (needed for `N_c - 2 N_{c-1}`: the real number must be fixed). (ii) Real equality is never decided; only buffered thresholds with a gap. (iii) The *gate values* and `1/c` are exact streams, no threshold. (iv) The final decision needs a buffered comparison with gap `1/8` at clock `O(1)`.
(v) Overshoot per group: fixed number of stages, each `O(d)` or `O(1)`; chain sum `O(M)` by Lemma 3.3. (vi) Exact bits with carries would cost `log M` per `d=1` frame (`M log M`), so redundant digits are not a convenience.
(vii) Storing the value with a fixed number `O(d)` of digits is not accurate enough (`p ~ M`). P (as in plan section 5).

## 7. The calculus

### 7.1 Termination. P

`recWith` wants a numeric rank per configuration. `rank := w * N + (remaining steps of the loop in the frame)`, `N` larger than the number of frame contents of length `O(log n)`, works for loops with counters. For tours "remaining steps" is the distance along the contour to the sentinel, defined for states in a success component. All ranks may be noncomputable, so no time bound is needed.

### 7.2 What must be generalized

**`recWithState` as stated suffices in the literal sense, but not as intended** (4.4). Let the body read the waiting frames and replace `val, rank, need, Reach` by a big-step derivation. Proposed statement:

```lean
/-- `Runs body T a l c n r`: from control `c` above the waiting frames `l`, the recursion returns `r`,
and `n` bounds the space, the waiting frames `l` not counted. -/
inductive Runs (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ) (a : α) :
    List φ → (φ × Option β) × σ → ℕ → β × σ → Prop
  | ret  : body (((c, l), s), a) = (.inr v, s') → Fits a l c s n → Runs body a l (c, s) n (v, s')
  | call : body (((c, l), s), a) = (.inl (saved, child), s') → Fits a l c s n →
      Runs body a (saved :: l) ((child, none), s') n₁ r₁ →
      Runs body a l ((saved, some r₁.1), r₁.2) n₂ r₂ →
      (encF saved).length + 1 + n₁ ≤ n → n₂ ≤ n → Runs body a l (c, s) n r₂

theorem recWithRuns (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body … T)
    (h : ∀ a, Runs body a [] (((init a).1, none), (init a).2) (B a) (f a)) :
    ComputableInSpace f encA (encPair encB encS) fun a => S a + B a + Nat.log2 (encA a).length
```
Here `cost l` is the sum of `|g| + 1` over `l`, and `Fits a l c s n` is `T (((c,l),s),a) ≤ n + cost l` together with `|encPair of c and s| ≤ n`. The waiting frames are read, not charged again.

**Derivation from `recWithState` (hand proof). P up to constants.** Frames `φ' := Option φ` (`some f` = fresh, `none` = resume marker), state `σ' := σ × List φ`. On a call push `saved`, save `none`, call `some child`. On `(none, some v)` pop the head `g` and run the body on `(g, some v)`.
`Reach'` = there is a derivation `Runs` with `cost l + n ≤ B a`. `val'` returns `(r.1, (r.2, l))`. Determinism of the body makes the result and the derivation tree unique; `rank'` = its height; `need' := E (B a) + 2 n` with `n` the least bound of a derivation. `hspace`: `0 + 1 + 2 n₁ ≤ 2 n` since `|saved| + 1 + n₁ ≤ n`. The state length
is at most `E (B a)` because the list costs `≤ 2 cost l ≤ 2 B a`. So `recWithState` needs *no change*; about 150-250 lines. Alternatively prove it from the loop in `Recursion.lean` directly, about 60 lines, as `step` already sees the registers.

Why `Runs` and not `val/rank/need/Reach`: for the estimator, `val` would have to be defined for every intermediate frame of about 24 programs, including loop states and tour states. With `Runs` one proves composition lemmas (sequence, loop, call) once, and a specification only at entries:
`Runs l (entry τ x p c) (E + Phi w c) (digit (est ...) , same state)` for **all** `l` whose replayed parameters are `τ`. Ext's `Boots` relation is the same idea. M3 ("phase programs") should produce `Runs` statements.

Also useful, not necessary: `Runs` variant in which a frame may be mutated in place between calls (the `saved` frame already does this).

### 7.3 What the shared-recursion branch already proves

`Program.Computes.inSpace` (M, branch): nested equality with pure `enter/leave` moves. Here `enter/leave` are themselves recursive calls and the leaf action may read ancestors, so it is a special case, not a lemma to be used. `runExcursions_eq_run` (M) is reused as is.

## 8. Definitions that should change, so that M7 and M4 share them

- **R1. Lines as data.** `lines` in Est section 6 returns closures `seq : ℕ → Ω → V → V → ℝ`. Make a line a record `(term, scale offset, symbols)` with a pure function `children : Task → Line → List Task` and one evaluation function. Accuracy and machine use the same data.
- **R2. Clamp in the definition** of the row state: `rowState i` by `iterateC`; a lemma (5.1) removes it. Add `saturates₂` to `RowFunction` (`RowFunction.lean:52`); all instances have it.
- **R3. Increments as finite sums over descriptors.** Define `Delta_i` as `sum_D weight D * [valid D at (x,y)] * term D (T_D sigma) x y`, prove it equal to the `conditionalWalk` expression (4.1). The environment action `T_D` must be a total function of the environment, no slice subtypes.
- **R4. Total semantics.** `est` is zero for unready tasks, `m = 0`, vertices outside the stage; ports out of range are holes. Vertices as natural identifiers, no `Fin` coercions in frames. Needed for artificial states.
- **R5. Ports separate from values.** `Ports (row) := (pos : Fin N → Option V) injective on somes, covering {x | value ≠ 0}`, and a fixed-precision test deciding membership. Values stay functions `V → V → ℝ`; ports never enter M4. Prove once: support ⊆ class ⊆ {I = 1} and capping is harmless.
- **R6. Row functions as syntax**: a small expression type evaluated (i) in `ℝ` for `RowFunction`, (ii) by streams. Otherwise every kind is proved twice.
- **R7. Task carries roles, suffixes; `child` on tasks is one function**, used in accuracy (rates, rank), in replay (3.3), and in the guard (4.2). `child` should be total and computable; `u, a, t, stage : ℕ`.
- **R8. `incomingGate` with `kthLargest` over all `x'` in `X_u`** as on main; unchanged. The retained set must be a predicate on identifiers decided in `O(log n)` scratch (it is: one affine evaluation mod `P`).
- **R9.** State the readiness bound `u, a, t <= roof` in the task predicate used by the machine (3.5), independent of the gate.

## 9. Verdict table and what to test first

| Item | Status |
|---|---|
| call list, descriptor and position sizes | **P** |
| potential, all drops, clock bound, initial need | **P** |
| call inequality, structural types | **P** (from the recorded sizes) |
| call inequality, numerical types | S: needs section 6 as programs |
| parameters: replay / threaded alternative | **P** / **P** |
| stratum order is acyclic | **P** by inspection, completeness B |
| gate not needed for space | **P** given the base clamp |
| walk variants equal `conditionalWalk` | **P** on paper, not in Lean |
| equality tests and merging | **P** given moves; catalytic part M |
| slice/wrap tests at a remote endpoint with plain `recWithState` | **broken as planned**; fixed by 7.2 |
| clamp lemma, including vectors | **P** on paper |
| `RowFunction` without `saturates₂` | **insufficient** for 5.1 |
| ports, off-list positions, list not canonical | **P** (given M) |
| cap tour, abstract; in our programs | **P**; S |
| score tour | S |
| constants of the classes `A`, `A_I` | **P** (from the M lemmas) |
| digit streams on machines | S / B |
| Lean size | see below |

**Weakest three points.**
1. *Our programs as deterministic one-query-per-step graphs with total semantics on artificial states* (4.2). The chain invariant must hold for all legal states; the specification must be proved for all of them. Failure mode: a step whose predecessor needs unbounded information not in the state, or a query whose value on illegal arguments is undefined.
2. *The score tour* (4.3): a word of `c` bits that exists only in some states of the program, plus a loop over `2^c` values held in the state. It is the only place where the clock pays for a structural path.
3. *Streams as record-bounded programs* (6): nothing on main has a record bound. If some schedule (reciprocal or product) does not fit `alpha d + beta (c - j)`, the fix is local, but 3 coefficients have to be uniform over the recipe class. I verified the bounds by reading the programs only.

**Smallest Lean experiments, in order.**
- *E1 (2-3 days, 400-600 lines): `recWithRuns` with readable frames*, and one client with an owner action: nested equality whose leaf action reads the nearest owner's frame (re-prove `nestedVertexEq_inSpace` as a check). Kill: the derivation above fails (I see no reason).
- *E2 (3-5 days): the tour.* Abstract: `step : State -> Option State` whose value is obtained by a *call*; candidate predecessors by a pure function `pred : State -> index -> State`, `index` of size bounded by the top record; theorem: `cap` forward and inverse moves as `Runs`, with state restored and need `<= need(step) + record + O(1)`. Test on a toy program with two nested tours. This tests weakest point 1 and is M6 itself. Kill: need grows by more than the record, or the specification of artificial states does not close.
- *E3: the clamp lemma 5.1* with `saturates₂` (150 lines, pure). Cheap, independent, do it immediately.
- *E4: one stream (product of two child streams) as a program with a record bound* and its `Runs` statement. Tests weakest point 3.

E1 and E2 before any M7 work. If E2 fails, the fallback is the paper's bit-by-bit graph, which is a larger, different formalization (I would not proceed without it being agreed). E3 and R2 can land with M4.

**Does `recWithState` suffice?** Yes formally, no as the interface: use `recWithRuns` (7.2). No change to `Recursion.lean` is needed. **Rank**: the derivation height; no rank needs to be exhibited by hand.

**Size (low confidence).** recWithRuns and composition lemmas 0.6-1k; tours 2.5-4k (unchanged from the plan); streams 3-4k; realization 6-9k, if R1, R6 and R7 hold. Without them I expect the doubling named in plan section 10.

## 10. What I verified and what I did not

Verified by hand: every inequality marked P; 4.1 against `SliceGap.affineMove`, `FrameChannel.sliceEquiv`, `ComponentGap.componentEquiv`; 5.1 against `newDefault`, `threshold`, `firstRank`, `RowFunction`; 7.2 against the statement of `recWithState`. Read: `recWith`, `recWithState`, `ExcursionRecursion`, `VertexEquality` (head, definitions), `StreamArithmetic` (Interface head, QueryTree head, main parts of Primitives), paper sections implementation (whole), environment, parts of arithmetic, estimation, compression, atoms.
Not verified: any Lean; proofs of main's lemmas; Ext beyond the few places named; `boundedRoutedBinCutoff`; that the routed suffix law (Est section 4, S) agrees with `identifier` at every nested call; role rotation (Est 7.3). Nothing was posted, no external request was made, no file in the repository was changed.
