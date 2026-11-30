# Review of p2-estimator.md (#9624)

Main `de82d93da2`, read only. No Lean was built; proofs on main were read, not re-elaborated.
Marks: **V** verified by me (source read, or inequality redone by hand); **B** believed, reason given; **X** error or gap.
I read the cited paper text (compression.tex, parts of estimation, atoms, averaging, implementation) and Ext only at `onQ`, `contents`, `lively`.
Of #1721 I read comments 6673113515 and part of 6673592607 (via gh), not the rest; #1444 not at all. 2.1 agrees with the one-entry family of 6673113515 (V, formulas compared). 5.1: the loop algebra is right (coarse `+4(k-j)`, fine `-3(k-j)`, net `(k-j)-6g`), V, but only as a no-go for that additive accounting, as the document says.

## Verdict

The central estimate is right. I found no counterexample, no circular constant, and no second obstruction of the PREP type.
2.6(a), (b), (c) can all be closed on paper by generalizing main (section 4). The document's own sketch of (c) does not do it.
Two statements are wrong as written: the normalization `N >= |V_l|` (X1) and the source cited for (c) (X2).
One thing is missing from the definition: the range clamp (X3). It does not affect accuracy, but the space argument needs it.
The rest are local corrections.

## 1. Section 1: truth, masks, means, roles

| Claim | Verdict | Basis |
|---|---|---|
| rates, `b_k <= pi_k <= 16 b_k` | correct, V | `HierarchyRankEnvironment` `retention`, `side_div_pow_four_le`, `density`. Needs `k <= H.maxExponent`, i.e. `2^k <= P`. |
| rooted distance, no terminal normalization in the norm | correct, V | `RootMetric.lean` `rowNormPow`: prefactor `(N u)^-1` only, so masks of different rates are compared by density ratios |
| noise bound, all roles move | correct, V | `noise`: `walk^(2*steps)`, bound `32*gamma^(2*steps)`. "lambda(M-m) steps" means `steps`; the graph walk is twice as long |
| `mu` is a deterministic number | correct, V | `rowSliceMean` averages the whole `Environment`; `graph` acts on every role, and there is no salt |
| truth identity, dense | correct, V | `expect_denseAtom_change_usage`: nonempty usage slice, `K >= 2(1+cM/eta)`, the mixed pair law |
| truth identity, correction | correct, V | `expect_correctionAtom`. It needs `K >= 4(1+cM/eta)`, `Kc >= 4(1+B)`, and `p*#{w: e < G w y/f} <= B` when `g0 y != 0`. With `p = 32 b_u` and `u >= l` the detector lemma supplies `B = 32R`; main has `Kc = ceil(4(1+32R))`, `HierarchyCutoffs.incomingCap_pos` |
| "uses `q >= 3/4`" (1.2) | **X4, wrong for corrections** | The proof gives `2*#fail <= #C` (two events of 1/4 each), so `q >= 1/2`. Clipping is inactive at `1/2`, so nothing downstream breaks. 7.6 of the document itself says `1/2`. |
| support facts (i)-(iv) for arbitrary raw rows | correct, V | entry and gate thresholds, with `firstRank >= kthLargest`. Column cap: a positive entry has `rank < theta/300`, `v >= theta/2`, hence auxiliary score 1 from the same compressed row, so `Kc` of them close the gate. The proof needs rank and score read from one compressed row (firstRank includes the default). State this. |

**Role independence in the products.** Available; V for depth one, B for the general scheme.
- The product identity uses three distinct roles `s` (source), `m` (midpoint), `t` (terminal). `HierarchySharedMidpoint.sourceChild_mul_denseChild_mean` proves it on the shared environment with `d.source = r.terminal`. The true right atom depends only on role `t` once `z` is retained, and the true left atom only on `s` and `m`.
- The truth is one level deep: a true table is a formula in exact matrices, not a composition of sampled tables. Nesting exists only in *estimates*, and these are compared by the pointwise product inequality, which needs no independence. So a nested product inside the right child (roles `m -> t`) may reuse `s` as its midpoint role, and inside the left child (`s -> m`) may reuse `t`. `J = 3` suffices. Multipliers and copy weights are deterministic in truth, so they need no independence at all.
- Not written by the author, and still to be checked in Lean: that each request's role triple is distinct and that left terminal and right source share rate and suffix (both are hypotheses of the cited lemma).

## 2. Section 1.4: quantifiers

Correct, V, with these corrections.
- `C_cmp` is existential in `HP, zeta, scale, eta` and stated before `P, J, s, t, N, u, m`; neither it nor any constant before it uses `lambda`. `lambda` depends only on `J`. `A` is last, and `Gamma/C_b` is finite: `Gamma` is affine in `C_b`, and the non-`C_b` terms are divided by `C_b >= 2`. No cycle.
- **X1.** `N >= |V_l|` is insufficient with main's concrete theorems. They live on `V = ZMod P` and sum over all retained `x : ZMod P`. `rowNormPow_fine_omission_le` assumes `Fintype.card V <= N`, and the closed-task bound uses `E #X_u <= 16 b_u N`. Either take `N := P` (harmless: `P` is polynomial in `n`, and only the endpoint tail pays a factor `P`) or restrict the source mask to the range of `V_l`. Choose `P` before `N`, and matrices extended by zero to `ZMod P`.
- `P` must also exceed every identifier, with `D = m+1 != 0 mod P` and `2^roof <= P` (`Horizon`). The table states only the last.
- `R0` depends on `pad`, because the copy fraction is a function of `w/b_l = 16^(l-a) d`; its Lipschitz constant in `d` is bounded only by `16^pad` and only because ready copyBins have `l <= a + pad`. The order (item 1 before item 3) is right; the dependence is not stated.
- Scales need `16 A >= pad`, so that an open task has `M >= pad` and the negative line at `k = l > a` is ready. `A` is free, so add it to item 8.
- `compatibleCapacity` is in the statement, so `K` enters `C_cmp` through `HP` only. `D0` and `T` enter only through `R0`, `K_dom`, `Gamma`, all fixed before `A`.

## 3. Sections 2.2 to 2.7

I redid every inequality. Scripts rerun: `ranks`, `arith`, `lemmas`, `three`, `three_rec` agree with the document.

| Item | Verdict |
|---|---|
| 2.2 | correct, V. Both cases check, including `w^3 <= max(1,H) <= kappa(1+D)` |
| 2.3 | correct, V. The `mu` table is deterministic, and the slice density is exact because the two roles are independent |
| 2.4 coarse | correct, V. `car = 2^h` exactly since `max(a,k)=a`; apply 2.2 to `H = 2^h mu B`, which is the account, `<= K_dom d` |
| 2.4 fine | correct, V. `mu_{u,a}(car F) = 2^h mu_{u,k}(F)` needs `F = 0` off `Y_k`; true here by (iv). The norm change from `Y_a` to `Y_k` costs `(pi_a/pi_k)^(1/4) <= 2*2^(-h/4)`, because the table is deterministic. Total `8 R1^3 2^(3h/4)` as claimed. Dominance by `d` is not used |
| masks `Y_max(a,k)` | correct, V. `D_{u,k}` of the child is over `Y_k`, and for coarse `k` it equals `D` over `Y_a` since both tables vanish off it |
| products | correct, V. First term uses the row cap of the *true* `B` (`<= K`), second the column cap of the *computed* `F-hat` (`<= Kc`), pointwise in sigma. Weight change `b_l/b_u` is exact. `Z` has root cap `K^(1/4) R0^2 <= R1` |
| payment (2.4) | correct, V. The sum over `h in 4Z` is 3.934; `chi(h) - h/2 = -abs(h)/4` in both directions |
| omitted scales | correct, V. The `m = 0` case holds because `Trusted 0` is `<= C_b 2^{-p(0)}` with `p(0) <= 0`. The infinite fine tail is `<= 4(T+1) 2^{-3M}` and `p + A <= M/16` needs `r >= 1` and `a,u >= 0`, both hold |
| noise (2.5) | correct, V. `abs(h)/2 + (s+1)/16 <= 9s/16` from `abs(h) <= s-1`, the factor 1.6, and `2 D0^2` is loose but safe |
| (2.6) envelope | correct, V. `0.875 < 1`, no factor counting groups. The bounds use the truncated `m = 0` cases, which still satisfy the payment |
| deterministic truth | correct, V. Every conditional mean is compared with `A_l/b_a`, a number at each pair. The estimate is random, and its conditional mean is deterministic, because all roles are averaged |
| second channel | correct, V. Preparation has the same `a` and `u` and one lower rank, so no power of `b_a` appears. |
| 2.7 | correct, V. Splitting on the union of final supports; `sup over X_u <= sum over X_u`; weight change `b_a/b_u` for the multiplier (it is constant in `x`) |
| 2.8 closed case | correct given X1 |

Two small gaps, not errors in the result:
- **X5.** Section 4's reward line writes `K^(1/4)`; for a vector norm `abs(sum_z F W - F-hat W-hat)^4` needs the power mean, giving `(2K)^(3/4)`.
- **X6.** In 2.7 the final tables are multiplied by `T` and `g`, but `P` is bounded by the pre-incoming comparison on `Y_t`, while `I` is needed on `Y_a`. Compression must therefore also compare a second function (`I`) of the *same two-signal row*; this is the point of X2.

## 4. Section 2.6, the main gap

All three can be proved on paper. **V** for the argument below from the statements I read; I did not re-read the proofs inside `RowCompression/*` line by line, only those that mention `H` or `output`.

**Definition (RowFn).** `H : R^3 -> R_{>=0}`, constants `e > 0`, `g > 0`, `eta0 > 0`, `T > 0`, `R0, L >= 0`, `K >= 1` with
(E) `x <= e` implies `H x v r = 0`; (G) `r >= g` implies `H = 0`; (F) `H` is constant in `r` on `[0, eta0]`;
(S) `H d v r = H d' v r` for `d, d' >= T`; (L) `abs(H^(1/4) - H'^(1/4)) <= L (abs(dx)+abs(dv)+abs(dr))`; `H^(1/4) <= R0`;
`eta0 < g`, `3g < e`, `e <= T`, `scale <= min(eta0, T/10000)`.

**(b), generic function. Closed.** Lemma by lemma:

| Main lemma | What changes |
|---|---|
| `Output: entry_zero`, `gate_zero`, `gate_flat`, `root_dist`, `root_range` | become fields (E), (G), (F), (L) |
| `support`, `sum_rootError_four` | generic: fewer than `K` entries above `e`; `3g < e` |
| `BoundedLoss.output_upperCapped` | `H x v r = H (min T x) v (min T r)`: (S) for `x`; for `r > T` both sides are 0 by (G), since `g < T`. Then `boundedLoss_root_bound` verbatim with `T` for `atomCap` |
| `sharp_noOverflow`, `stationary_bound`, `firstOverflow_bound`, `relative_bound` | replace `output HP zeta` by `H`. The base lemmas `abs_stationaryState_root_sub_le_weighted_dyadic`, `reference_iterate_output_eq` and `exists_iterate_root_bound` are already generic in `H`, and their hypotheses are exactly (E), (G), (F), (S), (L) |
| `sharp_compression`, `exists_compression_rowNormPow_le`, `uniform_moment_capacity` | same; `rangeBound HP := R0`. The false-overflow charge uses only the generic `rowNormPow_falseFirstOverflow_le_of_bound` |

No kind-specific step remains, which agrees with the paper: Prop. 8.5 assumes a finite family `H` with `3 g_H < e_H`, a flat gate near 0, root-Lipschitz and bounded outputs, and clips to sensitivity ranges. The paper's family includes "main pre-functions, auxiliary scores, and witnesses", and its proof never uses which function it is. (Its witnesses are only for access and fingerprint coupling; the document needs none.)

*The functions needed satisfy RowFn.* Dense bin `a >= 1`: `d (chi(d) - chi(d/16)) share(16^(l-a) d)`, zero for `d <= 1/2` and for `d >= 16`. `(chi(d) - chi(d/16))^(1/4)` is Lipschitz: it equals `chi(d)^(1/4)` on `d <= 8` and `(1-chi(d/16))^(1/4)` on `d >= 1`, and those overlap; both are Lipschitz for a `polynomialSwitch4`. `d^(1/4)` is Lipschitz on `[1/2, infinity)`. The share for `j != 0` is `chi_c/(m+1)`, whose fourth root is Lipschitz; for `j = 0` it is at least `1/(m+1)`, so its fourth root is Lipschitz too. The constant is `O(16^pad)`, uniform in `a`. Bin `a = 0`: top clip at `cap`, saturates. Score, preparation, auxiliary: their functions are product cutoffs, already proved Lipschitz. Numeric spot check of the bin root's slope: finite, at most about 4.3 over my grid (N; the uniform bound is the argument above).
*Section 7.1's worry (top clip, copy share near its transition)* does not materialize: the share is bounded below, or has a Lipschitz fourth root.

**(a), gated denominator. Closed.** Replace `genuineMean HP ...` by an arbitrary `q : V -> V -> R` with `q in [0,1]` and `q x y = 0` when `G x y / rate k <= theta_kind/2`, with `floor <= theta_kind` (bins have `theta_kind = 1/2`). It occurs in `MeanEvent` (definition and range, zero lemmas), `TwoMask` (target and mean), `ActualMoment`, `MeanBias`, and nowhere in the integration. `clipped_two_mean_split` is algebraic in `v`, `actual_rarity_card` involves only `G`, and `ActualMoment` uses exactly `genuineMean_range` and `genuineMean_zero` (with `floor <= theta`). The correction denominator `q = mu_{u,t}(h(d) rho T)` has both properties: it is a mean of values in `[0,1]`, and `h = 0` below `theta/2`. `T` depends on source role and other sources, but `q` is still the mean over all roles on the pair slice, hence deterministic. The output `genuineNormalizedRecipe` then has `clip(q)` in place of `clip(genuineMean)`.

**(c), one signal. Closed by (b), but not by the cited theorem.** Take `H` independent of `v`, `q = 0`, second channel identically 0. `actualClippedMean` at `nu = 1` is 0, so `B^1 = 0`, and the support hypothesis holds.
**X2.** `PolynomialAtomRow.exists_compression_rowNormPow_le` is *not* the needed statement:
 1. its preparation uses gate `polynomialRowCutoff4 theta` (`theta/1000, theta/500`), while the truth (and `genuinePrep`) uses `HP.rho` (witness: `eta = theta/400/1000`, `eta2 = theta/400/500`);
 2. it assumes `abs(truth 1) <= eta/2` with `eta` the compression scale, so with a fixed `zeta` it would force `zeta <= floor/2`, whereas the document only asks `zeta <= scale/2` (main's `uniform_moment_capacity` has the latter). Taking `floor = scale` avoids the issue;
 3. for a main task, `I` is a function of the *two-signal* compressed row, evaluated on `Y_a`. This is covered by the generic `uniform_moment_capacity` form of (b), whose conclusion is already on the full rank mask `Y`.
 So formulate (c) as "every RowFn, two-signal row, conclusion on `Y_a`", and derive the one-signal and `Y_t` forms from it.

**Dependence on constants** stays as in the document: `C_cmp(HP, pad, zeta, scale, eta)`.

## 5. Sections 2.9 and 4

- Termination: correct, V. Every read is at `m <= M-1` (`cut >= 1`, multipliers at `M-1`). Within one task the same-budget reads are only the own first channel and the own incoming gate, which are not tasks.
- Readiness: correct, V, apart from the `pad` corner in section 2 of this review.
- Unavailable children: correct, V. An unavailable child is the zero table with a bound `C_b 2^{-p(m)} >= C_b`, and the payment uses only the bound. PREP at zero gives `c = 1/2`, at most doubling. The document's remark that Ext's hypothesis is only used to get `0 < M` is consistent with the `contents` lemma I read (`hi` proves `hx`; the closed branch uses `StepKey.inactive` and zero).
- Hidden obstruction of the PREP type: **none found, V for the list below.** The test is whether any step multiplies a child error by a power of the parent's rate that is not compensated by `car` or by the weight change `(b_u'/b_u)^(1/4)`.
  - copyBin: `K_dom = 2T/theta`, fixed; negative line at scale `l` is a coarse or fine line with `h = 4(a-l)`. No extra power. V
  - copy line: `r_i` is deterministic, `D(r B, r-hat B-hat) <= D(B,B-hat) + R0 K^(1/4)(b_l/b_u)^(1/4) ||r^{1/4} - r-hat^{1/4}||_l`; the weight is the release cost already in (2.4). The norm transfer from `X_u` to `X_l` uses `X_u subset X_l` (same role and suffix, nested boxes), V. Needs `a' = l <= k + pad`, which holds.
  - score, detector: `u = a = t = l`, so there is no release and no scale change. `abs(U - U-hat)` is bounded by `||s-hat - s||_{l,l}` by `sup over x <= sum`. V
  - reward: values are in `[0,1]` at *every* stage and vertex, not only primary copies. Proof: `(1 - C^+) P q = P(1+E)(1-C) q`, so the transported solution has `q_{l+1} = P q_l`, entries of `P` are weights in `[0,1]`, and `W_l <= q_l <= 1` since `C >= 0` gives `q_l = sum C^n v >= v`. V by hand from `copyStage_mul_copyWeight`, the residual identity and `hp1`; not checked in Lean.
- **The one-vertex slice is not a gap.** It is the case `Ls := P` of main's `noise` (`X s P a` always holds, `full_retains`), with `F sigma x z := if x = x0 then v sigma z else 0`. Both `rowNormPow` and the walk reduce to the vertex versions. V
- `bin` copy line truth: `E[r_i(x) B] = r_i(x) E[B]` because `r_i` is deterministic. `S` should be `P` there, apart from the suffix law, which is `identifier_affine` plus injectivity (main has `identifier_injective`, `dens_frame_padding`).
- Remaining open kinds: none mathematically that I know of. B.

## 6. Space

**X3. The formulation omits the range clamp.** The paper clamps every compressed coordinate to `R_i = 2^{B_2 d_i}` (source label buf-clamping, for common increments). In the document's `S_i`, entries reach `2^{O(M)}` (coarse scales with `a - k` large enter at large `s`), and a frame at slack `d` could otherwise hold `O(M)` bits of integer part. The clamp leaves every relevant row function unchanged (paper proof: equality for identical increments), so accuracy is unaffected, but the machine's definition must include it, and the lemma is **not on main** (no `clamp` in `LogSpaceDerandomization`; Ext instead builds it into the update by `min 4`). Add it as a separate lemma, not in the accuracy proof. Increments satisfy `||Delta_i|| <= 2^{D d_i}` for fixed `D`: `car <= 16*2^abs(h)`, `abs(h) <= s < 2 d_i`, row capacity bounded. V

Other points, in order of risk:
- *Deterministic means never computed*: fine. They are proof objects; the machine computes `conditionalWalk` averages only. V
- *No raw table stored, every task rebuilds its row*: fine for accuracy. In space it means the row at a group is re-derived by re-running all earlier groups; frames at slack `d_i` must keep `O(d_i)` bits only. A descriptor of an exceptional position is an index of `64 d_i + O(1)` bits (`compatibleCapacity`), and the value at it is re-queried, not stored. B, from the paper's path lemma (est-paths): `O(d)` bits per immediate candidate.
- What is kept per level: the walk word and wrap variants, `O(s)` bits; the line label (scale, `abs(k-a) <= s/4`), `O(s)`; a descriptor of the current exceptional position, `O(d)`; the running digit position; a constant number of residue bits for redundant digits. Everything else is recomputed: endpoints and midpoints (global vertex registers, moved by restoring operations), table entries, thresholds, defaults, incoming ranks. **B**
- Parameters need an amortization the document does not state. `u` and `stage` never increase along a call (`u' <= u`, resets to `l <= u`); they can be kept in differences, total `O(u_top)`. `a` increases only by `k-a <= s/4` but may drop to `l` for narrow kinds and left factors, and `t - a` is bounded by the slack of the call that created it. Charge `need = C(M + a + t + u + stage)`; each call then releases at least what it stores, including the drop to `l`. Storing `a` verbatim at every level would cost `log M` bits per level, which is `O(log n log log n)` in total. This potential uses `a, u = O(M)` only for the initial bound, so it, like the accuracy proof, does not need the gate. **B**, not worked out for `recWith`.
- Same-budget work (groups of compression, own incoming gate, final row function) does not decrease `M`, so `need` must count strata: the paper uses `w = K_1(1+M) - (K_0+s_0) d`. The document says nothing; the calculus must support a stratum, not only a budget. **B**
- Incoming gate: `T-hat_y` needs the `Kc` largest scores over `x' in X_u`, whose rows are separate compressions at the *same* budget. Recomputing over the same root tuple is the paper's contour argument (capped incoming ports, score-rank tour); it needs the column cap of the *class* and a success state carrying the score. The support facts of section 1 give the cap. No error estimate is affected. **B**
- Exact endpoint comparison is required: two candidates with the same endpoint must be merged before the walk and compression, as `Delta` is defined on actual endpoints. The plan's catalytic comparison does this; the document's accuracy argument has no slack for bucket collisions.
- `lambda ~ 2.2e9`, so walk words cost about `4.4e9` steps per unit slack (twice, see section 1). Constant, but no proof may evaluate it.

Nothing in the accuracy argument *requires* `omega(log n)` space, but nothing in the document proves the bound either.

## Corrections to make before Lean

1. `N := P` (X1), or a masked source; matrices extended by zero to `ZMod P`.
2. State RowFn as above, prove one compression theorem on `Y_a` for two-signal rows, and obtain (a), (b), (c) from it; drop the reference to `PolynomialAtomRow` (X2).
3. Add the clamp definition and its invariance lemma to the machine specification (X3).
4. Fix `q >= 3/4` to `1/2` (X4), the reward constant (X5), and the `16A >= pad` side condition.
5. Record roles: distinct `s, m, t` per request, with shared rate and suffix; `J = 3`.
6. State the amortized parameter potential and the strata.
7. First Lean test: RowFn instance for `boundedRoutedBinCutoff` with the copy fraction (the Lipschitz bound in `16^pad`), since it is the least routine step.

## What I verified and did not

Verified: cited declarations and the hypotheses above; the inequalities of 2.2-2.7; constants and quantifier order; reward range; one-vertex slice; the generic-compression argument at the level of which lemma changes. Scripts rerun.
Not verified: any Lean compile; `RowCompression/*` internals beyond the files read; paper sections other than those named; Ext's compression file; most of #1721 and all of #1444, so "settles the question of 6673592607" is only checked as far as the 5.1 accounting; the space bounds (B throughout).
