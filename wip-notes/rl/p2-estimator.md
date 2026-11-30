# P2 (#9624): the recursive estimator, its invariant, and the normalization step

Written mathematics only; no Lean was built. Paths are relative to
`CslibFrontier/Computability/LogSpaceDerandomization/` on main `de82d93da2` unless stated otherwise.
"Ext" is `openai/math` `lean/OAI/Computability/Logspace` (read for mathematics, nothing copied);
"paper" is the preprint [OpenAI2026LogSpace], unrefereed. Scripts: `p2-scripts/` next to this file.

Status marks. **P** proved here by hand. **M** a theorem on main whose *statement* I read (not
re-checked, not its proof). **S** sketched. **B** only believed. **N** checked numerically.

## 0. Verdict

1. **The normalization step goes through** (Theorem 2.8), by hand, with all constants fixed before
   the induction, *given* the three restatements of main's compression theorem listed in 2.6.
   Those three are S, not P; everything else in the step is P or M.
2. **The plan's explanation is wrong.** The gate `2a+2u+A r < M/16` does *not* remove the #1721
   obstruction, and nothing in the accuracy proof uses that a task is available (2.1, 2.9). In Ext
   the hypothesis that the gate is open is used in the accuracy proof only to get `0 < M`
   (`HierarchicalEstimator.lean`, `Quest.contents`, `Quest.lively`). What removes the obstruction is
   **deleting the intermediate raw-input tasks**: every row task, preparation included, rebuilds its
   own raw row from *normalized bin tables* and measures it in *atom units with clipped relative
   error* `min(1, |S-d|/(1+d))`, `d = G/a`. The factor `f^{-1}` is never created.
3. **The old layer cannot be rescued by budget weights** (Prop. 5.1). This settles, for the composite
   edge that #1721 uses, the question left open in comment 6673592607.
4. Main already has most ingredients, in the right metric. The estimate that is true but too weak is
   `NormalizedAtomRows/CommonEnvelope.lean:52` (`firstMeanEnvelope_moment_le`), which bounds the relative envelope by
   `(rate k)⁻¹ ^ 4 * ‖cost‖` (ordinary matrix-unit cost).
5. I found no shorter *core*. I found four local shortenings (section 5), two of which are proved.

## 1. Target, objects, definitions

### 1.1 Parameters and environment (all existing)

- `HP : FourthRootHierarchyParams 16 1 16 32 8` (`FourthRootHierarchyParams.lean:66`, `nonempty` :101):
  `q=16`, `T := HP.k` iterations, `K := HP.K` row rank, `D₀ := HP.m+1` copies, `θ := HP.θ`,
  cutoffs `Q, ρ, γ, κ, χ, ϕ`.
- `b_k := rate k = 2^{-4k}` (`HierarchyRankEnvironment.lean:64`); `side P k` (:66).
  `Environment P J` (:59), `J` roles. `π_k := (side P k / P)^4` satisfies `b_k ≤ π_k ≤ 16 b_k` when
  `2^k ≤ P` (:262 `retention`, :278 `density`). Exact marginal density **M**.
- Norms, all as powers: `rowNormPow`, `rootDistPow`, `vertexNormPow` (`RootMetric.lean:75,80,85`),
  with `s=4`, normalization `N ≥ |V_l|` for all stages `l ≤ L`. I write `‖·‖_{u,a}` for
  `(rowNormPow 4 N b_u X_u Y_a ·)^{1/4}`, `D_{u,a}(H,H')` for `rootDistPow^{1/4}`,
  `‖·‖_u` for the vertex norm. These satisfy the triangle inequality
  (`RootMetric/Minkowski.lean:80`, vertices **M**; rows by the same Lp argument).
- `μ_{u,a}(F)(x,y)`: conditional mean on `{X_u x, Y_a y}`, `rowSliceMean` / `conditionalTableMean`
  (`RootMetric/ConditionalWalk.lean:64`, `ConditionalProductMean.lean:116`).
- Walk: `conditionalWalk` (:70), `H4RankEnvironment.graph` (:180), contraction `noise` (:189) **M**:
  `‖(W^t - μ)F‖^4 ≤ 32 γ^{2t} ‖F‖^4`, `γ = 1 - 1/(155648 (J+1) 4^4)`. All `J` roles move, so `μ`
  integrates every coordinate and is a deterministic number at each pair. (No salts.)
- Exact hierarchy: `hierarchy` (`DetectedHierarchy.lean:104`), `hierarchyCorrection` (:116),
  `residual` (`HierarchyParams.lean:294`), `correctionIter` (`HierarchyTaskData.lean:55`),
  `pilotCorrection` (`PilotCorrection.lean:249`), endpoint `sub_hierarchyReward_le_radix`
  (`PairwiseIndependentHash/HierarchyChannels.lean:221`). Unsigned terms of the residual are
  dominated: `θ/(2T)·(C+E+EC) ≤ D` (`CopyStage.lean:133`). Put `K_dom := max(1, 2T/θ)`.

### 1.2 Task type

    inductive RowKind | bin | copyBin (j) | pilotCorr (i) | corr (i) | score (i)
    structure RowTask  (stage u a t : ℕ) (kind) (phase : prep | main)   -- plus roles, suffixes
    inductive VecKind | detector (i) | reward
    structure VecTask  (stage u : ℕ) (kind)                             -- plus role, suffix

`u,a,t` are *exponents*: source, terminal (rank) and usage; `t ≥ a`, so `Y_t ⊆ Y_a`. There is **no**
task for a raw matrix: the old `.base .pilotInput .input .residual .nextMatrix` requests disappear.
Matrix `G` of a kind: `bin ↦ C_l`, `copyBin j ↦ D_l`, `pilotCorr i, score i ↦ C+Ê_i C`,
`corr i ↦ C+E_i C` (`i` corrections already done). `d(x,y) := G(x,y)/b_a`.
Scalar function `φ`: `bin`: `v ω_a(b_a v)`; `copyBin j`: that times the routing share `s_j`
(both `boundedRoutedBinCutoff`, `DenseRowRecipes.lean`); corrections: `atomCutoff`; score: `ϕ`.
`phase = prep` uses `h` (`polynomialPrepCutoff4`). "Narrow" kinds (both corrections) have `a = l` and
carry an incoming gate; `score` has `u=a=t=l` and no preparation.

*Truth* `𝒯(τ)(σ,x,y)`, with `R = ρ(rk_K{d(x,z): Y_a z})`, `T_y` the incoming gate formed from the
auxiliary scores `I(d,R-rank)` (`correctionAtom`, `CorrectionAtom.lean:151`; `T_y ≡ 1` if not narrow):

    prep:  h(d) R T_y                         on X_u, Y_a
    main:  1[Y_t y] · φ(d) R T_y g₀(y) / c(q) , q(x,y) = μ_{u,t}(h(d) R T)(x,y), c = clip_[1/2,1]

`g₀ = γ(max U)` for corrections, `1` otherwise; unpaired `score` has `c ≡ 1` and the mask `Y_a`.
`q` is a deterministic number, and `q = 0` when `d ≤ θ_kind/2`.

*Support facts*, for truth **and** for every computed table, whatever its raw row is:
(i) values in `[0, R₀^4]`; (ii) fewer than `K` nonzero entries per row; (iii) narrow tables have fewer
than `K_c` nonzero entries per column; (iv) main tables vanish off `Y_t`.
(ii)–(iii): entry threshold exceeds gate threshold, and a positive entry has auxiliary score 1
(`HierarchyCutoffs.lean:54,65`; `CorrectionAtom.lean:225,240`) **M**.

*Truth identity* **M** for one kind each: `b_a μ_{u,t}(𝒯_main)(x,y)` is the bin/routed bin/correction
entry (`TrueSampleMeans.lean:89`, `CorrectionAtom.lean:264`), products through a third role
(`TrueSampleMeans.lean:148`). Uses `q ≥ 3/4` where `φ(d) g₀ ≠ 0`, so clipping is inactive there.

### 1.3 Rank

`lag := 50+8T`. `rank = 1 + lag·l + δ + (1 if main)`, `δ(bin)=3, δ(score i)=10+6i,
δ(pilotCorr i)=13+6i, δ(corr i)=16+6T+2i, δ(copyBin)=20+8T`; `rank(detector i)=1+lag·l+12+6i`,
`rank(reward)=1+lag·l`. (Numerical choice as in Ext `Kind.depth`.) Every call edge of 1.5 decreases the rank by
at least 1: **N**, `ranks.py`, 939 edges, `T ≤ 6`, two stages; the general claim is linear arithmetic.

### 1.4 Constants record and quantifier order

Each item may depend on earlier items only. Nothing depends on the input, `L`, `N`, `P`, `M`.

| # | Constant | Choice |
|---|---|---|
| 1 | `HP` | existing witness; gives `T, K, D₀, θ, K_c, K_dom`; `pad` with `16^pad ≥ 2(T+1)` |
| 2 | `ζ, scale, floor` | `0<ζ ≤ scale/2`, `scale ≤ HP.η`, `floor ≤ scale, 1, θ` (`ActualMoment.lean:289`) |
| 3 | `R₀ ≥ 1` | root cap and root-Lipschitz constant of every row function, of `1/c(·/ζ)`, of the incoming cutoff, `γ`, `κ` |
| 4 | `C_b := 2 + 2(K+1)R₀` | error constant |
| 5 | `J`, `λ` | `J` fixed number of roles; `γ^{λ/2} ≤ 2^{-10}` (`λ ≈ 2.2·10^9` at `J=3`; **N**) |
| 6 | `C_cmp` | compression constant (depends on 2, 3) |
| 7 | `Γ` | explicit in 2.7; depends on 1–6, hence on `C_b` |
| 8 | `A` | `2^A ≥ Γ/C_b` |
| then | `L, N, P, M_top` | instance; `P ≥ 2^{roof}` |

Checked for circularity: `C_b` is chosen before `A` and does not contain `A`; `Γ` contains `C_b`
linearly but not `A`; `λ` does not depend on `C_b`, `Γ` or `A`, because the noise bound 2.5 carries
`2^{-A}` as a factor. `ζ` is before `R₀` (`R₀` contains `1/ζ`). `C_cmp` is chosen after `floor` and
before `P, J`, as main's statement already does. ✔

Precision (`EstimatorPrecision.lean:64`, `K_prec=16`, cutoff constant `c=1` of
`EstimatorSchedule.lean:68`):

    p(M; a,u,r) = M/16 - 2a - 2u - A r          allowance ε(M,τ) = 2^{-p(M,τ)}

### 1.5 Gate, estimator, recursion

*Ready* (geometry, not accuracy): `stage ≤ L`, `stage ≤ u`, `a ≤ t`, `u+M ≤ roof`, `t+M ≤ roof`, and
`stage ≤ a+pad` (bins), `a = stage` (corrections, score), indices in range. `2^roof ≤ P`.

*Gate*: open iff `p(M,τ) > 0`. Closed tasks return the zero table/vector.

*Line* `ℓ` of a task: a scale `k`, a sequence `Z_m` with `Z_0 = 0` built from children at budget `m`,
and an account matrix `A_ℓ`. Cutoff `cut(k) := 1 + 4|k-a|`. Scales range over `k ≤ a+M` with
`stage' ≤ k+pad`. With `car(k) := (b_k/b_a)(π_a/π_{max(a,k)})`:

| Parent | Lines (first channel) |
|---|---|
| `bin`, stage 0 | none; exact base `C_0/b_a` |
| `bin`, stage `l+1` | for `k`, symbols `i,j<D₀`: `car(k) · r̂_i(x) · copyBin_j(l;u,k,max(a,k))` on the part with those symbols |
| `pilotCorr i, corr i, score i` | `car(k)·bin(u,k,max(a,k))`; if `i>0`: `car(k)·(f/π_f) Σ_z Ê_{i}(x,z) B_k(z,y)`, left child `(u;l,l)`, right child `bin(l;k,max(a,k))` |
| `copyBin` | the same two with `E_T`, and `-car(l)·corr_{T-1}(u;l,max(a,l))` |

Second channel (main, paired): one line, scale `a`, on the slice `X_u,Y_t`:
`Z_m = ζ · Est_m(prep version of τ)`, account `ζ q`. Vector tasks: detector `Z_m = rk_J{score_m(x,y): X_l x}`;
reward: `r̂_i(x)Ŵ_l(x)` and `r̂_i(x)(f/π_f)Σ_z Ê_T(x,z)Ŵ_l(z)`.

*Schedule.* Slack groups `d_i = 2^{n-1-i}`, `n = ⌊log₂M⌋+1` (`dyadicSlack n i`). Through group `i` a line
includes the differences `Z_m - Z_{m-1}`, `1 ≤ m ≤ m_i(k) := M - max(d_i, cut k)` (truncated), each
walked `λ(M-m)` steps. `S_i` is the raw prefix. After each group the two-channel row is compressed
(`RowCompression`, capacities `compatibleCapacity`). Then the row function is applied to the final row:
`φ(v) ρ(rk_K v)/c(w/ζ)`, masked; narrow kinds multiply by their own incoming gate (from the auxiliary
scores of *their own* first channel) and, if main, by `γ(max_i Û_i(y))` at budget `M-1`.
Vectors are clipped to `[0,1]`, uncompressed.

*Recursion.* `est M` is defined from `est m, m < M`, by strong recursion on `M` (all tasks at once).
Termination: `cut ≥ 1` and `M-1 < M`. Rank is **not** used for termination.

### 1.6 Invariant

    Trusted M :  every ready row task τ:  support facts (i)-(iv) for Est, and
                 D_{u,a}(𝒯 τ, Est_M τ) ≤ C_b 2^{-p(M,τ)};
                 every ready vector task: values in [0,1], ‖truth - Est‖_u ≤ C_b 2^{-p(M,τ)}

Target: `∀ M, Trusted M`, then `retained_vertex_tail_le` (`RootMetric/Conditioning.lean:81`) at the
start vertex: failure probability `≤ N (b_u/π_u)(C_b 2^{-p}/η)^4`, so `M_top = O(log n)` suffices
with `A·rank = O(L)` and `log N = O(log n)`.

## 2. The PREP obstruction, and the normalization step

### 2.1 The obstruction, precisely

Old edge: `normalized(a) ← PREP(a) ← RAW(a) ← normalized(b)`, where RAW is a *completed table in matrix
units* with the ordinary norm. PREP applies a fixed-Lipschitz function to `RAW/b_a`, so its error is
`b_a^{-1} = 2^{4a}` times RAW's in norm (`2^{16a}` in fourth powers). The one-entry family of comment
6673113515 (`G=f`, `A=5θf/8`) shows this step is sharp. The child RAW at budget `< M` has allowance
`C_b 2^{-p}` at the *same* `a,u`, so the edge needs `2^{4a} ≤ const·2^{A·Δrank}` for all `a`.

**The gate does not help.** With the RAW layer, `A` arbitrary, take `a=u=⌊A/4⌋+1`, `r=2`: the gate is open
once `M > 16(2a+2u+2A)`, while `2^{4a} > 2^{A}`. E.g. `A=64`: `a=17`, open for `M > 3136`, amplification
`2^{68}`. With `a=u` the gate allows `a` up to about `M/64`, so the shortfall `4a-A` is unbounded. (**P**, **N**)

### 2.2 Lemma (relative versus root). **P**, N
If `0 ≤ H ≤ κD`, `κ ≥ 1`, `H' ≥ 0`, then `min(1,|H-H'|/(1+D)) ≤ 32κ |H^{1/4}-H'^{1/4}|`.
*Proof.* `x=H^{1/4}, y=H'^{1/4}, w=max(1,x)`. If `y ≤ 2w`: `|x⁴-y⁴| ≤ 4(2w)³|x-y| = 32w³|x-y|`, and
`w⁴ = max(1,H) ≤ κ(1+D)`, so `w³ ≤ max(1,H) ≤ κ(1+D)`. If `y > 2w`: `|x-y| ≥ y-w > w ≥ 1 ≥` left side.
(`RootError.lean:252` with :190 is the fourth-power form on main, with another constant.)

### 2.3 Lemma (contraction). **P**, N
`|(𝔼F)^{1/4} - (𝔼F')^{1/4}| ≤ (𝔼|F^{1/4}-F'^{1/4}|⁴)^{1/4}`, and the same with `Σ_z` for `𝔼`. *Proof.*
`(𝔼F)^{1/4} = ‖F^{1/4}‖_{L⁴}`; reverse triangle inequality. Hence `D_{u,a}(μF, μF') ≤ D_{u,a}(F,F')`
(multiply by the slice density and sum). Constant 1; main's route through `homogeneousLoss`
(`ConditionalProductMean.lean:151`) has `2^3·4^4 = 2048`.

### 2.4 Lemma (one first-channel line, mean). **P** (direct, negative, product)
Let `B, B̂` be truth and budget-`m` child of a line at scale `k`, root caps `≤ R₁` (`R₁ := (K+1)R₀²` covers
products), vanishing off `Y_{max(a,k)}`, and let the account satisfy `A_ℓ = μ(car·B) ≤ K_dom d`. Put
`h := 4(a-k) = log₂(b_k/b_a)`. Then

    ‖min(1, |μ(car B̂) - A_ℓ|/(1+d))‖_{u,a}  ≤  Λ · 2^{χ(h)} · D_{u, max(a,k)}(B,B̂),
    χ(h) = h/4 (h ≥ 0),   χ(h) = 3h/4 (h < 0),     Λ := max(32K_dom, 8R₁³).

*Coarse, `k ≤ a`.* `car = 2^h`. Apply 2.2 to `H = 2^h μB, H' = 2^h μB̂`: pointwise `≤ 32K_dom 2^{h/4}|(μB)^{1/4}-(μB̂)^{1/4}|`;
integrate with 2.3.
*Fine, `k > a`.* Since the tables vanish off `Y_k ⊆ Y_a`, `μ_{u,a}(car·F) = 2^h μ_{u,k}(F)`
(`FineProductMean.lean:150`). Drop the denominator. Moving the deterministic table `μ_{u,k}(B-B̂)` from `Y_a`
to `Y_k` costs `(π_a/π_k)^{1/4} ≤ (16 b_a/b_k)^{1/4} = 2·2^{-h/4}`. Jensen, then `|x⁴-y⁴| ≤ 4R₁³|x-y|`:
total `2·4R₁³·2^{3h/4}`.

*Products.* With `Z = (f/π_f)Σ_z F B`, `f/π_f ≤ 1`: by 2.3 (sum form) and
`F^{1/4}B^{1/4}-F̂^{1/4}B̂^{1/4} = (F^{1/4}-F̂^{1/4})B^{1/4} + F̂^{1/4}(B^{1/4}-B̂^{1/4})`,

    D_{u,·}(Z,Ẑ) ≤ 2R₀[ K^{1/4} D_{u,l}(F,F̂) + (K_c b_l/b_u)^{1/4} D_{l,·}(B,B̂) ].

First term: at most `K` columns `y` per `(z)`. Second: at most `K_c` sources `x` per `z` with `F̂(x,z)≠0`, pointwise in
`σ`, so correlation with the error is irrelevant; the weight changes from `1/b_u` to `1/b_l`. (**M** up to constant:
`ProductError.lean:132`.) The identity `A_ℓ = μ(car·Z)` uses three distinct roles.

*Payment.* By `Trusted m` (`m<M`), a child with parameters `(a',u',r')`, `r' ≤ r-1`, `u' ≤ u`, `a' ≤ k+pad`:

    (b_{u'}/b_u)^{1/4} 2^{χ(h)} C_b 2^{-p(m;a',u',r')}
        ≤ C_b 2^{2pad} · 2^{-p(M,τ) - A + (M-m)/16 - |h|/4 - (u-u')}.          (2.4)

Indeed `-p(m)+p(M) = (M-m)/16 + 2(a'-a) - 2(u-u') - A(r-r')`, `2(a'-a) ≤ 2pad - h/2`, the release cost is `2^{u-u'}`,
and `χ(h)-h/2 = -|h|/4` in both cases. With `m = M - max(d, 1+|h|)` (or `0`): `(M-m)/16 ≤ d/16 + 1/16 + |h|/16`, leaving
`2^{-3|h|/16}`. For `h ∈ 4ℤ`, `Σ_h 2^{-3|h|/16} < 4` (3.94, **N**). (2.4) at scheduled budgets is
`scheduled_child_cost_le_of_rate_le` (`EstimatorSchedule.lean:185`) **M**.

*Omitted scales.* If `cut(k) ≥ M` then `m=0`, `Z_0=0`, and (2.4) at `m=0` still holds because `Trusted 0` holds; this covers
coarse and fine scales alike, **with no availability hypothesis**. Scales `k > a+M`: entries `≤ (T+1)b_{a+M}`, row mass
`≤ T+1`, so the whole tail has norm `≤ 4(T+1)2^{-3M} ≤ 4(T+1) 2^{-p-A}` since `p+A ≤ M/16` (`r ≥ 1`).
(`FineOmission.lean:41` **M**; the corresponding Ext lemma is `Axis.fine_tail`.)

### 2.5 Lemma (noise of a line). **P**
Subtract the same random true term from `Z_m` and `Z_{m-1}`. For a first-channel line, `car ≤ 2^h` (coarse), `≤ 16` (fine,
on `Y_k`), so `‖Z_m - Z_{m-1}‖_{u,a} ≤ 2·ρ₀ 2^{-p-A}·2^{|h|/2+(s+1)/16}`, `s := M-m`,
`ρ₀ := 64R₁³·4R₀K̄·2^{2pad}·C_b`, `K̄ := max(K,K_c)` (safe). As `s ≥ 1+|h|`, the exponent is `≤ 9s/16`. The walk gives
`32^{1/4}γ^{λs/2} ≤ 32^{1/4}2^{-10s}`; there are at most `3s` lines per slack (times `D₀²` for copies). Summing `s ≥ d_i`:

    ‖noise of S_i‖_{u,a} ≤ 2D₀²ρ₀ 2^{-p-A} (1/64)^{d_i}                          (2.5)

because `3·32^{1/4}·2·Σ_s s 2^{-(10-9/16-6)s} = 1.6` (**N**). This is the form `(ε(1/64)^{dyadicSlack})^4` main requires.

### 2.6 Lemma (second channel) and compression

**(PREP → main) P.** Let `P, P̂` be truth and budget-`m` estimate of the preparation of `τ` (same `u,a,t`, rank `r-1`).
`ζq = μ_{u,t}(ζP)` exactly, hence

    ‖μ_{u,t}(ζP̂) - ζq‖_{u,t} ≤ ζ‖P̂-P‖_{u,t} ≤ ζ‖P̂-P‖_{u,a} ≤ 4ζR₀³ D_{u,a}(P,P̂) ≤ 4ζR₀³C_b 2^{-p-A+(M-m)/16}.

Steps: linearity and Jensen; `Y_t ⊆ Y_a`; `|x⁴-y⁴| ≤ 4R₀³|x-y|`; `Trusted m`, with `p(m;a,u,r-1) = p - (M-m)/16 + A`.
**No power of `b_a` occurs**: the preparation is already in atom units, its scale `a` equals the parent's, and it is not divided
by `b_a`. Noise: (2.5) with `h=0` on the slice `X_u,Y_t`.

Let `ε := Γ₀ 2^{-p-A}`, `Γ₀ := 12 D₀²·Λ·4R₀K̄·2^{2pad}·2^{1/16}·C_b + 4(T+1) + 4ζR₀³·2^{1/16}·C_b + 2D₀²ρ₀`. Let `e_i^ν(x,y)` be the
deterministic clipped mean discrepancies of prefix `i`. Then `‖e_i^ν‖ ≤ ε 2^{d_i/16}` by 2.4 and the above, and
`B^ν := Σ_i 2^{-d_i} e_i^ν` satisfies `e_i^ν ≤ B^ν 2^{d_i}` pointwise and

    ‖B^ν‖ ≤ ε Σ_i 2^{-15 d_i/16} ≤ ε     (Σ_j 2^{-(15/16)2^j} = 0.875, N).       (2.6)

So there is **no factor counting groups** (main has `m * max …`, `CommonEnvelope.lean:186`). These are exactly the hypotheses of
`actual_normalized_fourth_moment_compatible` (`NormalizedAtomRows/ActualMoment.lean:289`) **M**: deterministic envelope with growth
`2^{dyadicSlack}`, noise `(1/64)^{dyadicSlack}`, second prefix zero off usage. Its conclusion is
`D_{u,t}(pre-incoming truth, pre-incoming estimate)^4 ≤ C_cmp ε^4`.

**What that theorem does not yet cover (S).**
 (a) Its denominator is `genuineMean` (`MeanEvent.lean:78`), the mean of `h·ρ`; for corrections we need the mean of `h·ρ·T`.
     Inspection of the uses in `ActualMoment.lean` shows only `q ∈ [0,1]` and `q=0` for `d ≤ θ/2` (`MeanEvent.lean:85,100`) are used
     there, so `q` should become a parameter.
 (b) Its row function is `NormalizedRow.output = atomCutoff·ρ/clip` (`Output.lean:92`). Dense bins and scores need another `φ`.
 (c) One-signal rows (preparation, auxiliary score) exist as `PolynomialAtomRow`
     (`PolynomialAtomCompression.lean:107`) **M**, but without the rarity/noise integration.
 All three follow from one restatement for a class of row functions with `3·gate < entry`, bounded root-Lipschitz on clipped
 arguments (paper Prop. 8.5; Ext `CompressionBounds`, 1,352 lines). I re-read the paper's proof and see no kind-specific step. **S**.

### 2.7 Lemma (assembly). **P**
For a narrow task let `P,P̂` be pre-incoming tables, `I,Î` auxiliary scores (both with `D ≤ C_cmp^{1/4} ε`), `T,T̂` incoming gates,
`g,ĝ` multipliers. Then

    D_{u,a}(PTg, P̂T̂ĝ) ≤ D(P,P̂) + R₀(2K_c)^{1/4}[ 4R₀ D(I,Î) + (b_a/b_u)^{1/4} ‖g^{1/4}-ĝ^{1/4}‖_a ].

*Proof.* On the union `E` of the two final supports split the product of roots; off `E` the left side is 0. `E` has `≤ 2K_c` entries
per column, pointwise in `σ`. `|T^{1/4}-T̂^{1/4}| ≤ R₀ sup_x|I-Î| ≤ 4R₀ sup_x|I^{1/4}-Î^{1/4}|` (`KthLargest.lean:187`); the sup's fourth
power is at most the sum over retained `x`. The multiplier is independent of `x`; summing over `E` changes weight `1/b_u` to `1/b_a`. ∎
Multiplier payment (`a = l`): `‖g^{1/4}-ĝ^{1/4}‖_a ≤ R₀ Σ_{i<T}‖U_i-Û_i‖_a`, and with budget `M-1`, parameters `(l,l)`, rank `≤ r-1`:
`(b_a/b_u)^{1/4}C_b 2^{-p(M-1;l,l,r')} ≤ 2^{1/16}C_b 2^{-p-A-(u-a)}`. So

    D_{u,a}(𝒯τ, Est_M τ) ≤ Γ 2^{-p-A},
    Γ := Γ₀ C_cmp^{1/4}(1 + 4R₀²(2K_c)^{1/4}) + 2R₀²(2K_c)^{1/4} T C_b.

### 2.8 Theorem (normalization step). **P given 2.6(a)–(c)**
*Let `0<M` and `Trusted m` for all `m<M`. Then every ready preparation and every ready paired main task of kind `pilotCorr, corr, copyBin`
(and `bin` at stage 0) satisfies its `Trusted M` clause.*
Proof. Gate open: first channel by 2.4–2.5 (children are ready: 2.9), second by 2.6, compression, then 2.7; `2^A ≥ Γ/C_b` gives `≤ C_b 2^{-p}`.
Support facts hold for arbitrary raw rows. Gate closed: `p ≤ 0`, the estimate is 0, and
`D(𝒯,0) ≤ (16K)^{1/4}R₀ ≤ 2(K+1)R₀ ≤ C_b ≤ C_b 2^{-p}`, using `𝔼#X_u ≤ 16 b_u N`. ∎
(`bin` at positive stage needs the copy line, section 4. `score` has one channel: 2.4–2.6 without 2.7.)

**Why the family of 6673113515 is no counterexample.** `RAW` is not a task. To have raw prefix `5θ/8` instead of `d=1`, the bin child at
`k=a` must have a *constant* root error, i.e. `C_b 2^{-p}` of order 1. The relative error is `(1-5θ/8)/2`, a constant, and it is charged to
that child at cost `2^0`.

### 2.9 Termination and availability together
- **Every reference is to `m<M`** (`cut ≥ 1`; multipliers at `M-1`). ✔
- **Readiness is inherited.** For a line at scale `k` used at `m ≤ M-cut(k)`: `max(a,k)+m ≤ a+|k-a|+M-1-4|k-a| ≤ a+M ≤ roof`; at `m=0`,
  `max(a,k) ≤ a+M ≤ roof`; `u' ≤ u`; stage `≤ u'` (reset sources use `u'=l`). ✔ **P**
- **Unavailable children** are zero tables with a *true* error bound `C_b 2^{-p(m)} ≥ C_b`; (2.4) uses only that bound. So an unavailable bin,
  correction, preparation or detector needs no case split: `Trusted` is one inequality, and availability is never a hypothesis. An unavailable
  PREP gives `c(0)=1/2`, at most doubling entries; an unavailable detector gives `g=γ(0)=1`. ✔
- **Lemma (PREP availability).** If the parent is open at `M`, its preparation is open at every `m ≥ M-16A`, because
  `2a+2u+A(r-1) < M/16-A ≤ m/16`. So the top layer (slack 1) always reads an available PREP. **P**, **N**. (Not needed for the proof.)
- The estimator *without* a gate also satisfies `Trusted` for `M>0` by the same proof (with `est 0 = 0`). The gate is an implementation device:
  it bounds `a,u = O(M)`, and the external *machine* consults it. I did not determine whether a machine needs it. **P** (first part), **B**.

## 3. The three-node example

`1→2→3`, `C₁₂=C₂₃=1`, `E₁₂=E₂₃=9/10`, `E₁₃=4/5` (`three.py`, exact rationals).
- Exact residual `D₁₂=D₂₃=D₁₃=1/10`. Halving `E₁₂` gives `D₁₃=-4/5+9/20=-7/20`, as reported.
- *Normalized, gate of probability `q` on entry (1,2)*: conditional mean `-4/5+(9/10)q/c(q̂)`. With `q̂=q` it is `1/10` for `q=1/2, 3/4, 7/8`.

| q | q̂ | D₁₃ | relative error err/(1+D₁₃) | bound 1.8·abs(q-q̂) |
|---|---|---|---|---|
| 3/4 | 3/4 | 1/10 | 0 | 0 |
| 3/4 | 11/16 | 2/11 | 0.074 | 0.1125 |
| 3/4 | 13/16 | 2/65 | 0.063 | 0.1125 |
| 3/4 | 0 (PREP closed) | 11/20 | 0.409 | 1.35 |
| 7/8 | 0 (PREP closed) | 31/40 | 0.614 | 1.575 |

  The error is linear in the PREP error with a constant independent of any rate; a closed PREP costs at most 1, while its allowance is `≥ C_b > 1`.
- **The example is not an instance of our hierarchy.** With `q=16`, `E₁₂=E₂₃=9/10` forces `E₁₃ ≥ (9/10)(9/10-θ₂) ≥ 0.808 > 4/5`. It is an algebraic
  obstruction to *dropping* normalization only.
- **Genuine instance** (`three_rec.py`: the mean recursion of 1.5 with gate, `T=2`, `A=7`, `θ=2^{-10}`, all rows have `<K` entries so gates are full and the
  walk is trivial). Exact `D₁₂=D₂₃=D₁₃=2^{-10}`, i.e. `d=4` at `b_3`.

| M | open tasks (of 8) | raw (1,3) relative error | copyBin(1,3), `a=3`, `u=0` | p |
|---|---|---|---|---|
| 3500 | 5 | 0.80 | 0 (truth 4) | -53.3 |
| 3600 | 6 | 0.00 | 0 | -47.0 |
| 4352 | 7 | 0.00 | 0 | 0 (closed: needs `p>0`) |
| 4353 | 8 | 0.00 | **4 = truth** | 0.06 |
| 5000 | 8 | 0.00 | 4 | 40.5 |

  So the example passes through the gate: an estimate at a closed task is wrong but within its allowance, and once open it is exact here.
  This trace has no noise, so it tests wiring, ranks, units and the gate, **not** the statistical argument.

## 4. Remaining task kinds

| Kind | Statement | Status |
|---|---|---|
| `bin`, stage 0 | no lines, base exact; only second channel | **P** given 2.6 |
| direct, negative, product lines | 2.4, 2.5 | **P** |
| `copyBin` | 2.4 with `K_dom = 2T/θ` for all three unsigned terms | **P** given 2.6(b) |
| `score` | `C_b 2^{-p}`; one channel, no incoming gate, `u=a=t=l` | **P** given 2.6(b) |
| `bin`, stage `l+1` (copy line) | `D(r_iB, r̂_iB̂) ≤ D(B,B̂) + R₀K^{1/4}(b_l/b_u)^{1/4}‖r_i^{1/4}-r̂_i^{1/4}‖_l`; the row cap `K` removes `y`; payment as in 2.7 with the copyBin rank; suffix invariance of the law | inequality **P**; truth identity per symbol **S** (`RoutedHierarchyBins.lean:213-250` has the padding law) |
| detector | `‖rk_J ŝ - rk_J s‖_l ≤ ‖ŝ-s‖_{l,l} ≤ 4R₀³D_{l,l}`; then prefix mean + noise, clip | **S**: needs a one-vertex-slice walk; main has only retained-pair slices |
| reward | direct: `C_b 2^{-p}` at same `u`, rank `< r`; product: `≤ K^{1/4}…D(F,F̂) + (K_c b_l/b_u)^{1/4}‖W-Ŵ‖_l`; `lag` pays `D₀` | **S** |
| compression generic restatement | 2.6(a)–(c) | **S** (proof exists for one instance on main) |
| one-start endpoint | `retained_vertex_tail_le` + `sub_hierarchyReward_le_radix` | **M** + **S** |
| roles and suffixes | source/terminal/midpoint distinct at every nested call; three roles suffice by permutation | **B**: main's `RoleProfile` is per request; I did not write the role rotation out |

No kind is believed open *mathematically*. The gap is one generic compression theorem and bookkeeping.

## 5. Shortening attempts

**5.1 Keep RAW tasks, repair by weights. Impossible (P, for the accounting).**
Let `e_t(k,r)` be any bound on `log₂` error for kinds N(ormalized), P(rep), I(raw, matrix units, ordinary norm) at terminal exponent `k`, and let each
edge gain at most `g` (rank, constants). The accounting requires `e_P(k) ≥ e_I(k)+4k-g`; `e_I(k) ≥ e_N(j)-4j-g` for `j ≤ k`;
`e_I(k) ≥ e_N(j)-4j+(j-k)-g` for `j ≥ k`; `e_N(k) ≥ e_P(k)-g`. Composing: `e_N(k) ≥ e_N(j)+4(k-j)-3g` (coarse), `e_N(k) ≥ e_N(j)-3(j-k)-3g` (fine).
A round trip `k→j→k`, `j<k`, forces growth `(k-j)-6g > 0` per few ranks once `k-j > 6g`, *for every choice of kind- and rate-dependent weights*
(they cancel around the loop). The copyBin/bin tasks of successive stages realize such trips. With the rooted relative metric the composite costs are `h/4` and
`3h/4`, and any weight strictly between works; `1/2` is the symmetric choice. For `s=2` the interval is empty, so `s>2` is needed. Caveats: this refutes the *accounting*,
not every estimator with a RAW layer; for correction tasks alone (`a=l`, coarse trips bounded by `pad`) giving RAW an extra weight `4k` is consistent, which is why bounded-rate
cases worked in #1721.

**5.2 Drop the gate from the mathematics. Works (P, 2.9).** Saves nothing large; removes the availability case analysis that stalled #1721. I keep `p ≤ 0 → 0`
because the machine will need some cut.

**5.3 Replace `homogeneousLoss` by Minkowski (2.2, 2.3). Works (P).** Replaces about 150 lines of `RootError.lean` plus the contraction parts of `ConditionalProductMean`
and `ProductError`; constants drop from 2048 and 16384 to 1 and 8 (fourth powers).

**5.4 One deterministic envelope `B = Σ_i 2^{-d_i}e_i`. Works (P, (2.6)).** Removes the group count and, with it, main's `FiniteEnvelope`, `CommonEnvelope`, `*Payment` files.

**5.5 Remove `copyBin` by feeding `D_l`'s raw row straight into `bin` of stage `l+1`. Fails.** The row function becomes `φ(r̂(x)·v)`. Relative error in `r̂` is payable
(`(b_l/b_a)^{1/4}`), but compression needs sensitivity thresholds uniformly bounded; here they are `e/r` with `r` down to `0`, and the sentinel step
(paper Lemma 8.3: entries above a fixed `L₁` are saturated) breaks. Works only for the primary copy (`r_0=1`).

**5.6 Remove the second compressed channel by averaging the preparation after an endpoint has been selected. Works for accuracy (S), fails for space (B).** Accuracy needs only
`N|c(q)^{-1/4}-c(q̂)^{-1/4}| ≤ R₀|q-q̂|` on `≤ 2K` entries. But a frame holding `Θ(d)` bits of walk word would have to re-query the finished first channel of the *same* task
(slack 1), and the retained bits no longer telescope. This is the paper's remark that assembly "does not launch another averaging operation".

**5.7 Remove preparations by gates `R^{(K_j)}`, `K_j = 2^{cj}`, tied to the slack group. Fails.** The truth `1_Y k(d)` is the limit and `O(d)`-bit ports are affordable, but the
level-`j` difference lives on a rare event (probability `≈2^{-cj}`) *correlated with the child error*. Only deterministic mean errors get the rarity factor
(`HeavyCountRarity.lean:78`). Without it, `min(2^{-4p+4c'd}, 2^{-cd})` peaks at `2^{-4p·c/(c+4c')}`: a constant factor in the exponent lost per rank.

**5.8 Drop the incoming gate, use the deterministic column count. Fails.** Source release needs the cap pointwise in `σ`, since `F̂`'s support is correlated with the right error;
the expected count does not suffice.

**5.9 Treat vectors as diagonal tables** (Ext does). Works, saves one copy of 2.4–2.5; but it needs one-vertex slices anyway. **S**

**5.10 `s=3`.** Interval `(1/3,2/3)`, but no fourth-moment lemma is reusable. Not worth it.

## 6. Lean skeleton and estimates

Not compiled. Existing names are used where known; `GridTask` geometry (roles, suffixes) elided.

```lean
namespace Cslib.LogSpaceEstimation
/-- Kinds of sparse row tables; there is no constructor for a raw matrix. -/
inductive RowKind (T m : ℕ) | bin | copyBin (j : Fin (m+1)) | pilotCorr (i : Fin T) | corr (i : Fin T) | score (i : Fin T)
inductive Phase | prep | main
structure RowTask (T m : ℕ) where (stage u a t : ℕ) (kind : RowKind T m) (phase : Phase)
inductive VecKind (T : ℕ) | detector (i : Fin T) | reward
structure VecTask (T : ℕ) where (stage u : ℕ) (kind : VecKind T)

structure Constants (HP : FourthRootHierarchyParams 16 1 16 32 8) where
  ζ : ℝ; floor : ℝ; rootCap : ℝ; Cb : ℝ; roles : ℕ; walk : ℕ; A : ℕ   -- + the inequalities of 1.4, in order
theorem Constants.nonempty (HP) : Nonempty (Constants HP)

def RowTask.rank / VecTask.rank : … → ℕ                      -- 1.3
noncomputable def allowance (c) (M a u r : ℕ) : ℝ := 2 ^ (-precision 16 c.A M r (rate a) (rate u))
structure Estimates (Ω V) where (row : RowTask … → Ω → V → V → ℝ) (vec : VecTask … → Ω → V → ℝ)
structure Line (Ω V) where (seq : ℕ → Ω → V → V → ℝ) (account : V → V → ℝ) (scale : ℕ)
noncomputable def lines (E : ℕ → Estimates Ω V) (M : ℕ) (τ : RowTask …) : List (Line Ω V)
noncomputable def step (c) (E : ℕ → Estimates Ω V) (M : ℕ) : Estimates Ω V     -- zero unless 0 < precision
noncomputable def estimate (c) : ℕ → Estimates Ω V                              -- Nat.strongRec, uses E m for m < M

structure Trusted (c) (M : ℕ) (E : Estimates Ω V) : Prop where
  row : ∀ τ, τ.Ready M → Sparse c τ (E.row τ) ∧
    rootDistPow 4 N (rate τ.u) X Y (truth τ) (E.row τ) ≤ (c.Cb * allowance c M τ.a τ.u τ.rank) ^ 4
  vec : ∀ τ, τ.Ready M → (∀ σ x, E.vec τ σ x ∈ Set.Icc 0 1) ∧
    vertexNormPow 4 N (rate τ.u) X (fun σ x => truthVec τ x - E.vec τ σ x) ≤ (c.Cb * allowance …) ^ 4

/-- 2.2 -/ theorem min_one_div_le_root {H H' D κ : ℝ} … : min 1 (|H-H'|/(1+D)) ≤ 32*κ*|H^(4⁻¹:ℝ) - H'^(4⁻¹:ℝ)|
/-- 2.3 -/ theorem rootDistPow_rowSliceMean_le : rootDistPow 4 N u X Y (fun _ => rowSliceMean X Y F) (fun _ => rowSliceMean X Y F') ≤ rootDistPow 4 N u X Y F F'
/-- 2.4–2.5 -/ structure Line.Paid (c) (M τ) (ℓ : Line Ω V) : Prop      -- zero, mean, difference
theorem Line.Paid.ofChild / .product / .neg / .copy / .preparation
/-- (2.5),(2.6) -/ theorem prefix_envelope, prefix_noise
/-- 2.6 -/ theorem RowFunction.compression_rootDist_le (H : RowFunction) …   -- generic, replaces two instances
/-- 2.7 -/ theorem assembly_rootDist_le
/-- 2.8 -/ theorem normalization_step (hM : 0 < M) (h : ∀ m < M, Trusted c m (E m)) : …
theorem trusted_estimate (M) : Trusted c M (estimate c M)
```

Estimates (new lines; low confidence, one data point: Ext's five mathematical files are 8,933 dense lines):

| Part | Lines |
|---|---|
| Tasks, rank, readiness, constants, truth tables | 1.0–1.5k |
| 2.2–2.5, schedule, envelope | 1.0–1.5k |
| Generic compression (2.6), reusing `RowCompression` | 2.0–3.0k |
| Lines: direct, negative, product, copy, preparation, detector, reward | 2.0–3.0k |
| Assembly, sparsity of computed tables | 0.5–0.8k |
| Roles, suffixes, one-vertex walk | 0.8–1.5k |
| Induction and one-start endpoint | 0.5–0.8k |
| **M4 total** | **8–12k** (plan: 10–16k) |
| P2 Lean draft (tasks, 2.2–2.8, compression as an explicit goal) | 2–3k |

Consumed: `RootMetric/*`, `EstimatorPrecision`, `EstimatorSchedule`, `FineOmission`, `SourceRelease`, `ProductError` (or 5.3), `FineProductMean`,
`TrueSampleMeans`, `CorrectionAtom`, `StochasticAtom`, `HierarchyCutoffs`, `HierarchyRankEnvironment`, `RowCompression/*`, `HeavyCountRarity`, `CopyStage`,
all exact-hierarchy files.
Superseded once the replacement lands: RAW layer and its payments (`HierarchyEstimated*`, `HierarchySigned*`, `HierarchyRaw*`, `HierarchyChild*`,
`HierarchyCorrectionRawStability`, `HierarchyAccess` raw requests, `SignedResidualBins`), `InitialPilot*` (1.7k), `*Tasks`/`*Recipe*` except `DenseRowRecipes` cutoffs,
in `NormalizedAtomRows/` the payment half (`CommonEnvelope, First*, Second*, *Payment, MeanBias, Request*, *Reserve*`), and after the generic theorem
`PolynomialAtomRows/` + `PolynomialAtomCompression` (about 1k). I did not audit importers file by file. The plan's "19k reused" looks reasonable; I did not recount it.

## 7. What would refute the approach

1. **2.6 generic compression fails for a needed `φ`.** Most likely place: dense bins at scale 0 (top clip) or the copy share `s_j` near its transition. Smallest test: prove
   `sharp_compression` (`NormalizedAtomRows/Sharp.lean:290`) for `boundedRoutedBinCutoff`.
2. **Determinism of `μ`.** If a machine-level device (salts, frozen roles) leaves a coordinate outside the walk, `e_i` is random and rarity fails.
3. **Roles.** A nested product needing a fourth simultaneously conditioned role, or a role reused so that the truth identity's independence fails. Not checked beyond depth one.
4. **Detector/reward vectors**: one-vertex-slice contraction is missing on main (expected from the same component walk; **B**).
5. **Space**: `λ ≈ 2·10^9` and `compatibleCapacity = (K+1)2^{64d}` are constants in `O(d)`, harmless asymptotically, but any bound proved by evaluation is out of reach.
6. The truth identity needs `q ≥ 1/2` where `φ g₀ ≠ 0`; the margins for the *generic* kinds (bins use `1/2`, not `θ`) must fit one `K`. Finite list, not checked numerically.

## 8. What I verified, and what I did not

Verified by hand: 2.2–2.5, the PREP→main bound and (2.6) in 2.6, 2.7, 2.8 *from* the compression theorem, 2.9, 5.1, 5.3, 5.4. Checked by script: 2.2, 2.3, product and decoder
inequalities on random data (no violation; worst ratios 0.09, 1.00, 1.00, 0.59), all scalar payments of 2.4–2.6, ranks, section 3. Read on main: the statements cited **M**; not their proofs. Read in Ext:
`EstimatorBounds`, `HierarchicalEstimator` (most), part of `EstimatorOperations`; its compression file was not read. Not done: any Lean; the proof of the generic compression theorem; role bookkeeping; detector and reward details;
checking that `NormalizedAtomRows/Sharp` lifts to dense bins. I re-used Ext's rank numbers and its idea of making the trivial bound serve closed tasks; both are cited above.
