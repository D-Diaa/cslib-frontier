# Cryptography Instructions (`CslibFrontier/Crypto/`)

Local operational guide for `CslibFrontier/Crypto/` (supplementing root
[AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md), and
[manual/workflows/probabilistic-workflows.md](../../manual/workflows/probabilistic-workflows.md)).
Keep this file under 8 KB (`scripts/check_hygiene.py`); link to `policy/` and `manual/` for full
rules rather than duplicating them.

## 1. Concrete `(t, q, ε)` Bounds and Asymptotic Corollaries

Alongside the asymptotic headline required first by
[policy/statements.md](../../policy/statements.md#security-theorems), prefer proving an explicit
concrete `(t, q, ε)` resource/advantage lemma underneath and deriving the asymptotic statement as a
corollary (#4088, #11047) so nothing is proved twice (unless a purely asymptotic barrier or
existing existential-PPT API precludes it):

- **Concrete game & reduction layer ([Game/Concrete.lean](Game/Concrete.lean)):** State explicit
  advantage / success bounds with `Game.IndistinguishableWithin` and `Game.SuccWithin`, compose
  reductions with `.of_reduction` (mapping target resource budget `r` to source budget `mapRes n r`),
  and record componentwise static/online costs in [Game/AttackResources.lean](Game/AttackResources.lean)
  (`InstalledArtifact`, `AttackResources`, `OnlinePhaseLedger`) when tracking multiple resource
  coordinates.
- **Concrete-to-asymptotic bridges (avoid proving twice):** Derive `Game.Indistinguishable` directly
  from concrete bounds via `IndistinguishableWithin.indistinguishable`,
  `Game.Indistinguishable.of_queryBounded`, `of_queryBounded_real`,
  `of_birthday_queryBounded_real`, `of_queryBounded_reduction`, `of_timeBounded`, and
  `of_timeAndQueryBounded` instead of unpacking `hadversary.query_bounds` into polynomial schedules
  by hand.
- **Computational cost model:**
  - Statistical / query-only bounds: `WithinQueries` ([Game/Concrete.lean](Game/Concrete.lean)) /
    `ProbOracleComp.IsQueryBounded` (and
    [Oracle/LimitQueries.lean](../Languages/Probabilistic/Oracle/LimitQueries.lean) `limitQueries`
    to enforce hard query caps without writing custom counter handlers).
  - Explicit halting TM bounds: `WithinTime`, `WithinOracleTime`, and `WithinTimeAndQueries` in
    [Game/Concrete.lean](Game/Concrete.lean), plus
    [Probabilistic/Time.lean](../Computability/Probabilistic/Time.lean) (`ComputesInTimeOn`,
    `ComputesInTime`) and [Oracle/Time.lean](../Computability/Probabilistic/Oracle/Time.lean)
    (`ComputesOracleInTimeOn`, `ComputesOracleInTimeAndQueriesOn`).
  - Realistic RAM step + marshalling costs: **Oracle Word-RAM**
    ([WordRAM/Oracle.lean](../Computability/WordRAM/Oracle.lean), #11062 / #11047).
  - **`CostedIR` convention (proof-side only, #2205):** Under active Word-RAM conventions (#2205,
    #11047), keep `CostedIR`, `Expr.cost`, and `Comp.cost` proof-internal and compile behind
    canonical `Cslib.WordRAM` / `WordRAM.Oracle` rather than exposing them in public cryptographic
    or UC theorem statements.
  - **Preserve `let`-sharing:** Do not blindly zeta-inline computed `let` bindings—duplicating a
    subterm silently multiplies concrete step and oracle-query counts.

## 2. Asymptotic Strict-PPT Certification Ladder

When certifying `ComputableInPolyTime`, `IsPPTOn`, `IsPPT`, `IsOraclePPTOn`, or `IsOraclePPT`, do
**not** hand-chain `.comp`/`.prod`/`.fst`/`.snd`/`sumElim` ladders (multi-step
`ComputableInPolyTime.{comp,prod,fst,snd}` chains in files not importing the tactics are flagged by
`scripts/check_tactic_adoption.py`):

1. **Try `realize_ppt [def₁, …]` first** ([Tactic/RealizePPT.lean](../Tactic/RealizePPT.lean)):
   syntax-directed, deterministic, preserves eligible `let`-sharing, lowers product/`Option`/`Sum`
   matches via [Tactic/OptionMatch.lean](../Tactic/OptionMatch.lean) and
   [Tactic/SumMatch.lean](../Tactic/SumMatch.lean), and dispatches `@[fun_prop]` heads
   (`enc_structure`, `enc_inductive`, `WordPort.isOraclePPTOn_netCall`).
2. **Fall back to `ppt` / `polytime` or a `.congr` / `.of_eq` semantic hop** to a clean normal form
   before `realize_ppt`. Use [Oracle/Combinators.lean](../Computability/Probabilistic/Oracle/Combinators.lean)
   (`IsOraclePPTOn.{of_eq,seq,map_discard,optionElim,sumElim}`),
   [PPT/Cases.lean](../Computability/Probabilistic/PPT/Cases.lean) (`IsPPTOn.optionElim`), and
   `IsOraclePPTOn.run_interpret_preprocess_open` for stateful handler substitution.
3. **If a reusable primitive is missing**, add a `@[fun_prop]` lemma or tactic branch in a
   low-fan-in module (`< 500` importers) rather than building one-off manual combinator proofs.
4. **Always cap oracle replies:** Raw `ProbOracleComp.query` is uncharged and rejected by
   `IsOraclePPTOn`; wrap with `List.take (limit …) <$> ProbOracleComp.query …`.

## 3. Game-Hop, Until-Bad, ROM, and Sampling Toolkit

| Need | Preferred Tool / Module | Avoid |
|---|---|---|
| Normalize `ProbComp.eval` / `runWith` | `simp only [pmf_norm]` / `simp only [runWith_norm, pmf_norm]` | Manual `PMF.bind_bind` / `PMF.bind_map` chains |
| Reorder independent draws / game hops | `pmf_swap`, `pmf_hoist`, `peel_binds`, `game_trans` | Hand `PMF.bind_comm` + `congrArg` |
| Invert `x ∈ m.support` | `supp_cases h [defs]` / `simp only [supp_norm]` | Manual `PMF.mem_support_bind_iff` unpacking |
| Identical-until-bad hops (#4088) | [UntilBad/Flag.lean](../Languages/Probabilistic/UntilBad/Flag.lean) (`ProbOracleComp.IdenticalUntilBad`, `identicalUntilBad_withBadFlag`) | Hand `sumHandler` / `StateT (σ × Bool)` boilerplate |
| Random-oracle programming & birthday (#4088) | [CloseTo/RandomOracle.lean](Game/CloseTo/RandomOracle.lean) (`closeTo_run_interpret_memoize_cons`, `advantage_lazyProgramHandler_overwriteProgramHandler_choose_two_le`) | Re-proving `q.choose 2 / |Digest|` per scheme |
| Query-budgeted oracle runs (#4088) | [Oracle/LimitQueries.lean](../Languages/Probabilistic/Oracle/LimitQueries.lean) (`OracleComp.limitQueries`) | Duplicating counter `StateT ℕ` wrappers |
| Negligibility & length/cast arithmetic | `negligible`, `enc_len`, `cast_linarith` / `cast_nlinarith` | `push_cast; linarith` boilerplate |
| Strict-PPT sampling | `BitString.sampleList`, `RejectionSampling` (`sampleBlockTrials`/`sampleBlockCapped`), `IntBox` (`sampleIntBox` + `CloseTo`) | Claiming `ProbComp.uniform (Fin q)` is strict-PPT for non-dyadic `q` |

## 4. Statements, Encodings, and Pre-PR Audits

- **Public statement conventions:** Named advantages in `ℝ≥0` (`Game.advantage` /
  `Experiment.advantage`); standalone probabilities as `Pr[e] : ℝ`; uniform draws as `$ᵗ α`; exact
  hops as `ProbComp.eval G₁ = ProbComp.eval G₂`. Keep `ℝ≥0∞` masses internal.
- **Encodings:** Use `enc_structure` / `enc_inductive`, `encSilentOption` (for empty-word `none`),
  and documented reducible `abbrev`s for compound encodings used in ≥ 3 public declarations. Across
  `module` boundaries, non-`@[expose]` encoding `def`s are opaque—export a 1-line `DFunLike.ext`
  equation in the defining module and `rw` before `realize_ppt`.
- **Faithful headlines (no `(iv)` stand-ins):** Every reduction, simulator, extractor, and hybrid
  must be an explicit program with a proved efficiency witness—never assume efficiency or behavior
  of a constructed object. Register every hardness assumption in
  [assumptions.md](../../manual/programs-crypto-and-probability/assumptions.md) with a checked
  source locator and a non-vacuity/insecure-instance test.
- **Hygiene & audits before PR:** Term-mode `def`s (no `def … := by`), no `TimeM`, no unjustified
  `import all` or `maxHeartbeats` bumps. Run `scripts/check_tactic_adoption.py`,
  `scripts/check_hardness_assumptions.py`, `scripts/check_security_premises.py`, and
  `scripts/check_reduction_witnesses.py` on changed modules.
