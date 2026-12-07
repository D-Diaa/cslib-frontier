# Cryptography Instructions (`CslibFrontier/Crypto/`)

Local area guide supplementing root [AGENTS.md](../../AGENTS.md),
[policy/statements.md](../../policy/statements.md#security-theorems), and
[manual/workflows/probabilistic-workflows.md](../../manual/workflows/probabilistic-workflows.md)
(which own probability notation, `pmf_norm`/`pmf_swap`/`supp_cases`, until-bad/ROM, strict-PPT
sampling, `realize_ppt`, encoding rules, and pre-PR security audits). Keep this file under 8 KB
(`scripts/check_hygiene.py`); link to `policy/` and `manual/` rather than restating them.

## Concrete `(t, q, ε)` Bounds and Cost Models (#4088, #11047, #2205)

- **Concrete lemma beneath asymptotic headlines:** Alongside the asymptotic security theorem
  required first by [policy/statements.md](../../policy/statements.md#security-theorems), prefer
  proving an explicit concrete `(t, q, ε)` resource/advantage lemma in
  [Game/Concrete.lean](Game/Concrete.lean) (plus [Game/AttackResources.lean](Game/AttackResources.lean)
  when tracking multi-coordinate resources) and deriving the asymptotic headline from it so nothing
  is proved twice (unless a purely asymptotic barrier or existing existential-PPT API precludes it).
- **Cost layer selection:** Match the concrete resource model to the claim—query bounds in
  [Game/Concrete.lean](Game/Concrete.lean) and
  [Oracle/LimitQueries.lean](../Languages/Probabilistic/Oracle/LimitQueries.lean), explicit
  halting-TM time bounds in [Game/Concrete.lean](Game/Concrete.lean),
  [Probabilistic/Time.lean](../Computability/Probabilistic/Time.lean), and
  [Oracle/Time.lean](../Computability/Probabilistic/Oracle/Time.lean), or Oracle Word-RAM in
  [WordRAM/Oracle.lean](../Computability/WordRAM/Oracle.lean) (#11062, #11047).
- **`CostedIR` is proof-side only (#2205, #11047):** Compile `CostedIR` behind canonical
  `Cslib.WordRAM` / `WordRAM.Oracle`; never expose `CostedIR` types or cost annotations in public
  cryptographic or UC theorem statements.
- **Preserve `let`-sharing:** Avoid blindly zeta-inlining computed `let` bindings—duplicating a
  subterm silently multiplies concrete step and oracle-query counts.

## Area Pointers

- **Probabilistic proofs, strict-PPT tactics, and audits:**
  [manual/workflows/probabilistic-workflows.md](../../manual/workflows/probabilistic-workflows.md)
  (start with
  [Certify strict PPT and UC oracle handlers](../../manual/workflows/probabilistic-workflows.md#certify-strict-ppt-and-uc-oracle-handlers);
  `scripts/check_tactic_adoption.py` flags manual `ComputableInPolyTime.{comp,prod,fst,snd}`
  combinator chains in files that do not import the PPT tactics).
- **Cross-module opaque encodings:** Non-`@[expose]` encoding `def`s are opaque across `module`
  boundaries; export a 1-line `DFunLike.ext` equation in the defining module and `rw` before
  calling `realize_ppt`.
- **Assumptions and faithful headlines:**
  [policy/statements.md](../../policy/statements.md#security-theorems) and
  [assumptions.md](../../manual/programs-crypto-and-probability/assumptions.md).
