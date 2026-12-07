# Universal Composability Instructions (`CslibFrontier/Crypto/Protocols/UC/`)

UC-specific guide supplementing [CslibFrontier/Crypto/AGENTS.md](../../AGENTS.md),
[manual/workflows/probabilistic-workflows.md](../../../../manual/workflows/probabilistic-workflows.md#certify-strict-ppt-and-uc-oracle-handlers),
and [manual/workflows/uc-tcb-audit.md](../../../../manual/workflows/uc-tcb-audit.md). Keep this file
under 8 KB (`scripts/check_hygiene.py`).

## 1. Security Layers & Concrete Runtime Conventions

Distinguish the UC layers explicitly in names, docstrings, and PR descriptions:

- **Call-bounded statistical layer ([Emulation.lean](Emulation.lean)):** `EmulatesWithin` /
  `RealizesWithin` / `Emulates` / `Realizes` bound oracle and coin calls (`Machine.IsBounded`,
  `Environment.PolyBounded`) with unbounded local computation. For statistical machine replacement,
  reuse [MachineClosenessConcrete.lean](MachineClosenessConcrete.lean),
  [DistributedConcrete.lean](DistributedConcrete.lean), and [SFEConcrete.lean](SFEConcrete.lean).
- **Computational word-port strict-PPT layer ([Computational.lean](Computational.lean)):**
  `Computational.EmulatesOn` and `Computational.Witness` quantify over uniform strict-PPT
  adversaries, environments, and samplers under explicit endpoint `Profile.{adversary,tester}`
  predicates (`AdversaryCap`, `ParentCap`, `PKEReplyFit`, `CRSCommitReplyFits`, etc.).
- **Concrete runtime conventions (#11047, #10823, #2205):** Alongside the asymptotic `EmulatesOn`
  theorem required first by
  [policy/statements.md](../../../../policy/statements.md#security-theorems), prefer proving an
  explicit concrete `(t, q, ε)` reduction lemma underneath and deriving the asymptotic statement
  via explicit query/time/Word-RAM budgets where supported. Keep new composition-core APIs
  compatible with active additive-first unification (#10823) and machine-model-polymorphic
  resource budgets (#11047), and keep `CostedIR` proof-side only (#2205).

## 2. Ports, Codecs, and `realize_ppt` Handlers ([PortCodec.lean](PortCodec.lean))

- **Generate codecs, never hand-write tuple projections:** Use `dec_structure`, `dec_inductive`,
  and `port_equiv` to derive encodings, sum equivalences, and total `Decoder`s. Assemble ports and
  state codecs with `WordPort.ofDecoder`, `WordPort.ofEquiv`, and `WordCodec.ofDecoder`.
- **Standard 1-line certificate hooks:**
  - `PPTCertificate.normalize`: `WordCodec.computable_normalize_ofDecoder D`.
  - Lowered network queries (`ProbOracleComp.lowerWith (WordInterface.net port) lim (queryNet q)`):
    `WordPort.isOraclePPTOn_netCall` is `@[fun_prop]` and dispatched automatically by `realize_ppt`.
- **Certifying `PPTCertificate.handle`:** Write clean typed handlers, then prove
  `IsOraclePPTOn` via `realize_ppt [step_def]` (leveraging `sum_match_to_elim`,
  `option_match_to_elim`, `IsOraclePPTOn.{optionElim,sumElim}`, and `let`-sharing). When a port's
  `.query`/`.reply` is a non-`@[expose]` `def` from `Ports.lean`, add a 1-line `DFunLike.ext`
  equation in `Ports.lean` and `rw` before calling `realize_ppt`.

## 3. UC Composition Certificate Selection ([PPT/Composition.lean](PPT/Composition.lean))

Pick the weakest matching simulator-composition rule for `(compSim S A).IsPPT`:

- `PPTCertificate.isPPT_comp_of_replyBounded_boundedState` (or `_nongrowing`): callee replies are
  uniformly length-bounded across **all** decoded states (`IsReplyBounded`) and state growth is
  bounded.
- `PPTCertificate.isPPT_comp_of_steady`: callee state grows steadily with request sizes.
- `PPTCertificate.isPPT_comp_of_stepRel`: reply and state bounds hold only along a reachable step
  relation (e.g., `DHKeyExchange`).

**Off-invariant state sanitization pitfall:** `IsReplyBounded` quantifies over *every* decoded
state word, including malformed off-invariant states that an honest run never produces. Sanitize or
reject malformed states in simulators before reading variable-length fields (see
`not_isReplyBounded_padSimWith` in
[OTPSecureChannel/Certificates.lean](Constructions/OTPSecureChannel/Certificates.lean)).

## 4. Construction Layout & TCB Audit

Keep constructions split cleanly into `Defs` / `Ports` / `Certificates` (or `SimStep` +
`SimBounds`) / `Realize` (or `Security`), state `Profile.adversary` and `Profile.tester`
restrictions upfront (providing a dummy-adversary witness where testers are restricted), and verify
every headline theorem against the [UC TCB Audit Checklist](../../../../manual/workflows/uc-tcb-audit.md)
plus `#print axioms`.
