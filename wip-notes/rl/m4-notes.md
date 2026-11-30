# M4 working notes (not for main)

State of `CslibFrontier/Computability/LogSpaceDerandomization/Estimator/` (all proved, standard axioms):
- `LineError`: `maskDensity`, `lineScale P a k` (= `car`), `lineOffset a k = 4(a-k)`, `lineConst`, coarse and fine case of the
  mean in one lemma on `Environment P J` with `retainedMask`; `Admits M h m` (budgets a line reads), `Pays M h δ E`.
- `RowStep`: `RowFrame` (roles, exponents `u a t`, suffixes), walks and gap, `RowLine`, `rowState`, `rowTable`, `trueRowTable`,
  `rowTable_rootDistPow_le` (one row step, any `RowFunction`, hence also scores/preparations on the same `rowState`).
- `Payment`: `allowance A M r a u`, `Open`, `pays_allowance` (includes cost `2^(u-u')` of the source), `allowance_le`.
- `ProductLine`: `productTable l Z F B` (midpoint scale included), range, support, error.
- `Narrow`: `columnGate`, `rootDistPow_narrow_le` (incoming gate and multiplier).
- `VectorStep`: vectors are one-column tables (terminal exponent 0 = full mask), `vecEstimate`, its error.

Decisions for the rest:
1. Everything lives on `ZMod P` (`N := P`). The exact hierarchy is defined on `ZMod P` with the canonical channel
   `FrameChannel P 4 1` (no role, empty suffix), stage matrix zero outside `x.val < n D^l`. One transport lemma shows it is
   the extension by zero of `hierarchy` on `Fin (n D^l)` (needed for the endpoint and for nonnegativity, row mass, entries).
2. Lines of all scales `k ≤ roof` are in the list; those with `scaleCutoff ≥ M` are read at budget 0 only, where every estimate is 0.
   The entries below `rate roof` need one deterministic tail line at exponent `roof` per term: truth
   `1[Y_roof y] * tail x y / rate roof`, estimate 0, root distance O(1), paid since `a + M ≤ roof` gives `|h| ≥ 4M`.
3. The detector number is conditioned on `Y(y)` (main's `columnDetector`), so a detector is a vector whose frame has the
   terminal role of its scores as source role.
4. Copy line: symbols `x = D x' + i` by natural digits; table `r_i(x') B(x', y')` with suffix `i :: ss`; `D^2` lines per scale.
5. Closed tasks (`¬ Open`) return 0; `one_le_allowance` makes their error trivial. Estimates at budget 0 are 0.
6. Multipliers and copy weights are `f (max of detectors)` with `f` = γ or κ.

Order: exact hierarchy on `ZMod P` -> truth tables and account identities -> copy line -> tasks, ranks, `est` -> induction -> endpoint.
Not needed for P2, open: tour body computability (`feat/rl-predecessor-tour`), E4.

Progress (after the list above): `Extend` (extension of matrices by zero, commutes with detectors, pilot, corrections, residual),
`Exact` (`HierarchyBase`, `stage`, `resid`, `pilotVec`, `stage_bounds`, `stage_succ` by `parent`/`symbol`), `Truth` (`prepTruth`,
`mainTruth`, `trueRowTable` form, `lineScale_mul_mean_mainTruth`), `NarrowTruth` (`narrowPrep`, `narrowTruth`, `NarrowLaw`,
`mean_narrowTruth`, `lineScale_mul_mean_product`), `CopyLine` (`copyTable`, error, mean), `TailLine` (account, error, payment).
Next: reassembly of the raw row (`sum` of bins + tail = matrix);
row function instances (bin, copy bin, score, prep, aux); tasks and ranks; `est`; induction; endpoint.
