/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Write-only logging projection for `OracleComp.interpret`

Augmenting a memoryless probabilistic oracle with a write-only state update (such as recording
queried inputs in a log) does not change the output distribution of an adaptive oracle computation.

## Main results

* `Cslib.OracleComp.map_fst_run_interpret_log`: marginalizing out a write-only state update recovers
  the direct memoryless interpretation.
-/

public section

namespace Cslib.OracleComp

universe u v

/-- Recording a write-only state that the replies never read does not change the result
distribution. -/
theorem map_fst_run_interpret_log {ι : Type u} {spec : OracleSpec.{u, v} ι} {α State : Type v}
    (oracle : (q : ι) → PMF (spec q)) (update : ι → State → State)
    (program : OracleComp spec α) (s : State) :
    ((interpret (m := StateT State PMF) (fun q st => (oracle q).map (·, update q st))
      program).run s).map Prod.fst = interpret oracle program := by
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    rw [run_interpret_pure, interpret_pure, Probability.PMF.monad_pure_eq_pure,
      Probability.PMF.monad_pure_eq_pure, PMF.pure_map]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    dsimp only [StateT.run]
    simp only [PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun a => ih a _)

end Cslib.OracleComp
