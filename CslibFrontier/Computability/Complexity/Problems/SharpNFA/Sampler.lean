/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpNFA.Basic
public import CslibFrontier.Languages.Probabilistic.Rational

/-!
# A capped word-counting sampler for binary automata

A layer retains sample lists and thinning rates for each state. A word extension is assigned to
its first eligible predecessor before the normalization draw, so its two distinct extensions do
not share that draw. This changes Algorithms 2 and 4 of [MeelDeColnet2025, pp. 9–10].
The program supplies an executable probability model for the sampler.
Approximation and machine-time bounds are tracked in cslib-frontier #9669.
-/

public section

namespace Cslib.Complexity.SharpNFA

/-- Per-run sample and median parameters. -/
structure SamplerParameters where
  /-- Number of replicas per batch. -/
  batchSize : ℕ
  /-- Number of batches. -/
  batches : ℕ
  /-- Abort once the cumulative size of the stored samples reaches this cap. -/
  sampleCap : ℕ

private structure StateSamples where
  rate : ℚ
  replicas : Array (List (List Bool))

private def emptySamples : StateSamples := ⟨1, #[]⟩

private def median (values : List ℚ) : ℚ :=
  (values.mergeSort (· ≤ · : ℚ → ℚ → Bool))[values.length / 2]?.getD 0

private def candidates (x : Instance) (j : Fin x.states) (prev : Array StateSamples)
    (r : ℕ) : List ((List Bool) × ℚ) :=
  (List.finRange x.states).flatMap fun i =>
    let source := prev[i.val]?.getD emptySamples
    (source.replicas[r]?.getD []).flatMap fun w =>
      [false, true].filterMap fun b =>
        if x.predecessor (x.reachable w) b j == some i then
          some (w ++ [b], source.rate)
        else none

/-- Retain each eligible extension with a fresh rational coin of rate `rho / prior`
clamped to the unit interval. -/
def normalize (rho : ℚ) (extensions : List (List Bool × ℚ)) :
    ProbComp (List (List Bool)) :=
  extensions.filterMapM fun (w, prior) => do
    let keep ← ProbComp.bernoulliRat (rho / prior)
    pure (if keep then some w else none)

/-- On two candidates, the probability of retaining both is the product of their individual
coin probabilities. In particular, two extensions of one prefix use separate draws. -/
theorem normalize_two (rho p p' : ℚ) (w w' : List Bool) :
    ProbComp.evalRat (normalize rho [(w, p), (w', p')]) [w, w'] =
      ProbComp.evalRat (ProbComp.bernoulliRat (rho / p)) true *
        ProbComp.evalRat (ProbComp.bernoulliRat (rho / p')) true := by
  have h : normalize rho [(w, p), (w', p')] = (do
      let a ← ProbComp.bernoulliRat (rho / p)
      let b ← ProbComp.bernoulliRat (rho / p')
      pure ((if a then [w] else []) ++ (if b then [w'] else []))) := by
    simp only [normalize, List.filterMapM, List.filterMapM.loop, bind_assoc, pure_bind]
    congr 1
    funext a
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      List.nil_append, List.cons_append]
    all_goals
      congr 1
      funext b
      cases b <;> rfl
  rw [h, ProbComp.evalRat_bind, Fintype.sum_bool]
  simp [ProbComp.evalRat_map]

private def sampleState (x : Instance) (params : SamplerParameters) (prev : Array StateSamples)
    (j : Fin x.states) : ProbComp StateSamples := do
  let rho := (List.finRange x.states).foldl (fun rate i =>
    if x.transition i false j || x.transition i true j then
      min rate (prev[i.val]?.getD emptySamples).rate else rate) 1
  let staged ← (List.range (params.batchSize * params.batches)).toArray.mapM fun r =>
    normalize rho (candidates x j prev r)
  let totals := (List.range params.batches).map fun b =>
    ((List.range params.batchSize).foldl (fun acc r =>
      acc + (staged[b * params.batchSize + r]?.getD []).length) 0 : ℕ)
  let middle := median (totals.map fun n => (n : ℚ))
  let rate := if middle = 0 then rho else min rho (rho * params.batchSize / middle)
  let samples ← staged.mapM fun batch =>
    batch.filterM fun _ => ProbComp.bernoulliRat (rate / rho)
  pure ⟨rate, samples⟩

private def sampleLayer (x : Instance) (params : SamplerParameters)
    (prev : Array StateSamples) (total : ℕ) : ProbComp (Option (Array StateSamples × ℕ)) :=
  (List.finRange x.states).foldlM (fun result j =>
    match result with
    | none => pure none
    | some (acc, oldSize) => do
      let next ← sampleState x params prev j
      let size := next.replicas.foldl (fun s ws => s + ws.length) oldSize
      pure (if size ≥ params.sampleCap then none else some (acc.push next, size)))
    (some (#[], total))

/-- One capped execution of the estimator with independent draws for distinct extensions.
A cap breach or an empty accepted slice returns zero. -/
def runCore (x : Instance) (params : SamplerParameters) : ProbComp ℚ := do
  let count := params.batchSize * params.batches
  if count ≥ params.sampleCap || !x.reachableAtLength x.length x.accept then return 0
  let init := (List.finRange x.states).toArray.map fun i =>
    if i = x.start then ⟨(1 : ℚ), Array.replicate count [[]]⟩
    else ⟨1, Array.replicate count []⟩
  let last ← (List.range x.length).foldlM (fun state _ =>
    match state with
    | none => pure none
    | some (prev, size) => sampleLayer x params prev size) (some (init, count))
  return match last with
  | none => 0
  | some (rows, _) => (rows[x.accept.val]?.getD emptySamples).rate⁻¹

/-- Repeat the capped estimator and return the upper median of its estimates. -/
def estimate (x : Instance) (params : SamplerParameters) (repetitions : ℕ) : ProbComp ℚ :=
  median <$> (List.range repetitions).mapM (fun _ => runCore x params)

end Cslib.Complexity.SharpNFA
