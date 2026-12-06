/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Erased-Draw One-Shot Pre-Sampling for Stateful Oracle Handlers

Factors a single random draw `dR : PMF R` out of an adaptive `ProbOracleComp` run against a
stateful handler `stepDraw` when the draw slot is tracked by a Boolean flag `used : State → Bool`
without requiring the drawn value `r : R` to remain readable from `State` afterwards.

Because the flag alone does not prevent a malicious handler from drawing twice before setting
`used`, `runWith_map_fst_presample_oneShot` requires four conditions:

1. `hu₀`: the initial state `s₀` has `used s₀ = false`.
2. `hmono`: once `used s = true`, every outcome of `stepDraw q s` preserves `used p.2 = true`.
3. `hused`: once `used s = true`, `stepConst r q s = stepDraw q s` (post-use independence from `r`).
4. `hbranch`: on every state with `used s = false`, either no draw occurs (`stepConst r q s =
   stepDraw q s` on support and `used` stays `false`) or a single draw is consumed
   (`stepDraw q s = dR.bind (fun r => stepConst r q s)` and `used` flips to `true`).

## Main results

* `Cslib.ProbOracleComp.runWith_map_fst_presample_oneShot`: pulls `dR` to the outer bind of
  `runWith stepDraw prog s₀` when only the output marginal `Prod.fst` is observed.
-/

public section

namespace Cslib.ProbOracleComp

open Probability

private noncomputable def oneShotStep {Query State R : Type} {spec : Query → Type}
    (stepDraw : (q : Query) → StateT State PMF (spec q))
    (stepConst : R → (q : Query) → StateT State PMF (spec q))
    (used : State → Bool) (q : Query) :
    StateT (State × Option R) PMF (spec q) := fun p =>
  match p.2 with
  | none => (stepDraw q p.1).map fun x => (x.1, (x.2, none))
  | some r => (stepConst r q p.1).map fun x =>
      (x.1, (x.2, if used x.2 then none else some r))

private theorem oneShotStep_comm {Query State R : Type} {spec : Query → Type}
    (stepDraw : (q : Query) → StateT State PMF (spec q))
    (stepConst : R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (used : State → Bool) (q : Query) (s : State)
    (hmono : ∀ p ∈ (stepDraw q s).support, used s = true → used p.2 = true)
    (hbranch : used s = false →
      ((∀ r ∈ dR.support, stepConst r q s = stepDraw q s) ∧
        ∀ p ∈ (stepDraw q s).support, used p.2 = false) ∨
      (stepDraw q s = dR.bind (fun r => stepConst r q s) ∧
        ∀ r ∈ dR.support, ∀ p ∈ (stepConst r q s).support, used p.2 = true)) :
    let rel : State → PMF (State × Option R) := fun st =>
      if used st then PMF.pure (st, none) else dR.map fun r => (st, some r)
    (stepDraw q s).bind (fun p => (rel p.2).map (p.1, ·)) =
      (rel s).bind (oneShotStep stepDraw stepConst used q) := by
  dsimp only [oneShotStep]
  cases hu : used s with
  | true =>
    simp only [↓reduceIte, PMF.pure_bind, ← PMF.bind_pure_comp]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by
      simp only [hmono p hp hu, ↓reduceIte, PMF.pure_bind, Function.comp_def]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def]
    rcases hbranch hu with ⟨heq, hno⟩ | ⟨hdraw, hyes⟩
    · have hL : (stepDraw q s).bind (fun p => (if used p.2 = true then PMF.pure (p.2, none)
          else dR.map (p.2, some ·)).map (p.1, ·)) =
          (stepDraw q s).bind fun p => dR.bind fun r => PMF.pure (p.1, (p.2, some r)) :=
        Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by
          simp only [hno p hp, Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp,
            PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      have hR : (dR.bind fun x => oneShotStep stepDraw stepConst used q (s, some x)) =
          dR.bind fun r => (stepDraw q s).bind fun p => PMF.pure (p.1, (p.2, some r)) := by
        dsimp only [oneShotStep]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        rw [heq r hr, ← PMF.bind_pure_comp]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by
          simp only [hno p hp, Bool.false_eq_true, ↓reduceIte, Function.comp_def]
      rw [hL, hR, PMF.bind_comm]
    · dsimp only [oneShotStep]
      rw [hdraw, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      rw [← PMF.bind_pure_comp]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by
        simp only [hyes r hr p hp, ↓reduceIte, PMF.pure_map, Function.comp_def]

private theorem runWith_map_fst_oneShotStep_eq {Query α State R : Type} {spec : Query → Type}
    (stepDraw : (q : Query) → StateT State PMF (spec q))
    (stepConst : R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (used : State → Bool) (s₀ : State) (hu₀ : used s₀ = false)
    (hmono : ∀ q st, used st = true → ∀ p ∈ (stepDraw q st).support, used p.2 = true)
    (hused : ∀ q st, used st = true → ∀ r ∈ dR.support, stepConst r q st = stepDraw q st)
    (prog : ProbOracleComp spec α) {r : R} (hr : r ∈ dR.support) :
    (runWith (oneShotStep stepDraw stepConst used) prog (s₀, some r)).map Prod.fst =
      (runWith (stepConst r) prog s₀).map Prod.fst := by
  let inv₂ : State × Option R → Prop := fun p =>
    p.2 = none ∧ used p.1 = true ∨ p.2 = some r ∧ used p.1 = false
  refine runWith_map_fst_of_invariant (oneShotStep stepDraw stepConst used)
    (stepConst r) Prod.fst inv₂
    (fun q ⟨s, o⟩ ho a ⟨s', o'⟩ hm => ?_) (fun q ⟨s, o⟩ ho => ?_) prog (s₀, some r)
    (Or.inr ⟨rfl, hu₀⟩)
  · rcases ho with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
    · simp only [oneShotStep, PMF.mem_support_map_iff] at hm
      rcases hm with ⟨p, hp, heq⟩
      cases heq
      exact Or.inl ⟨rfl, hmono q s hu p hp⟩
    · simp only [oneShotStep, PMF.mem_support_map_iff] at hm
      rcases hm with ⟨p, hp, heq⟩
      cases heq
      cases hup : used p.2 <;> simp [inv₂, hup]
  · rcases ho with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
    · simp only [oneShotStep, PMF.map_comp, Function.comp_def, hused q s hu r hr]
      exact PMF.map_id _
    · simp only [oneShotStep, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _

/-- Pre-sample an erased single-shot draw `dR` out of `runWith stepDraw prog s₀` when `used`
tracks whether the slot has been consumed under `hu₀`, `hmono`, `hused`, and `hbranch`. -/
theorem runWith_map_fst_presample_oneShot {Query α State R : Type} {spec : Query → Type}
    (stepDraw : (q : Query) → StateT State PMF (spec q))
    (stepConst : R → (q : Query) → StateT State PMF (spec q))
    (dR : PMF R) (used : State → Bool) (s₀ : State) (hu₀ : used s₀ = false)
    (hmono : ∀ q st, used st = true → ∀ p ∈ (stepDraw q st).support, used p.2 = true)
    (hused : ∀ q st, used st = true → ∀ r ∈ dR.support, stepConst r q st = stepDraw q st)
    (hbranch : ∀ q st, used st = false →
      ((∀ r ∈ dR.support, stepConst r q st = stepDraw q st) ∧
        ∀ p ∈ (stepDraw q st).support, used p.2 = false) ∨
      (stepDraw q st = dR.bind (fun r => stepConst r q st) ∧
        ∀ r ∈ dR.support, ∀ p ∈ (stepConst r q st).support, used p.2 = true))
    (prog : ProbOracleComp spec α) :
    (runWith stepDraw prog s₀).map Prod.fst =
      dR.bind fun r => (runWith (stepConst r) prog s₀).map Prod.fst := by
  let rel : State → PMF (State × Option R) := fun s =>
    if used s then PMF.pure (s, none) else dR.map fun r => (s, some r)
  rw [runWith_map_fst_simulation_of_invariant stepDraw (oneShotStep stepDraw stepConst used) rel
    (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q s _ => oneShotStep_comm stepDraw stepConst dR used q s
      (fun p hp hu => hmono q s hu p hp) (hbranch q s))
    prog s₀ trivial]
  simp only [rel, hu₀, Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun r hr =>
    runWith_map_fst_oneShotStep_eq stepDraw stepConst dR used s₀ hu₀ hmono hused prog hr

end Cslib.ProbOracleComp
