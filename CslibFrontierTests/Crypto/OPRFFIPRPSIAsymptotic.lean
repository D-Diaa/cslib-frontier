/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIAsymptotic
import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIOraclePPT
import CslibFrontier.Tactic.PPT

/-!
# Tests for Asymptotic OPRF-Hybrid Security of FIPR OPRF-PSI

External `module` tests (no `import all`) exercising:
1. Concrete `schnorrGroups` `(23, 11, 2)` setup-averaged non-receiver OPRF-hybrid PSI bound
   (`≤ 2 / 11 < 1`) and `2 / 11` pairwise `NRUnitKey` collision check.
2. Non-vacuity witnesses for `negligible_oprfPSI_hybrid_of_DDH` (`I = {1}`, word-level PPT inputs
   and distinguisher reading `PSIWords.outputWords`) and
   `negligible_oprfPSI_hybrid_of_DDH_of_oracle` (`I = {0}`, vacuous `hA`).
3. Public equation checks on `canonWords`, `psiWordInput`, and `psiWordsOf` without `import all`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.OPRF.FIPR
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- External `module` equation checks for public definitions in `PSIOraclePPT` (no `import all`).
-/
example (l : List (List Bool)) (xs : List (List Bool) × List (List Bool))
    (ev tg : List (List Bool)) (xw : ℕ → List Bool → List (List Bool) × List (List Bool))
    (n : ℕ) (F : PrimeOrderGroupFamily) (d : F.Desc) (L mY : ℕ → ℕ) :
    canonWords l = (l.eraseDupsBy fun a b => decide (a = b)).insertionSort (· ≤ ·) ∧
    (psiWordsOf xs ev tg).tagWords = canonWords tg ∧
    psiWordInput F L mY xw n d 0 = ((xw n (F.encDesc d)).1.map (BitString.ofList (L n))).toFinset :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete `schnorrGroups` witness at `(p, q, g) = (23, 11, 2)` with `L = 1`, `mY = 1`,
`|X| ≤ 1`: setup-averaged non-receiver OPRF-hybrid advantage is at most `2 / 11 < 1`, and
`NRUnitKey` collides on two distinct inputs with probability `2 / 11`. -/
example :
    ∃ d₀ : schnorrGroups.Desc, schnorrGroups.order d₀ = 11 ∧
      (∀ (x : (d : schnorrGroups.Desc) → (i : Fin 2) → PSIIn (BitString 1) 1 i),
        (∀ d ∈ (PMF.pure d₀).support, (x d 0).card ≤ 1) →
        ∀ D : (d : schnorrGroups.Desc) → _ → ProbComp Bool,
        setupSemiHonestAdvantage (PMF.pure d₀)
            (fun d => oprfPSIProtocol (schnorrGroups.generator d) (schnorrGroups.order d) 1 1)
            (fun d => batchOPRFWorld (nrUnitEval (schnorrGroups.generator d)))
            (fun _ => psiFunctionality) {0}
            (fun d => oprfPSISim (schnorrGroups.generator d) (schnorrGroups.order d) 1 1 {0})
            x D ≤ 2 / 11) ∧
      ((PMF.uniformOfFintype (NRUnitKey (schnorrGroups.order d₀) 1)).bind fun k =>
        PMF.pure (decide (nrUnitEval (schnorrGroups.generator d₀) k (fun _ => false) =
          nrUnitEval (schnorrGroups.generator d₀) k (fun _ => true)))) true = 2 / 11 ∧
      (4 / 11 : ℝ≥0) < 1 := by
  let d₀ : schnorrGroups.Desc :=
    ⟨(23, 11, 2), ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  have hq : schnorrGroups.order d₀ = 11 := rfl
  refine ⟨d₀, hq, fun x hx D => ?_, ?_, by norm_num⟩
  · refine (advantage_oprfPSI_setup_ne_receiver_le schnorrGroups (PMF.pure d₀) 1 1 1
      (by decide) x hx D).trans (le_of_eq ?_)
    rw [tsum_eq_single d₀ fun d hd => by simp [PMF.pure_apply, hd], PMF.pure_apply_self,
      one_mul, hq]
    norm_num [ENNReal.toNNReal_inv]
    rfl
  · rw [nrUnitEval_collision_prob_eq (schnorrGroups.generator_ne_zero d₀)
      (fun h => by simpa using congrFun h 0), hq]
    norm_num

/-- Non-vacuity witness for `negligible_oprfPSI_hybrid_of_DDH` (`I = {1}`): one sender word and
one receiver word of length `n`, with `Dw` testing whether `outputWords` is empty. -/
example (F : PrimeOrderGroupFamily) {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) :
    Negligible fun n => setupSemiHonestAdvantage (setup n)
      (fun d => oprfPSIProtocol (F.generator d) (F.order d) n 1)
      (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) {1}
      (fun d => oprfPSISim (F.generator d) (F.order d) n 1 {1})
      (psiWordInput F id (fun _ => 1) (fun n _ => ([List.replicate n false],
        [List.replicate n true])) n)
      (psiWordDistinguisher F id (fun _ => 1) (fun (_, _, words) => pure words.outputWords.isEmpty)
        n) := by
  refine negligible_oprfPSI_hybrid_of_DDH F id (fun _ => 1) _ hDDH (maxX := fun _ => 1)
    ComputableInPolyTime.id' (.const 1) (.const 1) ?_ ?_ (fun _ _ => rfl) (fun _ _ _ => le_rfl) _
    ?_
  · have hr (b : Bool) : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 b)
        (encProd encUnary encBits) encBits :=
      (ComputableInPolyTime.bitsReplicate b).comp (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.cons' (hr false) (ComputableInPolyTime.const [])).prod
      (ComputableInPolyTime.cons' (hr true) (ComputableInPolyTime.const []))
  · intro n d a ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl <;> simp
  · have hDw : IsPPTOn (encProd encUnary (encProd encBits encPSIWords)) encBool
        (fun z : ℕ × List Bool × PSIWords => pure z.2.2.outputWords.isEmpty) := by
      fun_prop
    exact hDw

/-- Non-vacuity witness for `negligible_oprfPSI_hybrid_of_DDH_of_oracle` at `I = {0}` with
vacuous `hA`. -/
example (F : PrimeOrderGroupFamily) {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → PSIIn (BitString n) 1 i)
    (hx : ∀ n, ∀ d ∈ (setup n).support, (x n d 0).card ≤ 1)
    (D : (n : ℕ) → (d : F.Desc) → _ → ProbComp Bool) :
    Negligible fun n => setupSemiHonestAdvantage (setup n)
      (fun d => oprfPSIProtocol (F.generator d) (F.order d) n 1)
      (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) {0}
      (fun d => oprfPSISim (F.generator d) (F.order d) n 1 {0}) (x n) (D n) :=
  negligible_oprfPSI_hybrid_of_DDH_of_oracle F hDDH ComputableInPolyTime.id' (.const 1) (.const 1)
    {0} x hx D fun h => absurd h (by decide)
