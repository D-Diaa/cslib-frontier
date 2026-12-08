/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.LowerBound
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for the Corrigan-Gibbs–Kogan Preprocessing PIR Lower Bound

Concrete non-vacuity, tightness, empty-database, and negative-privacy witnesses for
`CslibFrontier.Crypto.Protocols.PIR.Preprocessing.LowerBound`, using ordinary module imports
(no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.PIR.Preprocessing

/-- Two-bit parity-hint scheme (`n = 2`, `S = 1`, `T = 1`): stores `x 0 ^^ x 1`, queries a uniform
position `j`, and recovers `x i` directly (`j = i`) or by XOR with the hint. -/
private noncomputable def parityScheme :
    Scheme (Fin 2) Bool (Bool × Fin 2 × Fin 2) (Fin 2) Bool where
  preprocess x := pure (x 0 ^^ x 1)
  query h i := (fun j => ((h, i, j), j)) <$> ProbComp.uniform (Fin 2)
  answer x j := x j
  reconstruct
    | (h, i, j), a => if j = i then a else a ^^ h
  refresh h _ _ _ := pure h

private def parityProbing : NonAdaptiveProbing parityScheme 1 where
  probes j := {j}
  card_probes_le _ := by simp
  answer_depends_on_probes x x' q h := h q (Finset.mem_singleton_self q)

private theorem parityScheme_private :
    IsSingleQueryPrivateWith parityScheme (ProbComp.uniform (Fin 2)) := by
  intro x i
  simp only [parityScheme, Fin.isValue, pure_bind, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def, PMF.bind_pure]

private theorem parityScheme_isCorrect : parityScheme.IsCorrect := by
  refine Scheme.isCorrect_of_forall_preprocess fun x is h₀ hh₀ => ?_
  have hh : h₀ = (x 0 ^^ x 1) := by simpa [parityScheme] using hh₀
  subst hh
  induction is with
  | nil => exact Scheme.isCorrectFrom_nil _ _ _
  | cons i is ih =>
    refine Scheme.isCorrectFrom_cons fun h' β hmem => ?_
    simp only [Scheme.step, parityScheme, Fin.isValue, bind_pure_comp, map_pure, Functor.map_map,
      ProbComp.eval_map, ProbComp.eval_uniform, PMF.support_map, Set.mem_image, PMF.mem_support_iff,
      uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ne_eq, ENNReal.inv_eq_zero,
      ENNReal.ofNat_ne_top, not_false_eq_true, Prod.mk.injEq, true_and, exists_and_left,
      Fin.exists_fin_two, Bool.bne_self_left] at hmem
    obtain ⟨rfl, hβ⟩ := hmem
    refine ⟨?_, ih⟩
    fin_cases i <;> rcases hβ with rfl | rfl <;> simp [Bool.xor_left_comm]

/-- Non-vacuity: `parityScheme` satisfies all hypotheses of `preprocessingPIR_lowerBound_perfect`
with `n = 2`, `S = 1`, `T = 1` (`2 ≤ 1 * (1 + 1) + 1 = 3`). -/
example :
    Fintype.card (Fin 2) ≤ Nat.clog 2 (Fintype.card Bool) * (1 + 1) + 1 :=
  preprocessingPIR_lowerBound_perfect parityScheme parityProbing _ parityScheme_private
    parityScheme_isCorrect

/-- Non-trivial impossibility witness: no perfectly correct, single-query private scheme on
`n = 4` bits can have a 1-bit hint (`H = Bool`, `S = 1`) and `T = 1` non-adaptive probe. -/
example {R Q A : Type}
    (scheme : Scheme (Fin 4) Bool R Q A) (probing : NonAdaptiveProbing scheme 1)
    (sim : ProbComp Q) (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    False := by
  have h := preprocessingPIR_lowerBound_perfect scheme probing sim hpriv hc
  have h1 : Fintype.card (Fin 4) = 4 := by decide
  have h2 : Nat.clog 2 (Fintype.card Bool) = 1 := by decide
  omega

/-- Exact endpoint tightness: trivial full-download (`S = 0, T = n`) and full-hint (`S = n, T = 0`)
regimes attain `n = S * (T + 1) + T` with equality. -/
example (n : ℕ) :
    n = Nat.clog 2 (Fintype.card Unit) * (n + 1) + n ∧
      n = Nat.clog 2 (Fintype.card (Fin n → Bool)) * (0 + 1) + 0 := by
  simp

/-- Negative privacy boundary: dropping `IsSingleQueryPrivateWith` breaks the bound — sending the
queried index `i` in the clear gives `n = 2 > 0 * (1 + 1) + 1` with `H = Unit` and `T = 1`. -/
example :
    ∃ (scheme : Scheme (Fin 2) Unit Unit (Fin 2) Bool) (_ : NonAdaptiveProbing scheme 1),
      scheme.IsCorrect ∧ ¬ (Fintype.card (Fin 2) ≤ Nat.clog 2 (Fintype.card Unit) * (1 + 1) + 1) :=
  let sch : Scheme (Fin 2) Unit Unit (Fin 2) Bool :=
    { preprocess := fun _ => pure ()
      query := fun _ i => pure ((), i)
      answer := fun x i => x i
      reconstruct := fun _ a => a
      refresh := fun _ _ _ _ => pure () }
  let pr : NonAdaptiveProbing sch 1 :=
    { probes := fun i => {i}
      card_probes_le := fun _ => by simp
      answer_depends_on_probes := fun _ _ q h => h q (Finset.mem_singleton_self q) }
  ⟨sch, pr,
    Scheme.isCorrect_of_forall_preprocess fun x is _ _ => by
      induction is with
      | nil => exact Scheme.isCorrectFrom_nil _ _ _
      | cons i is ih =>
        refine Scheme.isCorrectFrom_cons fun _ _ hmem => ?_
        simp only [Scheme.step, sch, pure_bind, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact ⟨hmem.2, ih⟩,
    by decide⟩

/-- Empty-database boundary (`ι = Empty`): `preprocessingPIR_lowerBound` applies without any
`0 ≤ δ` hypothesis (even at `δ = -1`). -/
example :
    (Fintype.card Empty : ℝ) * (1 - Real.binEntropy (-1 : ℝ) / Real.log 2) ≤
      Real.logb 2 (Fintype.card Unit) * (((0 : ℕ) : ℝ) + 1) + (0 : ℕ) :=
  let sch : Scheme Empty Unit Unit Unit Bool :=
    { preprocess := fun _ => pure ()
      query := fun _ i => i.elim
      answer := fun _ _ => false
      reconstruct := fun _ _ => false
      refresh := fun _ _ _ _ => pure () }
  preprocessingPIR_lowerBound sch (T := 0)
    ⟨fun _ => ∅, fun _ => by simp, fun _ _ _ _ => rfl⟩
    (pure ()) (fun _ i => i.elim) (δ := -1) (by norm_num) (fun i => i.elim)
