/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
public import CslibFrontier.Computability.StreamArithmetic.NumExpr

/-!
# Maximum of detector streams

Both source copy weights and terminal column multipliers take the maximum of
finitely many earlier detectors, starting from zero.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Cslib.StreamArithmetic

/-- An arithmetic expression for the maximum of a prefix of detector values. -/
@[expose] def detectorMaxExpr {ι : Type} (detector : ℕ → ι) : ℕ → NumExpr ι
  | 0 => .const 0 1
  | n + 1 => .maximum (detectorMaxExpr detector n) (.leaf (detector n))

/-- The normalized maximum agrees with the estimator's vector maximum. -/
theorem detectorMaxExpr_spec {ι : Type} {P : ℕ} {a : ι → ℝ} (detector : ℕ → ι)
    (v : ℕ → Environment P 3 → ZMod P → ℝ) (env : Environment P 3) (z : ZMod P)
    (n : ℕ) (hv : ∀ i < n, a (detector i) = v i env z ∧ |a (detector i)| ≤ 1) :
    (detectorMaxExpr detector n).Valid a ∧
      (detectorMaxExpr detector n).eval a = maxVec v n env z := by
  induction n with
  | zero => norm_num [detectorMaxExpr, NumExpr.Valid, NumExpr.eval, maxVec]
  | succ n ih =>
    obtain ⟨hvalid, hval⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    obtain ⟨h, hb⟩ := hv n (Nat.lt_succ_self n)
    exact ⟨⟨hvalid, hb⟩, by simp only [detectorMaxExpr, NumExpr.eval, hval, h, maxVec]⟩

end Matrix.HierarchyParams.H4RankEnvironment
