/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.BatchTransfer
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Boolean parity bounds from hard signed workloads

This is a transfer step from the signed tensor-workload bound used in
[OpenAI2026HamiltonianPermanent, §12.1], not an unconditional circuit lower bound.
In characteristic two, the signed count is the indicator of its parity. The single-copy
case of `HasHardVerifierBatches` therefore bounds unrestricted Boolean circuits: the
circuit-to-network compiler costs at most `2 * n + 8 * size + 5`.

The resulting `n ^ (1 + δ) / 16` lower bound needs no tagged-permutation compiler.
The ports-to-hard-workload construction remains open in #8448. Membership of a
variable-length parity language in `⊕P` additionally requires a uniform polynomial-time
verifier; a family of polynomial-size verifier circuits alone does not provide it.

## Main results

* `eventually_complexity_signedParity_of_hard_verifier` transfers a signed workload bound
  over any characteristic-two ring to a full binary Boolean-circuit size bound.
-/

namespace Cslib.Circuits.Boolean

open Filter Frontier

/-- The parity of the positive and negative accepting counts of a two-output verifier.
If both outputs fire on one guess, that guess contributes zero. -/
@[expose] public noncomputable def signedParity {ℓ g : ℕ}
    (c : Circuit (fullSignature 2 Bool) (ℓ + g) 2) (x : Fin ℓ → Bool) : Bool :=
  decide (signedPathCount (ZMod 2) c x ≠ 0)

/-- In characteristic two, the parity indicator is the signed count itself. -/
public theorem indicator_signedParity (R : Type*) [CommRing R] [CharP R 2] {ℓ g : ℕ}
    (c : Circuit (fullSignature 2 Bool) (ℓ + g) 2) (x : Fin ℓ → Bool) :
    (if signedParity c x then (1 : R) else 0) = signedPathCount R c x := by
  have h : (if signedParity c x then (1 : ZMod 2) else 0) =
      signedPathCount (ZMod 2) c x := by
    unfold signedParity
    generalize signedPathCount (ZMod 2) c x = a
    fin_cases a <;> decide
  have h' := congrArg (ZMod.castHom (dvd_refl 2) R) h
  simpa only [apply_ite, map_one, map_zero, map_signedPathCount] using h'

private theorem eventually_size_signedParity_of_hard_verifier
    (R : Type) [CommRing R] [CharP R 2] {g : ℕ → ℕ}
    (ver : (ℓ : ℕ) → Circuit (fullSignature 2 Bool) (ℓ + g ℓ) 2) {δ ξ : ℝ}
    (hard : ElementDistinctness.HasHardVerifierBatches R ver δ ξ) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ C : Circuit (fullSignature 2 Bool) ℓ 1,
      C.Computes fullInterpretation (single (signedParity (ver ℓ))) →
      (ℓ : ℝ) ^ (1 + δ) < 2 * ℓ + 8 * C.size + 5 := by
  classical
  filter_upwards [hard] with ℓ lower
  intro C hC
  obtain ⟨V, E, iV, iE, dE, N, hN, hvol, heval⟩ :=
    Compiler.exists_trivalent_openBitNetwork C fullInterpretation R C.fanInAtMost_fullSignature
  let e : Fin 1 × Fin ℓ ≃ Fin ℓ := Equiv.uniqueProd _ _
  obtain ⟨M, hM, hvolume, hentry⟩ := N.exists_reindex hN e
  have htable : ∀ z, M.contraction z =
      ∏ i : Fin 1, signedPathCount R (ver ℓ) (fun k => z (i, k)) := by
    intro z
    calc
      M.contraction z = N.contraction (z ∘ e.symm) := hentry z
      _ = if signedParity (ver ℓ) (z ∘ e.symm) then 1 else 0 := by
        simpa only [hC (z ∘ e.symm), single] using heval (z ∘ e.symm)
      _ = signedPathCount R (ver ℓ) (z ∘ e.symm) := indicator_signedParity R _ _
      _ = ∏ i : Fin 1, signedPathCount R (ver ℓ) (fun k => z (i, k)) := by
        rw [Fin.prod_univ_one]
        rfl
  have hrange : (1 : ℝ) ≤ 2 ^ ((ℓ : ℝ) ^ ξ) :=
    Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg ℓ) ξ)
  have hlow := lower 1 (by decide) hrange V E M hM htable
  have hcost : (N.volume : ℝ) ≤ 2 * ℓ + 8 * C.size + 5 := by exact_mod_cast hvol
  have hlow' : (ℓ : ℝ) ^ (1 + δ) < N.volume := by
    simpa only [Nat.cast_one, one_mul, hvolume] using hlow
  exact hlow'.trans_le hcost

/-- A conditional transfer step, not the cited lower-bound theorem: a hard signed workload
over a characteristic-two ring forces full binary Boolean circuits for its parity to have
size greater than `n ^ (1 + δ) / 16`. Proving the workload premise remains #8448. -/
public theorem eventually_complexity_signedParity_of_hard_verifier
    (R : Type) [CommRing R] [CharP R 2] {g : ℕ → ℕ}
    (ver : (ℓ : ℕ) → Circuit (fullSignature 2 Bool) (ℓ + g ℓ) 2) {δ ξ : ℝ}
    (hδ : 0 < δ) (hard : ElementDistinctness.HasHardVerifierBatches R ver δ ξ) :
    ∀ᶠ ℓ : ℕ in atTop, (ℓ : ℝ) ^ (1 + δ) / 16 <
      complexity (fullInterpretation (k := 2)) (single (signedParity (ver ℓ))) := by
  have hpow : Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_size_signedParity_of_hard_verifier R ver hard,
    hpow.eventually_gt_atTop 14, eventually_ge_atTop 1] with ℓ lower hscale hℓ
  obtain ⟨C, hC, hsize⟩ := exists_computes_size_eq_complexity
    (I := fullInterpretation (k := 2)) (f := single (signedParity (ver ℓ)))
  have hcost := lower C hC
  rw [hsize] at hcost
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hgain : 14 * (ℓ : ℝ) < (ℓ : ℝ) ^ (1 + δ) := by
    simpa only [Real.rpow_add hℓpos, Real.rpow_one, mul_comm] using
      mul_lt_mul_of_pos_left hscale hℓpos
  linarith

end Cslib.Circuits.Boolean
