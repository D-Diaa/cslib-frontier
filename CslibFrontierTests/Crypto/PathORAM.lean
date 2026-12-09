/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ORAM.PathORAM

/-!
# Concrete Non-Vacuity Witnesses for Path ORAM Stash-Overflow Bound

Exercises `Cslib.Crypto.Protocols.ORAM.PathORAM` end-to-end on concrete parameters
`L = 2, Z = 6, N = 4`:

1. **Combined end-to-end witness (`L = 2, Z = 6, N = 4`):** verifies exact 3-step read/write
   outputs (`![0, 42, 1]`), exact uniform physical access-pattern law, and a strictly non-trivial
   stash-overflow probability bound (`Pr[stash.length > 4] ≤ 5 * (2 / 3)^4 = 80 / 81 < 1`).
2. **Rooted-subtree enumeration check:** instantiates `card_rootSubtree_le_four_pow` at `L = 1`
   for sizes `k = 1, 2, 3`.
3. **MGF instantiation check:** instantiates `infORAM_subtree_mgf_le` at `L = 2, N = 4`, the
   singleton root subtree `T = {rootNode 2}`, and `lam = Real.log (3 / 2)`, giving MGF `≤ 4`.
4. **Threshold check (`R = 4` vs `R = 3`):** confirms `R = 4` is the minimal stash threshold where
   `5 * (2 / 3 : ℝ) ^ R < 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PathORAM

open scoped ENNReal
open Cslib.Probability.PMF (uniformOfFintype)
open Cslib.Crypto.Protocols.ORAM.PathORAM

private def sampleOps : Fin 3 → ORAMOp 4 ℕ :=
  ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩]

private def sampleMem : Fin 4 → ℕ :=
  fun a => a.val

/-- Concrete 3-step witness on `L = 2, Z = 6, N = 4` verifying correctness, access-pattern
obliviousness, and a non-trivial stash-overflow tail bound (`5 * (2 / 3 : ℝ) ^ 4 < 1`). -/
example :
    (oramRun (some 6) (initPathORAMState (L := 2) 6 (fun a : Fin 4 => a) sampleMem)
      sampleOps ![2, 1, 3]).outputs = ![0, 42, 1] ∧
    ((uniformOfFintype (Fin 4 → Fin (2 ^ 2))).bind fun pm =>
      (uniformOfFintype (Fin 3 → Fin (2 ^ 2))).map fun fr =>
        (oramRun (some 6) (initPathORAMState 6 pm sampleMem) sampleOps fr).accesses) =
      uniformOfFintype (Fin 3 → Fin (2 ^ 2)) ∧
    ((pathORAMRunDist (L := 2) (N := 4) 6 sampleMem sampleOps).toOuterMeasure
      {st | st.stash.length > 4}).toReal < 1 := by
  refine ⟨?_, pathORAM_accessPattern_oblivious (L := 2)
      (fun pm => (initPathORAMState 6 pm sampleMem).tree)
      (fun pm => (initPathORAMState 6 pm sampleMem).stash) sampleOps, ?_⟩
  · have hcor := pathORAM_correct (initPathORAMState_invariant (L := 2) 6
      (fun a : Fin 4 => (a : Fin (2 ^ 2))) sampleMem) sampleOps ![2, 1, 3]
    rw [hcor.1]
    decide
  · exact (pathORAM_stash_overflow_bound (L := 2) (N := 4) (Z := 6) (by norm_num) (by norm_num)
      sampleMem sampleOps 4).trans_lt (by norm_num)

/-- Concrete rooted-subtree enumeration checks at `L = 1` for sizes `k = 1, 2, 3`. -/
example :
    (Finset.univ.filter fun T : RootSubtree 1 => T.card = 1).card ≤ 4 ∧
    (Finset.univ.filter fun T : RootSubtree 1 => T.card = 2).card ≤ 16 ∧
    (Finset.univ.filter fun T : RootSubtree 1 => T.card = 3).card ≤ 64 :=
  ⟨card_rootSubtree_le_four_pow 1 1, card_rootSubtree_le_four_pow 1 2,
    card_rootSubtree_le_four_pow 1 3⟩

private def rootOnlySubtree (L : ℕ) : RootSubtree L where
  nodes := {rootNode L}
  nonempty := Finset.singleton_nonempty _
  closed_parent := fun v hv => by
    rw [Finset.mem_singleton.mp hv]
    simp [parentNode, rootNode]

/-- Concrete MGF instantiation (`L = 2, N = 4`, singleton root subtree, `lam = log (3 / 2)`):
`E[exp(log(3/2) * rootLoad)] ≤ (2 - 3/2)^(-2) = 4`. -/
example :
    ((∑' st, (((uniformOfFintype (Fin 4 → Fin (2 ^ 2))).bind fun pm₀ =>
        (uniformOfFintype (Fin 3 → Fin (2 ^ 2))).map fun fresh =>
          (oramRun none (initInfState pm₀ sampleMem) sampleOps fresh).finalState) st) *
        ENNReal.ofReal (Real.exp (Real.log (3 / 2) *
          (subtreeLoad (rootOnlySubtree 2) st : ℝ)))).toReal) ≤ 4 := by
  have hmgf := infORAM_subtree_mgf_le (L := 2) (N := 4) (by norm_num) sampleMem sampleOps
    (rootOnlySubtree 2) (lam := Real.log (3 / 2)) (Real.log_nonneg (by norm_num))
    (Real.log_lt_log (by norm_num) (by norm_num))
  have hcard : (rootOnlySubtree 2).card = 1 := Finset.card_singleton _
  have hexp : Real.exp (Real.log (3 / 2)) = 3 / 2 := Real.exp_log (by norm_num)
  rw [hcard, hexp] at hmgf
  exact hmgf.trans (by norm_num)

/-- Threshold check: `5 * (2 / 3)^4 = 80 / 81 < 1` whereas `5 * (2 / 3)^3 = 40 / 27 > 1`. -/
example : 5 * (2 / 3 : ℝ) ^ 4 < 1 ∧ 1 < 5 * (2 / 3 : ℝ) ^ 3 := by
  norm_num

end CslibFrontierTests.Crypto.PathORAM
