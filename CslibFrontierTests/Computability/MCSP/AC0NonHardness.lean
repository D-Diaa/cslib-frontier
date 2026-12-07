/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.MCSP.AC0NonHardness
import CslibFrontier.Computability.MCSP.Shannon
import CslibFrontier.Computability.Circuit.Boolean.Hierarchy

/-!
# Non-vacuity and oracle witness tests for `Cslib.MCSP.AC0NonHardness`

Exercises:
1. **Positive oracle-circuit witnesses**:
   - A concrete 1-query `AC⁰` oracle circuit of size `1` and depth `1` that computes `O.slice m`
     for every oracle `O` (`oracleGateWeight` cost `1`, query arity `m`).
   - A concrete 2-query **adaptive** `AC⁰` oracle circuit (`depthWith oracleGateWeight = 2`) where
     the second oracle gate consumes the output bit of the first oracle gate, showing the model
     genuinely supports adaptive queries and distinguishes oracles.
2. **Non-vacuity of the Shannon-gap `GapMCSP` promise**:
   For `m = 16`, both `GapMCSP.yesSet (fun m => 2 ^ m / (10 * m))` (via the constant `false`
   truth table of complexity `1 ≤ 409`) and `GapMCSP.noSet (fun m => 2 ^ m / (5 * m))` (via
   Shannon counting `MCSP.ncard_setOf_mem_le`) are nonempty.
3. **Direct client instantiations** of all main asymptotic theorems (constant-factor gap
   `s₁ m = 2 ^ m / (10 * m)`, non-adaptive `q(n) ^ 3 ≤ n` queries, and oracle-generic small-arity
   collapse for arbitrary `O : Language Bool` with query arity `≤ √n`).
-/

namespace CslibFrontierTests.Computability.MCSP.AC0NonHardness

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP

/-! ### Section 1: Concrete Positive Witnesses for Adaptive `AC⁰` Oracle Circuits -/

/-- A 1-query `AC⁰` oracle circuit computing `O.slice m` directly has size `1`, depth `1`,
oracle cost `1`, and oracle depth `1`. -/
example (m : ℕ) (O : Language Bool) :
    let C : Circuit Unbounded.extSignature m 1 := Circuit.oneGate (.gate m) id
    C.Computes (Unbounded.extInterpretation O.slice) (single (O.slice m)) ∧
    C.size = 1 ∧
    C.depth = 1 ∧
    C.program.cost oracleGateWeight = 1 ∧
    C.depthWith oracleGateWeight = 1 := by
  intro C
  refine ⟨fun x => funext fun j => ?_, rfl, ?_, rfl, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    rfl
  · simp [C]
  · rw [Circuit.depthWith_eq_sup]
    have h0 : C.program.wireDepthsWith oracleGateWeight (C.outputs 0) = 1 := by
      dsimp only [C, Circuit.oneGate]
      rw [Program.wireDepthsWith_gateWire, Program.depthsWith_eq_depthWith_lines,
        Line.depthWith_eq_cost]
      · rfl
      · intro a
        rfl
    simpa [Finset.univ_unique, Fin.default_eq_zero] using h0

/-- A 2-query adaptive `AC⁰` oracle circuit on 1 input bit: query 1 asks `O` on `[x₀]`, and query 2
asks `O` on `[q₁(x)]`, achieving `depthWith oracleGateWeight = 2`. -/
example :
    let q1 : Circuit Unbounded.extSignature 1 1 := Circuit.oneGate (.gate 1) id
    let C : Circuit Unbounded.extSignature 1 1 := q1.comp q1
    C.size = 2 ∧
    C.program.cost oracleGateWeight = 2 ∧
    C.depthWith oracleGateWeight = 2 ∧
    (∀ O : Language Bool, ∀ x : BitString 1,
      C.eval (Unbounded.extInterpretation O.slice) x 0 =
        O.slice 1 (fun _ => O.slice 1 x)) := by
  intro q1 C
  refine ⟨by decide, by decide, by decide, fun O x => ?_⟩
  simp only [C, q1, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation_gate,
    id_eq]

/-! ### Section 2: Non-Vacuity of `GapMCSP[2 ^ m / (10 * m), 2 ^ m / (5 * m)]` at `m = 16` -/

example :
    (∃ T : BitString (2 ^ 16), List.ofFn T ∈ GapMCSP.yesSet (fun m => 2 ^ m / (10 * m))) ∧
    (∃ T : BitString (2 ^ 16), List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m))) := by
  constructor
  · refine ⟨fun _ => false, GapMCSP.ofFn_mem_yesSet_iff.2 ?_⟩
    change complexity Boolean.interpretation (single fun _ : BitString 16 => false) ≤
      2 ^ 16 / (10 * 16)
    rw [Boolean.complexity_const]
    norm_num
  · by_contra hnone
    push Not at hnone
    have hall : (Set.univ : Set (BitString (2 ^ 16))) ⊆
        {T : BitString (2 ^ 16) | (⟨16, T, 2 ^ 16 / (5 * 16)⟩ : MCSP.Instance) ∈ MCSP} := by
      intro T _
      by_contra hnot
      exact hnone T (GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP.2 hnot)
    have hcard :=
      (Set.ncard_le_ncard hall (Set.toFinite _)).trans (ncard_setOf_mem_le (by norm_num))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, BitString.card] at hcard
    have hlt : 2 ^ (2 ^ 16 / 4) < 2 ^ (2 ^ 16) :=
      Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega

/-! ### Section 3: Direct Client Instantiations of the Main Non-Hardness Theorems -/

/-- Constant-factor-2 gap `GapMCSP[2 ^ m / (10 * m), 2 ^ m / (5 * m)]` is not hard for `PARITY`
under constant-query adaptive `AC⁰` Turing reductions. -/
example :
    ¬ ∃ (d c q : ℕ) (C : ∀ n, Circuit Unbounded.extSignature n 1),
        (∀ n, (C n).depth ≤ d ∧
          (C n).size ≤ (n + 1) ^ c ∧
          (C n).program.cost oracleGateWeight ≤ q ∧
          ∀ k : Fin (C n).size,
            oracleQueryArity ((C n).program.lines k).op ≤ (n + 1) ^ c) ∧
        ∀ O : Language Bool,
          ValidGapMCSPOracle (fun m => 2 ^ m / (10 * m)) (fun m => 2 ^ m / (5 * m)) O →
          ∀ n, (C n).Computes (Unbounded.extInterpretation O.slice) (single (parity n)) :=
  not_exists_adaptive_constQuery_AC0_parity_to_gapMCSP_shannon fun _ => le_rfl

/-- Constant-factor-2 gap `GapMCSP[2 ^ m / (10 * m), 2 ^ m / (5 * m)]` is not hard for `PARITY`
under non-adaptive `AC⁰` Turing reductions making up to `q(n) ≤ n ^ (1 / 3)` queries. -/
example :
    ¬ ∃ (d c : ℕ) (q : ℕ → ℕ) (C : ∀ n, Circuit Unbounded.extSignature n 1),
        (∀ n, q n ^ 3 ≤ n ∧
          (C n).depth ≤ d ∧
          (C n).depthWith oracleGateWeight ≤ 1 ∧
          (C n).size ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) ∧
          (C n).program.cost oracleGateWeight ≤ q n ∧
          ∀ k : Fin (C n).size,
            oracleQueryArity ((C n).program.lines k).op ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c)) ∧
        ∀ O : Language Bool,
          ValidGapMCSPOracle (fun m => 2 ^ m / (10 * m)) (fun m => 2 ^ m / (5 * m)) O →
          ∀ n, (C n).Computes (Unbounded.extInterpretation O.slice) (single (parity n)) := by
  refine not_exists_nonAdaptive_cubeRootQuery_AC0_parity_to_gapMCSP (fun m => ?_)
    ⟨3, 8, fun m hm => ?_⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · exact Nat.div_le_div_left (by omega) (by omega)
  · have h2div : 2 * (2 ^ m / (10 * m)) ≤ 2 ^ m / (5 * m) := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < 5 * m)).2 ?_
      calc 2 * (2 ^ m / (10 * m)) * (5 * m)
          = 2 ^ m / (10 * m) * (10 * m) := by ring
        _ ≤ 2 ^ m := Nat.div_mul_le_self _ _
    have h20m : 20 * m ≤ 2 ^ m := by
      have hall : ∀ j ≥ 8, 20 * j ≤ 2 ^ j := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [pow_succ]; omega
      exact hall m hm
    have hquot : 2 ^ m ≤ (2 ^ m / (10 * m)) * (20 * m) := by
      have hdm := Nat.div_add_mod (2 ^ m) (10 * m)
      have hmod := Nat.mod_lt (2 ^ m) (by omega : 0 < 10 * m)
      have hq1 : 1 ≤ 2 ^ m / (10 * m) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 10 * m)).2 (by omega)
      nlinarith
    have h20le : 20 * m ≤ (m + 1) ^ 3 := by
      have : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
      nlinarith
    calc 2 ^ m ≤ (2 ^ m / (10 * m)) * (20 * m) := hquot
      _ ≤ (2 ^ m / (5 * m) - 2 ^ m / (10 * m)) * (m + 1) ^ 3 :=
          Nat.mul_le_mul (by omega) h20le

/-- Oracle-generic small-arity collapse instantiated on the concrete first-bit oracle
`O := {w | w.headD false = true}`: no constant-query adaptive `AC⁰` oracle circuit family with
query arity `≤ √n` computes `PARITY` relative to `O`. -/
example :
    let O : Language Bool := {w | w.headD false = true}
    ¬ ∃ (d c q : ℕ) (C : ∀ n, Circuit Unbounded.extSignature n 1),
        (∀ n, (C n).depth ≤ d ∧
          (C n).size ≤ 2 ^ ((Nat.log2 (n + 1) + 1) ^ c) ∧
          (C n).program.cost oracleGateWeight ≤ q ∧
          ∀ k : Fin (C n).size,
            oracleQueryArity ((C n).program.lines k).op ^ 2 ≤ n) ∧
        ∀ n, (C n).Computes
          (Unbounded.extInterpretation O.slice) (single (parity n)) :=
  not_exists_adaptive_constQuery_smallArity_AC0_parity_to_oracle {w | w.headD false = true}

/-- Concrete finite non-vacuity check (`d = 2, q = 1, s = 10, n = 10 ^ 11`): rules out real
depth-2, 1-query oracle circuits of size `≤ 511` with arity `≤ 2 ^ 16` against
`GapMCSP[2 ^ m / (10 * m), 2 ^ m / (5 * m)]` (where at `m = 16`, `2 ^ 16 / 160 = 409` and
`2 ^ 16 / 80 = 819` have a genuine gap of `410`). -/
example (C : Circuit Unbounded.extSignature (10 ^ 11) 1)
    (hd : C.depth ≤ 2) (hq : C.program.cost oracleGateWeight ≤ 1) (hsz : C.size ≤ 511)
    (har : ∀ k : Fin C.size, oracleQueryArity (C.program.lines k).op ≤ 2 ^ 16) :
    ∃ O : Language Bool,
      ValidGapMCSPOracle (fun m => 2 ^ m / (10 * m)) (fun m => 2 ^ m / (5 * m)) O ∧
      ¬ C.Computes (Unbounded.extInterpretation O.slice) (single (parity (10 ^ 11))) := by
  refine exists_validGapMCSPOracle_not_computes_parity_adaptive (d := 2) (q := 1) (s := 10)
    (fun m => by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · exact Nat.div_le_div_left (by omega) (by omega))
    C hd hq (by decide) (by omega) (by norm_num) ?_
  intro m ⟨k, _, hkop⟩
  have h2m : 2 ^ m ≤ 2 ^ 16 := by
    have h1 := har k
    rwa [hkop, oracleQueryArity_gate] at h1
  have hm : m ≤ 16 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2m
  interval_cases m <;> norm_num

end CslibFrontierTests.Computability.MCSP.AC0NonHardness
