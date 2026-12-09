/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Order
public import CslibFrontier.Crypto.Computational.NaorReingold.Security
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol

import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible

/-!
# Pseudorandomness of Unit-Exponent Naor–Reingold Keys under DDH

Bridges the unit-exponent key space `NRUnitKey q L = ZMod q × (Fin L → (ZMod q)ˣ)` used by the
FIPR OPRF (`CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol`) to the full-exponent Naor–Reingold
PRF (`CslibFrontier.Crypto.Computational.NaorReingold`, `NaorReingold.Security`):

1. **Statistical unit-key bridge** (`advantage_uniform_units_fun_le`, `advantage_nrUnitFn_nrFn_le`,
   `advantage_nrUnitWordRealGame_le`): for prime `q`, restricting each of the `L` bit-position
   exponents from `ZMod q` to `(ZMod q)ˣ` changes any randomized function test's acceptance
   probability by at most `1 - ((q - 1) / q)^L ≤ L / q`.
2. **Concrete fixed-group prefix-hybrid DDH bound** (`advantage_nrUnit_le_sum`): composes the
   `L / q` statistical bridge with `PrimeOrderGroupFamily.advantage_naorReingold_le_sum` to obtain
   an exact `∑ ddh + 2 * L / q` bound for `NRUnitKey` against any `OracleComp` adversary via
   `PrimeOrderGroupFamily.naorReingoldHopDDHDistinguisher`.
3. **Asymptotic word-level PRF security** (`negligible_nrUnitWordGame_of_DDH`): under `F.DDH setup`
   and polynomial-time `inLen`, every `IsOraclePPT encBool` adversary has negligible advantage
   distinguishing `nrUnitWordRealGame` from `F.naorReingoldWordIdealGame`.

## Scope and modeling boundaries

* **Concrete PMF distinguishers vs. certified word-level headline.** `advantage_nrUnit_le_sum`
  reuses `PrimeOrderGroupFamily.naorReingoldHopDDHDistinguisher` from
  `CslibFrontier.Crypto.Computational.NaorReingold` (a concrete fixed-group `2^k`-table PMF
  distinguisher without an `IsPPT` certificate). The asymptotic word-level headline
  `negligible_nrUnitWordGame_of_DDH` transfers DDH security through the certified lazy-sampling
  reduction in `CslibFrontier.Crypto.Computational.NaorReingold.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitFnRealGame`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nrFnRealGame`: unit-key and full-key Naor–Reingold
  function-test games.
* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitWordRealGame`: setup-parameterized word-level real
  `NRUnitKey` PRF game against `OracleDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.nrUnitEval_eq_naorReingoldEval`: definitional agreement
  between `nrUnitEval` and `PrimeOrderGroupFamily.naorReingoldEval`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_uniform_units_fun_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_nrUnitFn_nrFn_le`: total variation bound `≤ L / q`
  between uniform unit exponents and uniform `ZMod q` exponents for prime `q`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_nrUnit_le_sum`: concrete fixed-group prefix-hybrid
  DDH bound for `NRUnitKey` against any `OracleComp` adversary reusing
  `PrimeOrderGroupFamily.advantage_naorReingold_le_sum`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_nrUnitWordRealGame_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_nrUnitWordGame_of_DDH`: setup-averaged word-level
  statistical bridge and asymptotic DDH PRF security of `NRUnitKey` against `IsOraclePPT`
  adversaries.

## References

* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- `nrUnitEval` agrees definitionally with `PrimeOrderGroupFamily.naorReingoldEval`. -/
theorem nrUnitEval_eq_naorReingoldEval (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (k : NRUnitKey (F.order d) L) (x : BitString L) :
    nrUnitEval (F.generator d) k x =
      F.naorReingoldEval d k.1 (fun i => (k.2 i : ZMod (F.order d))) x :=
  rfl

/-- Unit-vector vs. full-vector total variation bound (`≤ L / q` for prime `q`). -/
theorem advantage_uniform_units_fun_le (q L : ℕ) [Fact q.Prime]
    (f : (Fin L → ZMod q) → PMF Bool) :
    Game.advantage
      ((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind fun u => f (fun i => (u i : ZMod q)))
      ((PMF.uniformOfFintype (Fin L → ZMod q)).bind f) ≤ (L : ℝ≥0) / (q : ℝ≥0) := by
  have hqprime : q.Prime := Fact.out
  have hqpos : 0 < q := hqprime.pos
  have hq1pos : 0 < q - 1 := Nat.sub_pos_of_lt hqprime.one_lt
  have : NeZero q := ⟨hqprime.ne_zero⟩
  let valMap : (Fin L → (ZMod q)ˣ) → (Fin L → ZMod q) := fun u i => (u i : ZMod q)
  have hvalInj : Function.Injective valMap := fun _ _ h => funext fun i => Units.ext (congrFun h i)
  let S : Finset (Fin L → ZMod q) := Finset.univ.image valMap
  have hcardU : Fintype.card (Fin L → (ZMod q)ˣ) = (q - 1) ^ L := by
    simp [Fintype.card_pi, ZMod.card_units_eq_totient, Nat.totient_prime hqprime]
  have hcardZ : Fintype.card (Fin L → ZMod q) = q ^ L := by simp [Fintype.card_pi, ZMod.card]
  have hcardS : S.card = (q - 1) ^ L :=
    (Finset.card_image_of_injective _ hvalInj).trans (by rw [Finset.card_univ, hcardU])
  let A : ℝ := ∑ α ∈ S, (f α true).toReal
  let B : ℝ := ∑ α ∈ Sᶜ, (f α true).toReal
  have hf_le1 (α) : (f α true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (f α) true)
  have hA_le : A ≤ ((q - 1 : ℕ) : ℝ) ^ L :=
    (Finset.sum_le_sum fun α _ => hf_le1 α).trans_eq (by simp [hcardS])
  have hB_le : B ≤ (q : ℝ) ^ L - ((q - 1 : ℕ) : ℝ) ^ L :=
    (Finset.sum_le_sum fun α _ => hf_le1 α).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl,
        Nat.cast_sub (Finset.card_le_univ S), hcardZ, hcardS, Nat.cast_pow, Nat.cast_pow])
  have hp1 : (((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind fun u =>
      f (valMap u)) true).toReal = A / ((q - 1 : ℕ) : ℝ) ^ L := by
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, hcardU]
    ennreal_to_real
    rw [← Finset.mul_sum, div_eq_inv_mul, Nat.cast_pow,
      ← Finset.sum_image (f := fun α => (f α true).toReal) (fun _ _ _ _ h => hvalInj h)]
  have hp2 : (((PMF.uniformOfFintype (Fin L → ZMod q)).bind f) true).toReal =
      (A + B) / (q : ℝ) ^ L := by
    simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, hcardZ]
    ennreal_to_real
    rw [← Finset.mul_sum, div_eq_inv_mul, Nat.cast_pow,
      show ∑ α : Fin L → ZMod q, (f α true).toReal = A + B from
        (Finset.sum_add_sum_compl S (fun α => (f α true).toReal)).symm]
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  change |(((PMF.uniformOfFintype (Fin L → (ZMod q)ˣ)).bind fun u => f (valMap u)) true).toReal -
      (((PMF.uniformOfFintype (Fin L → ZMod q)).bind f) true).toReal| ≤ (L : ℝ) / (q : ℝ)
  rw [hp1, hp2]
  have hqm1pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) ^ L := by positivity
  have hqLpos : (0 : ℝ) < (q : ℝ) ^ L := by positivity
  have hqm1_le : ((q - 1 : ℕ) : ℝ) ^ L ≤ (q : ℝ) ^ L :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le q 1) L
  have hbern := one_add_mul_le_pow (a := -(1 / (q : ℝ))) (by
    linarith [(div_le_one (Nat.cast_pos.mpr hqpos)).mpr (by exact_mod_cast hqpos : (1 : ℝ) ≤ q)]) L
  rw [show 1 + -(1 / (q : ℝ)) = ((q - 1 : ℕ) : ℝ) / (q : ℝ) by
    rw [Nat.cast_sub hqpos, Nat.cast_one, sub_div, div_self (Nat.cast_ne_zero.mpr hqprime.ne_zero)]
    ring, div_pow] at hbern
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hdivC := div_mul_cancel₀ (((q - 1 : ℕ) : ℝ) ^ L) (ne_of_gt hqLpos)
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩)
    (by linarith [show (L : ℝ) * -(1 / (q : ℝ)) = -((L : ℝ) / (q : ℝ)) by ring] :
      1 - ((q - 1 : ℕ) : ℝ) ^ L / (q : ℝ) ^ L ≤ (L : ℝ) / (q : ℝ))
  · have hAdiv := div_le_div_of_nonneg_left hA0 hqm1pos hqm1_le
    have hBdiv : B / (q : ℝ) ^ L ≤ 1 - ((q - 1 : ℕ) : ℝ) ^ L / (q : ℝ) ^ L :=
      (div_le_iff₀ hqLpos).mpr (by nlinarith)
    linarith [add_div A B ((q : ℝ) ^ L)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hqm1pos]
    nlinarith [div_mul_cancel₀ (A + B) (ne_of_gt hqLpos)]

section NRUnitSecurity

variable (F : PrimeOrderGroupFamily)

/-- Real `NRUnitKey` function-test game for an arbitrary randomized test `test`. -/
@[expose] noncomputable def nrUnitFnRealGame (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (NRUnitKey (F.order d) L)).bind fun k => test (nrUnitEval (F.generator d) k)

/-- Full `ZMod (F.order d)` Naor–Reingold function-test game for `test`. -/
@[expose] noncomputable def nrFnRealGame (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
    (PMF.uniformOfFintype (Fin L → ZMod (F.order d))).bind fun α =>
      test (F.naorReingoldEval d α₀ α)

/-- Statistical bridge between `NRUnitKey` and full `ZMod (F.order d)` Naor–Reingold (`≤ L / q`).
-/
theorem advantage_nrUnitFn_nrFn_le (d : F.Desc) (L : ℕ)
    (test : (BitString L → F.Carrier d) → PMF Bool) :
    Game.advantage (nrUnitFnRealGame F d L test) (nrFnRealGame F d L test) ≤
      (L : ℝ≥0) / (F.order d : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [show nrUnitFnRealGame F d L test = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α₀ =>
      (PMF.uniformOfFintype (Fin L → (ZMod (F.order d))ˣ)).bind fun u =>
        test (F.naorReingoldEval d α₀ (fun i => (u i : ZMod (F.order d)))) by
    unfold nrUnitFnRealGame
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    rfl]
  exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun α₀ =>
    advantage_uniform_units_fun_le (F.order d) L (fun α => test (F.naorReingoldEval d α₀ α))

/-- Concrete fixed-group prefix-hybrid DDH bound for `NRUnitKey` (`≤ ∑ ddh + 2 * L / q`) against
any adaptive `OracleComp` adversary, reusing `PrimeOrderGroupFamily.advantage_naorReingold_le_sum`
and `PrimeOrderGroupFamily.naorReingoldHopDDHDistinguisher`. -/
theorem advantage_nrUnit_le_sum (d : F.Desc) (L : ℕ)
    (adv : OracleComp (fun _ : BitString L => F.Carrier d) Bool) :
    Game.advantage (nrUnitFnRealGame F d L (F.naorReingoldEvalWithFn d L adv))
        (F.naorReingoldIdealGame d L adv) ≤
      (∑ k ∈ Finset.range L, Game.advantage
        ((F.ddhRealTupleLaw d).bind (F.naorReingoldHopDDHDistinguisher d L k adv))
        ((F.ddhRandomTupleLaw d).bind (F.naorReingoldHopDDHDistinguisher d L k adv))) +
        2 * (L : ℝ≥0) / (F.order d : ℝ≥0) := by
  refine (Game.advantage_triangle _ (F.naorReingoldRealGame d L adv) _).trans ?_
  have h1 : Game.advantage (nrUnitFnRealGame F d L (F.naorReingoldEvalWithFn d L adv))
      (F.naorReingoldRealGame d L adv) ≤ (L : ℝ≥0) / (F.order d : ℝ≥0) :=
    advantage_nrUnitFn_nrFn_le F d L (F.naorReingoldEvalWithFn d L adv)
  have h2 := F.advantage_naorReingold_le_sum d L adv
  rw [← div_eq_mul_inv] at h2
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Setup-parameterized word-level real `NRUnitKey` PRF game against `OracleDistinguisher`. -/
@[expose] noncomputable def nrUnitWordRealGame (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let k ← PMF.uniformOfFintype (NRUnitKey (F.order d) (inLen n))
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
      PMF.pure (F.naorReingoldWordOracle d (nrUnitEval (F.generator d) k) request.2))
    (adversary n (F.encDesc d))

/-- Pointwise-averaged statistical bridge between `nrUnitWordRealGame` and
`F.naorReingoldWordRealGame`. -/
theorem advantage_nrUnitWordRealGame_le (setup : ℕ → PMF F.Desc) (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordRealGame setup inLen adversary n) ≤
      (inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let run (d : F.Desc) (fn : BitString (inLen n) → F.Carrier d) : PMF Bool :=
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (F.naorReingoldWordOracle d fn request.2)) (adversary n (F.encDesc d))
  let g₁ (d : F.Desc) : Game := nrUnitFnRealGame F d (inLen n) (run d)
  let g₂ (d : F.Desc) : Game := nrFnRealGame F d (inLen n) (run d)
  have hpoint (d : F.Desc) :
      g₁ d true ≤ g₂ d true + (inLen n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ ∧
      g₂ d true ≤ g₁ d true + (inLen n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
    have hq0 : (F.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
    simpa only [div_eq_mul_inv, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hq0] using
      Game.apply_true_le_of_advantage_le (advantage_nrUnitFn_nrFn_le F d (inLen n) (run d))
  have hfin : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).one_le)) zero_le).trans_eq
      (by simp [PMF.tsum_coe]))
  let E : ℝ≥0∞ := (inLen n : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹
  have hE_ne : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin
  have hdir (a b : F.Desc → Game)
      (hab : ∀ d, a d true ≤ b d true + (inLen n : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
      (((setup n).bind a) true).toReal ≤ (((setup n).bind b) true).toReal + E.toReal := by
    have henn : ((setup n).bind a) true ≤ ((setup n).bind b) true + E := by
      simp only [PMF.bind_apply, E, ← ENNReal.tsum_mul_left, ← tsum_add]
      exact tsum_le_tsum fun d => (mul_le_mul_of_nonneg_left (hab d) zero_le).trans_eq (by ring)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, hE_ne⟩) henn
    ennreal_to_real at hto
    exact hto
  have h12' := hdir g₁ g₂ fun d => (hpoint d).1
  have h21' := hdir g₂ g₁ fun d => (hpoint d).2
  change Game.advantage ((setup n).bind g₁) ((setup n).bind g₂) ≤ _
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  unfold Game.succProbability
  change |(((setup n).bind g₁) true).toReal - (((setup n).bind g₂) true).toReal| ≤
    ((inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0)
  rw [show (((inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0) : ℝ) =
      E.toReal by
    simp only [E]
    ennreal_to_real
    rfl]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic DDH PRF security of the unit-exponent Naor–Reingold PRF (`nrUnitWordRealGame`)
against every `IsOraclePPT encBool` adversary. -/
theorem negligible_nrUnitWordGame_of_DDH {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {inLen : ℕ → ℕ}
    (hDDH : F.DDH setup) (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    Negligible fun n => Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) := by
  have h1 :=
    hDDH.negligible_expected_inv_order.polynomiallyBounded_mul hinLen.polynomiallyBounded
  have h2 := hDDH.negligible_naorReingoldWordGame_ideal hinLen hadversary
  have hle (n : ℕ) : Game.advantage (nrUnitWordRealGame F setup inLen adversary n)
        (F.naorReingoldWordIdealGame setup inLen adversary n) ≤
      (inLen n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage (F.naorReingoldWordRealGame setup inLen adversary n)
          (F.naorReingoldWordIdealGame setup inLen adversary n) :=
    (Game.advantage_triangle _ (F.naorReingoldWordRealGame setup inLen adversary n) _).trans
      (add_le_add (advantage_nrUnitWordRealGame_le F setup inLen adversary n) le_rfl)
  negligible using hle

end NRUnitSecurity

end Cslib.Crypto.Protocols.OPRF.FIPR
