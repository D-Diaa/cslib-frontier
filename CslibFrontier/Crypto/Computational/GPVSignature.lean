/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Probability.Conditioning

import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# GPV Salted Hash-and-Sign Signatures and Tight EUF-CMA → SIS Reduction

This module formalizes the salted lattice hash-and-sign signature scheme customarily attributed to
[GentryPeikertVaikuntanathan2008] (Section 6 / Theorem 6.1) as an instance of
`Cslib.Crypto.Protocols.ROMSignature.Scheme`, and proves both zero-error completeness
(`Cslib.Crypto.GPVSignature.gpvSig_correct`) and a tight concrete EUF-CMA reduction to the Short
Integer Solution (`SIS`) problem (`gpv_euf_cma_to_sis`, `gpv_euf_cma_to_sisAdvantage`).
(Bibliographic metadata only was checked for Section 6 in this pass; the full source PDF was not
inspected locally.)

## Salted ROM design and consistency

Signing a message `m` samples a fresh uniform salt `r ← Fin lam → Bool`, queries the random oracle
`H(m, r)` to obtain a syndrome `u ∈ (ZMod (2 ^ w))^n`, and returns `(r, e)` where `e` is sampled
from `T.samplePre tr u` using the same `DualRegev.GPVTrapdoor` key/trapdoor distribution `T`
across both correctness and unforgeability. Salting ensures repeated signing queries on the same
message hit previously queried ROM points with probability at most
`q_s * (q_s + q_h) / 2 ^ lam`, enabling fresh ROM programming without aborting.

## Tight reduction without `(q_h + 1)` loss

Given any `(q_s, q_h)`-call-bounded `ROMSignature.Forger` and any trapdoor-free short preimage
distribution `D` on `Fin m → ℤ` (supported on `[-bound, bound]^m`), `gpvSisSolver` answers every
fresh hash query `H(m, r)` by drawing `e ← D` and programming `H(m, r) := eᵀ A`, and answers
signing queries on `m` by drawing `r ← Unif`, `e ← D`, programming `H(m, r) := eᵀ A`, and
returning `(r, e)`. When the forger outputs a valid forgery `(m*, (r*, e*))` with `m*` never signed,
a deferred-resampling state simulation (`OracleComp.run_interpret_simulation_of_invariant`) shows
the stored preimage `e'` for `(m*, r*)` is drawn independently from `gpvCondPre D A u*`, so
`e* - e'` is a valid `SIS.IsSolution Aᵀ (2 * bound)` unless `e' = e*` (probability `≤ p_max`).

## Main definitions

* `Cslib.Crypto.GPVSignature.GPVBoundedVec`, `Cslib.Crypto.GPVSignature.gpvClampVec`: bounded
  integer vectors in `[-bound, bound]^m`.
* `Cslib.Crypto.GPVSignature.gpvSigScheme`: the salted GPV `ROMSignature.Scheme`.
* `Cslib.Crypto.GPVSignature.gpvSyndromeOf`, `Cslib.Crypto.GPVSignature.gpvJointDist`,
  `Cslib.Crypto.GPVSignature.gpvSyndromeDist`, `Cslib.Crypto.GPVSignature.gpvCondPre`:
  trapdoor-free syndrome and conditional preimage distributions.
* `Cslib.Crypto.GPVSignature.gpvSisSolver`, `Cslib.Crypto.GPVSignature.gpvSisSolverProbComp`,
  `Cslib.Crypto.GPVSignature.gpvSisProb`: explicit trapdoor-free SIS solvers.

## Main results

* `Cslib.Crypto.GPVSignature.gpvSig_correct`: zero-error completeness of `gpvSigScheme` under
  `T.SamplesShortPreimages`.
* `Cslib.Crypto.GPVSignature.gpvCosetGaussian_apply_le`: pointwise max-probability bound `p_max` for
  coset Gaussians.
* `Cslib.Crypto.GPVSignature.gpvSIS_norm_le`: Euclidean norm bound `‖z‖ ≤ 2 * √m * bound` for
  `SIS.IsSolution A (2 * bound)`.
* `Cslib.Crypto.GPVSignature.gpv_euf_cma_to_sis_under_trapGen`,
  `Cslib.Crypto.GPVSignature.gpv_euf_cma_to_sis`,
  `Cslib.Crypto.GPVSignature.gpv_euf_cma_to_sisAdvantage`: tight concrete EUF-CMA → SIS
  reductions.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.GPVSignature

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.DualRegev Cslib.Crypto.LWE.Trapdoor
open scoped BigOperators ENNReal NNReal _root_.Matrix

/-! ### Bounded integer vectors and norm bridges -/

/-- An integer vector in `Fin m → ℤ` with every coordinate bounded in magnitude by `bound`. -/
@[ext]
structure GPVBoundedVec (m bound : ℕ) where
  /-- The underlying integer vector. -/
  val : Fin m → ℤ
  /-- Coordinatewise `ℓ_∞` bound `|(val i)| ≤ bound`. -/
  bounded : ∀ i, (val i).natAbs ≤ bound

instance {m bound : ℕ} : DecidableEq (GPVBoundedVec m bound) := fun a b =>
  decidable_of_iff (a.val = b.val)
    ⟨GPVBoundedVec.ext, congrArg GPVBoundedVec.val⟩

instance {m bound : ℕ} : Finite (GPVBoundedVec m bound) :=
  Finite.of_injective
    (fun v : GPVBoundedVec m bound =>
      (⟨v.val, (gpvMem_boundedBoxFinset_iff v.val).mpr v.bounded⟩ :
        {e // e ∈ gpvBoundedBoxFinset m bound}))
    (fun _ _ h => GPVBoundedVec.ext (congrArg Subtype.val h))

/-- Clamp an integer to the symmetric interval `[-bound, bound]`. -/
@[expose] def gpvClampInt (bound : ℕ) (z : ℤ) : ℤ :=
  max (-(bound : ℤ)) (min (bound : ℤ) z)

/-- Every clamped integer has magnitude at most `bound`. -/
theorem gpvClampInt_natAbs_le (bound : ℕ) (z : ℤ) : (gpvClampInt bound z).natAbs ≤ bound := by
  unfold gpvClampInt
  omega

private theorem gpvClampInt_eq_self {bound : ℕ} {z : ℤ} (hz : z.natAbs ≤ bound) :
    gpvClampInt bound z = z := by
  unfold gpvClampInt
  omega

/-- Clamp an integer vector coordinatewise into `GPVBoundedVec m bound`. -/
@[expose] def gpvClampVec {m : ℕ} (bound : ℕ) (e : Fin m → ℤ) : GPVBoundedVec m bound :=
  ⟨fun i => gpvClampInt bound (e i), fun i => gpvClampInt_natAbs_le bound (e i)⟩

private theorem gpvClampVec_val_eq_self {m bound : ℕ} {e : Fin m → ℤ}
    (he : ∀ i, (e i).natAbs ≤ bound) :
    (gpvClampVec bound e).val = e :=
  funext fun i => gpvClampInt_eq_self (he i)

/-- Coordinatewise `ℓ_∞` bound `B` implies Euclidean norm bound `√m * B`. -/
theorem gpvNorm_le_of_natAbs_le {m B : ℕ} {z : Fin m → ℤ} (hz : ∀ i, (z i).natAbs ≤ B) :
    ‖gpvIntToEuclid z‖ ≤ Real.sqrt m * B := by
  have hsq : ‖gpvIntToEuclid z‖ ^ 2 ≤ (Real.sqrt m * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖(gpvIntToEuclid z) i‖ ^ 2
        ≤ ∑ _i : Fin m, (B : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hzi : |(z i : ℝ)| ≤ (B : ℝ) := by
            rw [← Int.cast_abs]
            exact_mod_cast (Int.abs_eq_natAbs (z i) ▸ Int.ofNat_le.mpr (hz i))
          have hsqi : |(z i : ℝ)| ^ 2 ≤ (B : ℝ) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]; exact hzi)
          simpa [gpvIntToEuclid, Real.norm_eq_abs] using hsqi
      _ = (m : ℝ) * (B : ℝ) ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))

/-- Every `ℓ_∞`-bounded SIS solution for `2 * bound` has Euclidean norm at most
`2 * (√m * bound)`. -/
theorem gpvSIS_norm_le {n m w bound : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod (2 ^ w))}
    {z : Fin m → ℤ} (hz : SIS.IsSolution A (2 * bound) z) :
    ‖gpvIntToEuclid z‖ ≤ 2 * (Real.sqrt m * bound) := by
  have hnat : ∀ i, (z i).natAbs ≤ 2 * bound := fun i =>
    Int.ofNat_le.mp (Int.abs_eq_natAbs (z i) ▸ hz.2.1 i)
  calc ‖gpvIntToEuclid z‖ ≤ Real.sqrt m * ((2 * bound : ℕ) : ℝ) := gpvNorm_le_of_natAbs_le hnat
    _ = 2 * (Real.sqrt m * bound) := by
        push_cast
        ring

/-- Pointwise upper bound on the coset discrete Gaussian probability mass `p_max(D_{Λ_q^u, s})`. -/
theorem gpvCosetGaussian_apply_le {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (s : ℝ) (hs : 0 < s) (t e : Fin m → ℤ) :
    gpvCosetGaussian A s hs t e ≤
      ENNReal.ofReal (1 / ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t)) := by
  by_cases he : castVector w e ᵥ* A = castVector w t ᵥ* A
  · rw [gpvCosetGaussian_apply s hs t e he]
    let : DiscreteTopology (gpvKernelLattice A) := gpvKernelLattice_discreteTopology A
    have hmass_pos :
        0 < ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t) :=
      ZLattice.gaussianMass_pos (gpvKernelLattice A) s hs (-gpvIntToEuclid t)
    rw [← ENNReal.ofReal_div_of_pos hmass_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff_of_pos_right hmass_pos]
    unfold ProbabilityTheory.gaussianWeight
    refine Real.exp_le_one_iff.mpr ?_
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) (sq_nonneg _))
  · have hz : gpvCosetGaussian A s hs t e = 0 := by
      let : DiscreteTopology (gpvKernelLattice A) := gpvKernelLattice_discreteTopology A
      rw [gpvCosetGaussian, PMF.map_apply]
      refine (tsum_congr fun v => ?_).trans tsum_zero
      refine ite_eq_right fun hEq => he ?_
      have hv_ker := (gpvMem_kernelLattice_iff A v.val).mp v.property
      obtain ⟨wvec, hwvec, hveq⟩ := hv_ker
      have hdec : gpvEuclidToInt v.val = wvec := by
        rw [← hveq, gpvEuclidToInt_intToEuclid]
      rw [hEq, hdec, gpvCastVector_add, Matrix.add_vecMul, hwvec, add_zero]
    rw [hz]
    exact bot_le

/-! ### Salted GPV hash-and-sign signature scheme -/

/-- A `lam`-bit salt for randomized GPV signing. -/
abbrev GPVSalt (lam : ℕ) := Fin lam → Bool

/-- A salted GPV signature `(r, e)` consisting of salt `r` and short preimage `e ∈ ℤ^m`. -/
abbrev GPVSig (m lam : ℕ) := GPVSalt lam × (Fin m → ℤ)

/-- Syndrome map `e ↦ eᵀ A` modulo `2 ^ w` matching `DualRegev`. -/
@[expose] def gpvSyndromeOf {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (e : Fin m → ℤ) : Fin n → ZMod (2 ^ w) :=
  castVector w e ᵥ* A

/-- The salted GPV hash-and-sign signature scheme using the same `DualRegev.GPVTrapdoor`
key/trapdoor distribution `T` for key generation, signing, and security. -/
@[expose] noncomputable def gpvSigScheme {n m w : ℕ} {Trapdoor : Type}
    (T : GPVTrapdoor n m w Trapdoor) (M : Type) (lam bound : ℕ) :
    ROMSignature.Scheme (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) Trapdoor M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)) where
  keyGen := ProbComp.eval T.trapGen
  SignCoins := GPVSalt lam × ((Fin n → ZMod (2 ^ w)) → GPVBoundedVec m bound)
  signCoins tr _ :=
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      (PMF.pi fun u => (ProbComp.eval (T.samplePre tr u)).map (gpvClampVec bound)).map (r, ·)
  sign _ msg coins := do
    let u ← OracleComp.query (msg, coins.1)
    return (coins.1, (coins.2 u).val)
  verify A msg sig := do
    let u ← OracleComp.query (msg, sig.1)
    return decide (gpvSyndromeOf A sig.2 = u ∧ ∀ i, (sig.2 i).natAbs ≤ bound)

/-- Zero-error completeness of `gpvSigScheme`: whenever `T.SamplesShortPreimages bound`, every
honest signature verifies with probability `1` against any initial random-oracle cache. -/
theorem gpvSig_correct {n m w lam bound : ℕ} {Trapdoor M : Type} [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound) :
    (gpvSigScheme T M lam bound).Correct := by
  intro keys hkeys msg coins hcoins cache signed hsigned verified hverified
  rcases coins with ⟨r, table⟩
  supp_cases hcoins [gpvSigScheme] with ⟨r', table', htable, heq⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  simp only [gpvSigScheme, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hsigned
  supp_cases hsigned with ⟨⟨u, cache'⟩, horacle, rfl⟩
  have hlookup : cache'.lookup (msg, r') = some u := by
    cases hloc : cache.lookup (msg, r') <;>
      supp_cases horacle [ROMSignature.oracle, memoize, hloc]
    · simp
    · exact hloc
  have htab_u := (PMF.mem_support_pi_iff _ table').mp htable u
  supp_cases htab_u with ⟨e, he_supp, he_eq⟩
  obtain ⟨hsyn, hshort⟩ := hT keys hkeys u e he_supp
  have hval : (table' u).val = e := by
    rw [← he_eq]
    exact gpvClampVec_val_eq_self hshort
  simp only [gpvSigScheme, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hverified
  change verified ∈ (((ROMSignature.oracle (Fin n → ZMod (2 ^ w)) (msg, r')).run cache').bind
    fun x => PMF.pure (decide (gpvSyndromeOf keys.1 (table' u).val = x.1 ∧
      ∀ i, ((table' u).val i).natAbs ≤ bound), x.2)).support at hverified
  rw [ROMSignature.run_oracle_of_lookup_eq_some hlookup, PMF.pure_bind,
    PMF.mem_support_pure_iff] at hverified
  rw [hverified]
  simp only [hval, gpvSyndromeOf, hsyn, hshort, and_self, decide_true, implies_true]

/-! ### Trapdoor-free syndrome and conditional preimage decomposition -/

/-- Joint distribution `(eᵀ A, e)` for `e ← D`. -/
@[expose] noncomputable def gpvJointDist {n m w : ℕ} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    PMF ((Fin n → ZMod (2 ^ w)) × (Fin m → ℤ)) :=
  D.map fun e => (gpvSyndromeOf A e, e)

/-- Marginal syndrome distribution `eᵀ A` for `e ← D`. -/
@[expose] noncomputable def gpvSyndromeDist {n m w : ℕ} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : PMF (Fin n → ZMod (2 ^ w)) :=
  (gpvJointDist D A).map Prod.fst

/-- Conditional preimage distribution of `e ← D` given `eᵀ A = u`. -/
@[expose] noncomputable def gpvCondPre {n m w : ℕ} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (u : Fin n → ZMod (2 ^ w)) : PMF (Fin m → ℤ) :=
  PMF.conditionalSnd (gpvJointDist D A) u

/-- Disintegration of `gpvJointDist` into `gpvSyndromeDist` followed by `gpvCondPre`. -/
theorem gpvBind_condPre_eq_joint {n m w : ℕ} (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (gpvSyndromeDist D A).bind (fun u => (gpvCondPre D A u).map (u, ·)) = gpvJointDist D A :=
  PMF.bind_conditionalSnd (gpvJointDist D A)

private theorem gpvMem_support_condPre {n m w : ℕ} {D : PMF (Fin m → ℤ)}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {u : Fin n → ZMod (2 ^ w)}
    (hu : u ∈ (gpvSyndromeDist D A).support) {e : Fin m → ℤ}
    (he : e ∈ (gpvCondPre D A u).support) :
    gpvSyndromeOf A e = u ∧ e ∈ D.support := by
  have hmem := (PMF.mem_support_conditionalSnd_iff (gpvJointDist D A) u hu e).mp he
  supp_cases hmem [gpvJointDist] with ⟨e', he', hsyn, rfl⟩
  exact ⟨hsyn, he'⟩

/-! ### Explicit trapdoor-free SIS solver -/

private abbrev GPVSisCache (n m w lam : ℕ) (M : Type) :=
  List ((M × GPVSalt lam) × ((Fin n → ZMod (2 ^ w)) × Option (Fin m → ℤ)))

private noncomputable def gpvSisHandler {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (D : PMF (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (q : M ⊕ (M × GPVSalt lam)) →
      StateT (GPVSisCache n m w lam M × List M) PMF
        (ROMSignature.ForgerSpec M (M × GPVSalt lam) (GPVSig m lam) (Fin n → ZMod (2 ^ w)) q)
  | .inl msg => fun (cache, signed) =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      D.map fun e =>
        ((r, e), (((msg, r), (gpvSyndromeOf A e, none)) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    match cache.lookup x with
    | some (u, _) => PMF.pure (u, (cache, signed))
    | none => D.map fun e =>
      (gpvSyndromeOf A e, ((x, (gpvSyndromeOf A e, some e)) :: cache, signed))

private def gpvSisExtract {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (cache : GPVSisCache n m w lam M) (msig : M × GPVSig m lam) : Fin m → ℤ :=
  let (msg, sig) := msig
  let (salt, eStar) := sig
  match cache.lookup (msg, salt) with
  | some (_, some e') => eStar - e'
  | _ => 0

/-- Explicit trapdoor-free SIS solver from any `ROMSignature.Forger` and short sampler `D`:
given `A_sis ∈ ℤ_{2^w}^{n × m}`, runs `forger` on public key `A_sisᵀ` with a programmed preimage
cache and returns `e* - e'`. -/
noncomputable def gpvSisSolver {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (D : PMF (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (A_sis : Matrix (Fin n) (Fin m) (ZMod (2 ^ w))) : PMF (Fin m → ℤ) :=
  forger.coins.bind fun coins =>
    ((OracleComp.interpret (gpvSisHandler D A_sisᵀ)
      (forger.forge A_sisᵀ coins)).run ([], [])).map fun res =>
        let (msig, cache, _) := res
        gpvSisExtract cache msig

/-- Success probability of `gpvSisSolver` under uniform SIS matrices `A_sis ∈ ℤ_{2^w}^{n × m}`. -/
noncomputable def gpvSisProb {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (bound : ℕ) (D : PMF (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w))) : ℝ≥0 :=
  Game.succProbability do
    let A_sis ← PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod (2 ^ w)))
    let z ← gpvSisSolver D forger A_sis
    return decide (SIS.IsSolution A_sis (2 * bound) z)

/-- Success probability of `gpvSisSolver` on transposed trapdoor-generated matrices `Aᵀ`. -/
noncomputable def gpvSisProbUnder {n m w lam : ℕ} {Trapdoor M : Type} [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (bound : ℕ) (D : PMF (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w))) : ℝ≥0 :=
  Game.succProbability do
    let keys ← ProbComp.eval T.trapGen
    let z ← gpvSisSolver D forger keys.1ᵀ
    return decide (SIS.IsSolution keys.1ᵀ (2 * bound) z)

private noncomputable def gpvSisHandlerProbComp {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (preProg : ProbComp (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (q : M ⊕ (M × GPVSalt lam)) →
      StateT (GPVSisCache n m w lam M × List M) ProbComp
        (ROMSignature.ForgerSpec M (M × GPVSalt lam) (GPVSig m lam) (Fin n → ZMod (2 ^ w)) q)
  | .inl msg => fun (cache, signed) => do
    let r ← ProbComp.uniform (GPVSalt lam)
    let e ← preProg
    return ((r, e), (((msg, r), (gpvSyndromeOf A e, none)) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    match cache.lookup x with
    | some (u, _) => pure (u, (cache, signed))
    | none => do
      let e ← preProg
      return (gpvSyndromeOf A e, ((x, (gpvSyndromeOf A e, some e)) :: cache, signed))

/-- `ProbComp` SIS solver directly compatible with `Cslib.Crypto.sisAdvantage`. -/
noncomputable def gpvSisSolverProbComp {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (preProg : ProbComp (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (coinsProg : ProbComp forger.Coins)
    (A_sis : Matrix (Fin n) (Fin m) (ZMod (2 ^ w))) : ProbComp (Fin m → ℤ) := do
  let coins ← coinsProg
  let res ← (OracleComp.interpret (gpvSisHandlerProbComp preProg A_sisᵀ)
    (forger.forge A_sisᵀ coins)).run ([], [])
  let (msig, cache, _) := res
  return gpvSisExtract cache msig

private theorem eval_gpvSisHandlerProbComp {n m w lam : ℕ} {M : Type} [DecidableEq M]
    (preProg : ProbComp (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (q : M ⊕ (M × GPVSalt lam)) (st : GPVSisCache n m w lam M × List M) :
    ProbComp.eval (gpvSisHandlerProbComp preProg A q st) =
      gpvSisHandler (ProbComp.eval preProg) A q st := by
  cases q with
  | inl msg =>
    simp only [gpvSisHandlerProbComp, gpvSisHandler, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map]
    rfl
  | inr x =>
    simp only [gpvSisHandlerProbComp, gpvSisHandler]
    cases st.1.lookup x with
    | some v => simp [ProbComp.eval_pure]
    | none =>
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
      rfl

/-- When `D` and `forger.coins` are realized by `ProbComp` programs, `gpvSisProb` equals
`Cslib.Crypto.sisAdvantage`. -/
theorem gpvSisProb_eq_sisAdvantage {n m w lam bound : ℕ} {M : Type} [DecidableEq M]
    (preProg : ProbComp (Fin m → ℤ))
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (coinsProg : ProbComp forger.Coins) (hcoins : ProbComp.eval coinsProg = forger.coins) :
    gpvSisProb bound (ProbComp.eval preProg) forger =
      sisAdvantage (2 ^ w) (2 * bound) (gpvSisSolverProbComp preProg forger coinsProg) := by
  unfold gpvSisProb sisAdvantage sisExperiment
  congr 1
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_congr_on_support _ _ _ fun A_sis _ => ?_
  congr 1
  simp only [gpvSisSolverProbComp, gpvSisSolver, ProbComp.eval_bind, ProbComp.eval_pure, hcoins,
    PMF.map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  rw [OracleComp.map_run_interpret ProbComp.isMonadHom_eval]
  have hEq : gpvSisHandler (M := M) (lam := lam) (ProbComp.eval preProg) A_sisᵀ =
      fun q st => ProbComp.eval (gpvSisHandlerProbComp preProg A_sisᵀ q st) :=
    funext fun q => funext fun st => (eval_gpvSisHandlerProbComp preProg A_sisᵀ q st).symm
  rw [hEq]

/-! ### Game-hopping security proof (Hops 0 → 4) -/

section GameHops

variable {n m w lam bound : ℕ} {Trapdoor M : Type} [DecidableEq M]

private abbrev GPVDigest (n w : ℕ) := Fin n → ZMod (2 ^ w)
private abbrev GPVQuery (M : Type) (lam : ℕ) := M × GPVSalt lam
private abbrev GPVBasicState (n w lam : ℕ) (M : Type) :=
  List (GPVQuery M lam × GPVDigest n w) × List M
private abbrev GPVTaggedState (n w lam : ℕ) (M : Type) :=
  List (GPVQuery M lam × (GPVDigest n w × Bool)) × List M

/-- Final verification continuation of `ROMSignature.eufCmaGame` for `gpvSigScheme`. -/
private noncomputable def gpvVerifyPost (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (bound : ℕ) :
    (M × GPVSig m lam) × GPVBasicState n w lam M → PMF Bool
  | ((msg, sig), (cache, signed)) =>
    ((OracleComp.interpret (ROMSignature.oracle (GPVDigest n w))
      (do
        let u ← OracleComp.query (msg, sig.1)
        return decide (gpvSyndromeOf A sig.2 = u ∧ ∀ i, (sig.2 i).natAbs ≤ bound))).run
      cache).map fun verified => verified.1 && !signed.contains msg

/-- Hop 1 handler: overwrite `(msg, r) ↦ u` freshly using `T.samplePre tr u`. -/
private noncomputable def gpvHandler1 (T : GPVTrapdoor n m w Trapdoor) (tr : Trapdoor) :
    (q : M ⊕ GPVQuery M lam) →
      StateT (GPVBasicState n w lam M) PMF
        (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
  | .inl msg => fun (cache, signed) =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      (PMF.uniformOfFintype (GPVDigest n w)).bind fun u =>
        (ProbComp.eval (T.samplePre tr u)).map fun e =>
          ((r, e), (((msg, r), u) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    (ROMSignature.oracle (GPVDigest n w) x cache).map fun ans => (ans.1, (ans.2, signed))

/-- Hop 2 handler: replace `T.samplePre tr u` by `gpvCondPre D A u`. -/
private noncomputable def gpvHandler2 (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (q : M ⊕ GPVQuery M lam) →
      StateT (GPVBasicState n w lam M) PMF
        (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
  | .inl msg => fun (cache, signed) =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      (PMF.uniformOfFintype (GPVDigest n w)).bind fun u =>
        (gpvCondPre D A u).map fun e =>
          ((r, e), (((msg, r), u) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    (ROMSignature.oracle (GPVDigest n w) x cache).map fun ans => (ans.1, (ans.2, signed))

/-- Hop 3 handler: replace uniform digests by `gpvSyndromeDist D A`. -/
private noncomputable def gpvHandler3 (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (q : M ⊕ GPVQuery M lam) →
      StateT (GPVBasicState n w lam M) PMF
        (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
  | .inl msg => fun (cache, signed) =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      (gpvSyndromeDist D A).bind fun u =>
        (gpvCondPre D A u).map fun e =>
          ((r, e), (((msg, r), u) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    (memoize (fun _ => gpvSyndromeDist D A) x cache).map fun ans => (ans.1, (ans.2, signed))

/-- Hop 3' tagged handler: records `false` on signing overwrites and `true` on hash queries. -/
private noncomputable def gpvHandler3Tagged (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    (q : M ⊕ GPVQuery M lam) →
      StateT (GPVTaggedState n w lam M) PMF
        (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
  | .inl msg => fun (cache, signed) =>
    (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
      (gpvSyndromeDist D A).bind fun u =>
        (gpvCondPre D A u).map fun e =>
          ((r, e), (((msg, r), (u, false)) :: cache, msg :: signed))
  | .inr x => fun (cache, signed) =>
    match cache.lookup x with
    | some (u, _) => PMF.pure (u, (cache, signed))
    | none => (gpvSyndromeDist D A).map fun u =>
      (u, ((x, (u, true)) :: cache, signed))

private theorem gpvHandler_eq_lazyProgram (T : GPVTrapdoor n m w Trapdoor) (tr : Trapdoor) :
    ROMSignature.handler (gpvSigScheme T M lam bound) tr =
      RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (GPVDigest n w))
        (fun _ : M => true) (fun _ h => absurd rfl (Bool.eq_false_iff.mp h))
        (fun msg => (gpvSigScheme T M lam bound).signCoins tr msg)
        (fun msg coins => (msg, coins.1))
        (fun msg coins u signed => ((coins.1, (coins.2 u).val), msg :: signed)) := by
  funext q st
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [ROMSignature.handler, gpvSigScheme, RandomOracle.lazyProgramHandler, dite_true,
      ROMSignature.oracle, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
  · simp only [ROMSignature.handler, RandomOracle.lazyProgramHandler, ROMSignature.oracle,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map]
    rfl

private theorem gpvOverwrite_eq_handler1 (T : GPVTrapdoor n m w Trapdoor)
    (hT : T.SamplesShortPreimages bound) {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {tr : Trapdoor}
    (hkeys : (A, tr) ∈ (ProbComp.eval T.trapGen).support) :
    RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (GPVDigest n w))
      (fun _ : M => true) (fun _ h => absurd rfl (Bool.eq_false_iff.mp h))
      (fun msg => (gpvSigScheme T M lam bound).signCoins tr msg)
      (fun msg coins => (msg, coins.1))
      (fun msg coins u signed => ((coins.1, (coins.2 u).val), msg :: signed)) =
    gpvHandler1 T tr := by
  funext q st
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [RandomOracle.overwriteProgramHandler, dite_true, gpvSigScheme, gpvHandler1,
      pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
    have heval : (PMF.pi fun u' =>
        (ProbComp.eval (T.samplePre tr u')).map (gpvClampVec bound)).map
          (fun tab => (tab u).val) = ProbComp.eval (T.samplePre tr u) := by
      have h1 : (PMF.pi fun u' =>
          (ProbComp.eval (T.samplePre tr u')).map (gpvClampVec bound)).map
            (fun tab => (tab u).val) =
          ((ProbComp.eval (T.samplePre tr u)).map (gpvClampVec bound)).map GPVBoundedVec.val := by
        rw [← PMF.pi_map_eval (p := fun u' =>
          (ProbComp.eval (T.samplePre tr u')).map (gpvClampVec bound)) u, PMF.map_comp]
        rfl
      rw [h1, PMF.map_comp]
      conv_rhs => rw [← PMF.map_id (ProbComp.eval (T.samplePre tr u))]
      simp only [PMF.map, Function.comp_def]
      exact PMF.bind_congr_on_support _ _ _ fun e he => by
        rw [gpvClampVec_val_eq_self (hT (A, tr) hkeys u e he).2, id_eq]
    rw [← heval]
    simp [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  · simp only [RandomOracle.overwriteProgramHandler, gpvHandler1, ROMSignature.oracle]

private theorem gpvHop01_closeTo (T : GPVTrapdoor n m w Trapdoor)
    (hT : T.SamplesShortPreimages bound) {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {tr : Trapdoor}
    (hkeys : (A, tr) ∈ (ProbComp.eval T.trapGen).support)
    {prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)}
    {q_s q_h : ℕ}
    (hqS : OracleComp.IsCostBounded ROMSignature.signingCost prog q_s)
    (hqH : OracleComp.IsCostBounded ROMSignature.hashCost prog q_h) :
    CloseTo
      ((OracleComp.interpret (ROMSignature.handler (gpvSigScheme T M lam bound) tr) prog).run
        ([], []))
      ((OracleComp.interpret (gpvHandler1 T tr) prog).run ([], []))
      ((q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹) := by
  rw [gpvHandler_eq_lazyProgram, ← gpvOverwrite_eq_handler1 T hT hkeys]
  have hminEnt : ∀ msg : M, true = true → ∀ q : GPVQuery M lam,
      (((gpvSigScheme T M lam bound).signCoins tr msg).map fun coins => (msg, coins.1)) q ≤
        ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
    intro msg _ q
    have hfst : ((gpvSigScheme T M lam bound).signCoins tr msg).map Prod.fst =
        PMF.uniformOfFintype (GPVSalt lam) := by
      simp only [gpvSigScheme, PMF.map_bind, PMF.map_comp, Function.comp_def]
      change (PMF.uniformOfFintype (GPVSalt lam)).bind
        (fun r => (PMF.pi _).map (Function.const _ r)) = _
      simp only [PMF.map_const, PMF.bind_pure]
    have hcomp : ((gpvSigScheme T M lam bound).signCoins tr msg).map (fun c => (msg, c.1)) =
        (((gpvSigScheme T M lam bound).signCoins tr msg).map Prod.fst).map (msg, ·) :=
      (PMF.map_comp _ _ _).symm
    rw [hcomp, hfst]
    refine RandomOracle.map_comp_apply_le_of_injective (g := id)
      (fun _ _ h => (Prod.mk.inj h).2) (fun r => ?_) q
    simp only [PMF.map_id, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, le_rfl]
  have hqS' : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (fun _ => 0)) prog q_s :=
    hqS.of_le fun q => by cases q <;> simp [ROMSignature.signingCost]
  have hqH' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog q_h :=
    hqH.of_le fun q => by cases q <;> simp [ROMSignature.hashCost]
  simpa only [List.length_nil, zero_add] using
    RandomOracle.closeTo_run_lazyProgramHandler_overwriteProgramHandler
      (PMF.uniformOfFintype (GPVDigest n w))
      (fun _ : M => true) (fun _ h => absurd rfl (Bool.eq_false_iff.mp h))
      (fun msg => (gpvSigScheme T M lam bound).signCoins tr msg)
      (fun msg coins => (msg, coins.1))
      (fun msg coins u signed => ((coins.1, (coins.2 u).val), msg :: signed))
      hminEnt hqS' hqH' [] []

private theorem gpvHop12_closeTo (T : GPVTrapdoor n m w Trapdoor) (D : PMF (Fin m → ℤ))
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {tr : Trapdoor} {ε_pre : ℝ≥0∞}
    (hpre : ∀ u, CloseTo (ProbComp.eval (T.samplePre tr u)) (gpvCondPre D A u) ε_pre)
    {prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)}
    {q_s : ℕ} (hqS : OracleComp.IsCostBounded ROMSignature.signingCost prog q_s) :
    CloseTo
      ((OracleComp.interpret (gpvHandler1 T tr) prog).run ([], []))
      ((OracleComp.interpret (gpvHandler2 D A) prog).run ([], []))
      ((q_s : ℝ≥0∞) * ε_pre) := by
  rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine hqS.closeTo_runWith (fun q st => ?_) ([], [])
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [ROMSignature.signingCost, Nat.cast_one, one_mul, gpvHandler1, gpvHandler2]
    peel_binds r u
    exact (hpre u).map _
  · simp [ROMSignature.signingCost, gpvHandler1, gpvHandler2]

private theorem gpvHop23_closeTo (D : PMF (Fin m → ℤ))
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {ε_syn : ℝ≥0∞}
    (hsyn : CloseTo (PMF.uniformOfFintype (GPVDigest n w)) (gpvSyndromeDist D A) ε_syn)
    {prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)}
    {Q : ℕ} (hQ : OracleComp.IsQueryBounded prog Q) :
    CloseTo
      ((OracleComp.interpret (gpvHandler2 D A) prog).run ([], []))
      ((OracleComp.interpret (gpvHandler3 D A) prog).run ([], []))
      ((Q : ℝ≥0∞) * ε_syn) := by
  rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine hQ.closeTo_runWith (fun q st => ?_) ([], [])
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [Nat.cast_one, one_mul, gpvHandler2, gpvHandler3]
    exact CloseTo.bind_right _ fun r _ => hsyn.bind_left _
  · simp only [Nat.cast_one, one_mul, gpvHandler2, gpvHandler3, ROMSignature.oracle]
    cases hlook : cache.lookup x with
    | some u =>
      simp only [memoize_of_some _ _ _ _ hlook]
      exact (CloseTo.refl _).mono bot_le
    | none =>
      simp only [memoize_of_none _ _ _ hlook]
      exact (hsyn.bind_left _).map _

private def gpvStripTags (st : GPVTaggedState n w lam M) : GPVBasicState n w lam M :=
  (st.1.map fun e => (e.1, e.2.1), st.2)

private theorem gpvLookup_stripTags (cache : List (GPVQuery M lam × (GPVDigest n w × Bool)))
    (x : GPVQuery M lam) :
    (cache.map fun e => (e.1, e.2.1)).lookup x = (cache.lookup x).map Prod.fst := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.lookup_cons]
    cases (x == k) <;> simp [ih]

private theorem gpvHandler3Tagged_map_strip (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)) :
    ((OracleComp.interpret (gpvHandler3Tagged D A) prog).run ([], [])).map
        (fun (a, st) => (a, gpvStripTags st)) =
      (OracleComp.interpret (gpvHandler3 D A) prog).run ([], []) := by
  refine OracleComp.run_interpret_map_state (gpvHandler3Tagged D A) (gpvHandler3 D A)
    gpvStripTags (fun q st => ?_) prog ([], [])
  rcases q, st with ⟨msg | x, cache, signed⟩
  · simp only [gpvHandler3Tagged, gpvHandler3, gpvStripTags, PMF.map_bind, PMF.map_comp,
      Function.comp_def, List.map_cons]
  · simp only [gpvHandler3Tagged, gpvHandler3, gpvStripTags]
    cases hlook : cache.lookup x with
    | some v =>
      have hlook' : (cache.map fun e => (e.1, e.2.1)).lookup x = some v.1 := by
        rw [gpvLookup_stripTags, hlook]
        rfl
      simp [memoize_of_some _ _ _ _ hlook']
    | none =>
      have hlook' : (cache.map fun e => (e.1, e.2.1)).lookup x = none := by
        rw [gpvLookup_stripTags, hlook]
        rfl
      simp [memoize_of_none _ _ _ hlook', PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]

private def GPVTaggedInv (D : PMF (Fin m → ℤ)) (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (st : GPVTaggedState n w lam M) : Prop :=
  ∀ x u b, (x, (u, b)) ∈ st.1 → (b = false → x.1 ∈ st.2) ∧ u ∈ (gpvSyndromeDist D A).support

private theorem gpvTaggedInv_preserve (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (q : M ⊕ GPVQuery M lam) (st : GPVTaggedState n w lam M) (hst : GPVTaggedInv D A st)
    (a : ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w) q)
    (st' : GPVTaggedState n w lam M)
    (hmem : (a, st') ∈ (gpvHandler3Tagged D A q st).support) :
    GPVTaggedInv D A st' := by
  rcases q, st with ⟨msg | x, cache, signed⟩
  · supp_cases hmem [gpvHandler3Tagged] with ⟨r, u, hu, e, -, -, rfl⟩
    intro x' u' b' hmem'
    rcases List.mem_cons.mp hmem' with hhd | htl
    · obtain ⟨rfl, hpair⟩ := Prod.mk.inj hhd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨fun _ => List.mem_cons_self, hu⟩
    · exact ⟨fun hb => List.mem_cons_of_mem _ ((hst x' u' b' htl).1 hb), (hst x' u' b' htl).2⟩
  · simp only [gpvHandler3Tagged] at hmem
    cases hlook : cache.lookup x with
    | some v =>
      rw [hlook] at hmem
      have heq : (a, st') = (v.1, (cache, signed)) := by
        simpa [PMF.mem_support_pure_iff] using hmem
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      exact hst
    | none =>
      rw [hlook] at hmem
      supp_cases hmem with ⟨u, hu, rfl, rfl⟩
      intro x' u' b' hmem'
      rcases List.mem_cons.mp hmem' with hhd | htl
      · obtain ⟨rfl, hpair⟩ := Prod.mk.inj hhd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨fun h => Bool.noConfusion h, hu⟩
      · exact hst x' u' b' htl

private noncomputable def gpvExpandCache (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    List (GPVQuery M lam × (GPVDigest n w × Bool)) → PMF (GPVSisCache n m w lam M)
  | [] => PMF.pure []
  | (x, (u, false)) :: tl => (gpvExpandCache D A tl).map fun c' => (x, (u, none)) :: c'
  | (x, (u, true)) :: tl =>
    (gpvCondPre D A u).bind fun e =>
      (gpvExpandCache D A tl).map fun c' => (x, (u, some e)) :: c'

private theorem gpvExpandCache_lookup_eq_fst (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool)))
    {c' : GPVSisCache n m w lam M} (hc' : c' ∈ (gpvExpandCache D A cache).support)
    (x : GPVQuery M lam) :
    (c'.lookup x).map Prod.fst = (cache.lookup x).map Prod.fst := by
  induction cache generalizing c' with
  | nil =>
    have hnil : c' = [] := by simpa [gpvExpandCache] using hc'
    subst hnil
    rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u, b⟩
    cases b with
    | false =>
      supp_cases hc' [gpvExpandCache] with ⟨tl', htl', rfl⟩
      simp only [List.lookup_cons]
      cases (x == k) <;> [exact ih htl'; rfl]
    | true =>
      supp_cases hc' [gpvExpandCache] with ⟨e, -, tl', htl', rfl⟩
      simp only [List.lookup_cons]
      cases (x == k) <;> [exact ih htl'; rfl]

private theorem gpvExpandCache_lookup_of_true (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (x : GPVQuery M lam)
    (u : GPVDigest n w) (hlook : cache.lookup x = some (u, true)) :
    (gpvExpandCache D A cache).map (fun c' => c'.lookup x) =
      (gpvCondPre D A u).map fun e => some (u, some e) := by
  induction cache with
  | nil => simp at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k, u₀, b₀⟩
    simp only [List.lookup_cons] at hlook
    cases hkx : (x == k)
    · rw [hkx] at hlook
      cases b₀ with
      | false =>
        simp only [gpvExpandCache, PMF.map_comp, Function.comp_def, List.lookup_cons, hkx]
        exact ih hlook
      | true =>
        simp only [gpvExpandCache, PMF.map_bind, PMF.map_comp, Function.comp_def, List.lookup_cons,
          hkx, ih hlook, PMF.bind_const]
    · rw [hkx] at hlook
      obtain ⟨hu, rfl⟩ := Prod.mk.inj (Option.some.inj hlook)
      subst hu
      simp only [gpvExpandCache, PMF.map_bind, PMF.map_comp, Function.comp_def, List.lookup_cons,
        hkx]
      rw [PMF.map]
      exact PMF.bind_congr_on_support _ _ _ fun e _ =>
        PMF.map_const (gpvExpandCache D A tl) (some (u₀, some e))

private theorem gpvHandler3Tagged_step_sis_sign (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (msg : M)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M) :
    (gpvHandler3Tagged D A (.inl msg) (cache, signed)).bind
        (fun (a, st') => ((gpvExpandCache D A st'.1).map (·, st'.2)).map (a, ·)) =
      ((gpvExpandCache D A cache).map (·, signed)).bind (gpvSisHandler D A (.inl msg)) := by
  simp only [gpvHandler3Tagged, gpvSisHandler, gpvExpandCache, pmf_norm]
  have hcomm :
      (PMF.uniformOfFintype (GPVSalt lam)).bind (fun r =>
        (gpvSyndromeDist D A).bind fun u =>
          (gpvCondPre D A u).bind fun e =>
            (gpvExpandCache D A cache).map fun c' =>
              ((r, e), (((msg, r), (u, none)) :: c', msg :: signed))) =
      (gpvExpandCache D A cache).bind fun c' =>
        (PMF.uniformOfFintype (GPVSalt lam)).bind fun r =>
          (gpvSyndromeDist D A).bind fun u =>
            (gpvCondPre D A u).map fun e =>
              ((r, e), (((msg, r), (u, none)) :: c', msg :: signed)) := by
    have h1 : ∀ r, (gpvSyndromeDist D A).bind (fun u =>
        (gpvCondPre D A u).bind fun e =>
          (gpvExpandCache D A cache).map fun c' =>
            ((r, e), (((msg, r), (u, none)) :: c', msg :: signed))) =
        (gpvExpandCache D A cache).bind fun c' =>
          (gpvSyndromeDist D A).bind fun u =>
            (gpvCondPre D A u).map fun e =>
              ((r, e), (((msg, r), (u, none)) :: c', msg :: signed)) := fun r => by
      have h2 : ∀ u, (gpvCondPre D A u).bind (fun e =>
          (gpvExpandCache D A cache).map fun c' =>
            ((r, e), (((msg, r), (u, none)) :: c', msg :: signed))) =
          (gpvExpandCache D A cache).bind fun c' =>
            (gpvCondPre D A u).map fun e =>
              ((r, e), (((msg, r), (u, none)) :: c', msg :: signed)) := fun u => by
        simp only [PMF.map, Function.comp_def]
        rw [PMF.bind_comm]
      simp_rw [h2]
      rw [PMF.bind_comm]
    simp_rw [h1]
    rw [PMF.bind_comm]
  rw [hcomm]
  refine PMF.bind_congr_on_support _ _ _ fun c' _ =>
    PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have hjoint := congrArg (fun p : PMF (GPVDigest n w × (Fin m → ℤ)) =>
    p.map fun pe => ((r, pe.2), (((msg, r), (pe.1, none)) :: c', msg :: signed)))
    (gpvBind_condPre_eq_joint D A)
  simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hjoint

private theorem gpvHandler3Tagged_step_sis_hash (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (x : GPVQuery M lam)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M) :
    (gpvHandler3Tagged D A (.inr x) (cache, signed)).bind
        (fun (a, st') => ((gpvExpandCache D A st'.1).map (·, st'.2)).map (a, ·)) =
      ((gpvExpandCache D A cache).map (·, signed)).bind (gpvSisHandler D A (.inr x)) := by
  cases hlook : cache.lookup x with
  | some v =>
    simp only [gpvHandler3Tagged, hlook, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.map_comp]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc' := gpvExpandCache_lookup_eq_fst D A cache hc' x
    rw [hlook] at hlc'
    cases hopt : c'.lookup x with
    | none => simp [hopt] at hlc'
    | some w' =>
      simp only [hopt, Option.map_some, Option.some.injEq] at hlc'
      simp [gpvSisHandler, hopt, hlc']
  | none =>
    simp only [gpvHandler3Tagged, hlook, gpvExpandCache, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    have hcomm :
        (gpvSyndromeDist D A).bind (fun u =>
          (gpvCondPre D A u).bind fun e =>
            (gpvExpandCache D A cache).map fun c' => (u, ((x, (u, some e)) :: c', signed))) =
        (gpvExpandCache D A cache).bind fun c' =>
          (gpvSyndromeDist D A).bind fun u =>
            (gpvCondPre D A u).map fun e => (u, ((x, (u, some e)) :: c', signed)) := by
      have h1 : ∀ u, (gpvCondPre D A u).bind (fun e =>
          (gpvExpandCache D A cache).map fun c' => (u, ((x, (u, some e)) :: c', signed))) =
          (gpvExpandCache D A cache).bind fun c' =>
            (gpvCondPre D A u).map fun e => (u, ((x, (u, some e)) :: c', signed)) := fun u => by
        simp only [PMF.map, Function.comp_def]
        rw [PMF.bind_comm]
      simp_rw [h1]
      rw [PMF.bind_comm]
    rw [hcomm]
    refine PMF.bind_congr_on_support _ _ _ fun c' hc' => ?_
    have hlc' := gpvExpandCache_lookup_eq_fst D A cache hc' x
    rw [hlook] at hlc'
    have hnone : c'.lookup x = none := Option.map_eq_none_iff.mp hlc'
    simp only [gpvSisHandler, hnone]
    have hjoint := congrArg (fun p : PMF (GPVDigest n w × (Fin m → ℤ)) =>
      p.map fun pe => (pe.1, ((x, (pe.1, some pe.2)) :: c', signed)))
      (gpvBind_condPre_eq_joint D A)
    simpa [gpvJointDist, PMF.map_bind, PMF.map_comp, Function.comp_def] using hjoint

private theorem gpvHandler3Tagged_simulates_sis (D : PMF (Fin m → ℤ))
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)) :
    ((OracleComp.interpret (gpvHandler3Tagged D A) prog).run ([], [])).bind
        (fun (a, st') => ((gpvExpandCache D A st'.1).map (·, st'.2)).map (a, ·)) =
      (OracleComp.interpret (gpvSisHandler D A) prog).run ([], []) := by
  have hsim := OracleComp.run_interpret_simulation_of_invariant
    (gpvHandler3Tagged D A) (gpvSisHandler D A)
    (fun st : GPVTaggedState n w lam M => (gpvExpandCache D A st.1).map (·, st.2))
    (GPVTaggedInv D A) (gpvTaggedInv_preserve D A)
    (fun q st _ => by
      rcases q, st with ⟨msg | x, cache, signed⟩
      · exact gpvHandler3Tagged_step_sis_sign D A msg cache signed
      · exact gpvHandler3Tagged_step_sis_hash D A x cache signed)
    prog ([], []) (fun _ _ _ h => absurd h List.not_mem_nil)
  simpa [gpvExpandCache] using hsim

private theorem gpvHop34_pointwise_none (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (msg : M) (r : GPVSalt lam) (eStar : Fin m → ℤ)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M)
    (hfresh : signed.contains msg = false) (hlook : cache.lookup (msg, r) = none) :
    gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true ≤
      ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  have hlook' : (gpvStripTags (cache, signed)).1.lookup (msg, r) = none := by
    simp [gpvStripTags, gpvLookup_stripTags, hlook]
  have hcard : (Fintype.card (GPVDigest n w) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (w * n) := by
    simp only [GPVDigest, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul]
  simp only [gpvVerifyPost, gpvStripTags, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_query, OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  change ((((ROMSignature.oracle (GPVDigest n w) (msg, r)).run
      (cache.map fun e => (e.1, e.2.1))).bind fun x =>
        PMF.pure (decide (gpvSyndromeOf A eStar = x.1 ∧ ∀ i, (eStar i).natAbs ≤ bound), x.2)).map
          fun verified => verified.1 && !signed.contains msg) true ≤ _
  rw [ROMSignature.run_oracle_of_lookup_eq_none (by simpa [gpvStripTags] using hlook')]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, hfresh, Bool.not_false,
    Bool.and_true, PMF.bind_apply, PMF.pure_apply, PMF.uniformOfFintype_apply, hcard]
  calc _
      ≤ ∑' u : GPVDigest n w,
        ((2 : ℝ≥0∞) ^ (w * n))⁻¹ * (if gpvSyndromeOf A eStar = u then 1 else 0) := by
          refine tsum_le_tsum fun u => mul_le_mul_of_nonneg_left ?_ bot_le
          by_cases h1 : gpvSyndromeOf A eStar = u
          · simp only [h1, true_and, ↓reduceIte]
            split_ifs <;> simp
          · simp [h1]
    _ = ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
          rw [tsum_eq_single (gpvSyndromeOf A eStar)]
          · simp
          · intro u hu
            simp [Ne.symm hu]

private theorem gpvHop34_valid_sol_sum_le (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u e, gpvCondPre D A u e ≤ p_max) {u : GPVDigest n w}
    (hu_supp : u ∈ (gpvSyndromeDist D A).support) {eStar : Fin m → ℤ}
    (hvalid : gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound) :
    1 ≤ ((gpvCondPre D A u).map fun e' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (eStar - e'))) true + p_max := by
  have hsol : ∀ e' ∈ (gpvCondPre D A u).support, e' ≠ eStar →
      SIS.IsSolution Aᵀ (2 * bound) (eStar - e') := by
    intro e' he' hne
    obtain ⟨hsyn', hD'⟩ := gpvMem_support_condPre hu_supp he'
    refine ⟨sub_ne_zero.mpr hne.symm, fun i => ?_, ?_⟩
    · have h1 := hvalid.2 i
      have h2 := hD e' hD' i
      dsimp only [Pi.sub_apply]
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Int.natAbs_sub_le (eStar i) (e' i)).trans (by omega)
    · unfold InKernelLattice
      have hcast : (Int.cast ∘ (eStar - e') : Fin m → ZMod (2 ^ w)) =
          castVector w eStar - castVector w e' := by
        funext i
        simp [castVector]
      rw [hcast, Matrix.mulVec_sub, ← Matrix.vecMul_transpose, ← Matrix.vecMul_transpose,
        Matrix.transpose_transpose]
      change gpvSyndromeOf A eStar - gpvSyndromeOf A e' = 0
      rw [hvalid.1, hsyn', sub_self]
  have hsum1 : 1 ≤ ((gpvCondPre D A u).map fun e' =>
      decide (SIS.IsSolution Aᵀ (2 * bound) (eStar - e'))) true + gpvCondPre D A u eStar := by
    rw [← (gpvCondPre D A u).tsum_coe, PMF.map_apply]
    have hsingle : gpvCondPre D A u eStar =
        ∑' e', if e' = eStar then gpvCondPre D A u e' else 0 :=
      (tsum_ite_eq eStar (gpvCondPre D A u)).symm
    have hsplit : ∑' e', gpvCondPre D A u e' =
        (∑' e', if e' = eStar then 0 else gpvCondPre D A u e') + gpvCondPre D A u eStar := by
      rw [hsingle, ← tsum_add]
      exact tsum_congr fun e' => by by_cases h : e' = eStar <;> simp [h]
    rw [hsplit]
    refine add_le_add (tsum_le_tsum fun e' => ?_) le_rfl
    by_cases hne : e' = eStar
    · simp [hne]
    · by_cases hsupp : e' ∈ (gpvCondPre D A u).support
      · simp [hne, hsol e' hsupp hne]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hsupp]
  exact hsum1.trans (add_le_add le_rfl (hpmax u eStar))

private theorem gpvHop34_pointwise_some (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u e, gpvCondPre D A u e ≤ p_max)
    (msg : M) (r : GPVSalt lam) (eStar : Fin m → ℤ)
    (cache : List (GPVQuery M lam × (GPVDigest n w × Bool))) (signed : List M)
    (hinv : GPVTaggedInv D A (cache, signed)) (hfresh : signed.contains msg = false)
    (u : GPVDigest n w) (b : Bool) (hlook : cache.lookup (msg, r) = some (u, b)) :
    gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true ≤
      (((gpvExpandCache D A cache).map (·, signed)).map fun st' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract st'.1 (msg, (r, eStar))))) true +
      p_max := by
  have hnotmem : msg ∉ signed := by simpa [List.contains_eq_mem] using hfresh
  have hmem_cache : ((msg, r), (u, b)) ∈ cache := List.mem_of_lookup_eq_some hlook
  have hb : b = true := by
    cases b with
    | true => rfl
    | false => exact absurd ((hinv (msg, r) u false hmem_cache).1 rfl) hnotmem
  subst hb
  have hu_supp : u ∈ (gpvSyndromeDist D A).support := (hinv (msg, r) u true hmem_cache).2
  have hlook' : (gpvStripTags (cache, signed)).1.lookup (msg, r) = some u := by
    simp [gpvStripTags, gpvLookup_stripTags, hlook]
  have hverify : gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true =
      if gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound then 1 else 0 := by
    simp only [gpvVerifyPost, gpvStripTags, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure]
    change ((((ROMSignature.oracle (GPVDigest n w) (msg, r)).run
        (cache.map fun e => (e.1, e.2.1))).bind fun x =>
          PMF.pure (decide (gpvSyndromeOf A eStar = x.1 ∧ ∀ i, (eStar i).natAbs ≤ bound),
            x.2)).map fun verified => verified.1 && !signed.contains msg) true = _
    rw [ROMSignature.run_oracle_of_lookup_eq_some (by simpa [gpvStripTags] using hlook')]
    by_cases hvalid : gpvSyndromeOf A eStar = u ∧ ∀ i, (eStar i).natAbs ≤ bound <;>
      simp [hvalid, hnotmem]
  rw [hverify]
  split_ifs with hvalid
  · have hmap : (((gpvExpandCache D A cache).map (·, signed)).map fun st' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract st'.1 (msg, (r, eStar))))) =
      (gpvCondPre D A u).map fun e' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (eStar - e')) := by
      rw [PMF.map_comp]
      change (gpvExpandCache D A cache).map
        ((fun opt : Option (GPVDigest n w × Option (Fin m → ℤ)) =>
          decide (SIS.IsSolution Aᵀ (2 * bound)
            (match opt with | some (_, some e') => eStar - e' | _ => 0))) ∘
          (fun c' => c'.lookup (msg, r))) = _
      rw [← PMF.map_comp, gpvExpandCache_lookup_of_true D A cache (msg, r) u hlook, PMF.map_comp]
      rfl
    rw [hmap]
    exact gpvHop34_valid_sol_sum_le D hD A hpmax hu_supp hvalid
  · exact bot_le

private theorem gpvHop34_pointwise_le (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u e, gpvCondPre D A u e ≤ p_max)
    (msig : M × GPVSig m lam) (st : GPVTaggedState n w lam M) (hinv : GPVTaggedInv D A st) :
    gpvVerifyPost A bound (msig, gpvStripTags st) true ≤
      (((gpvExpandCache D A st.1).map (·, st.2)).map fun st' =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract st'.1 msig))) true +
      max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  rcases msig with ⟨msg, r, eStar⟩
  rcases st with ⟨cache, signed⟩
  cases hfresh : signed.contains msg with
  | true =>
    have hmem : msg ∈ signed := List.contains_iff_mem.mp hfresh
    have hzero :
        gpvVerifyPost A bound ((msg, (r, eStar)), gpvStripTags (cache, signed)) true = 0 := by
      simp [gpvVerifyPost, gpvStripTags, hmem]
    rw [hzero]
    exact bot_le
  | false =>
    cases hlook : cache.lookup (msg, r) with
    | none =>
      exact (gpvHop34_pointwise_none A msg r eStar cache signed hfresh hlook).trans
        ((le_max_right _ _).trans le_add_self)
    | some v =>
      exact (gpvHop34_pointwise_some D hD A hpmax msg r eStar cache signed hinv hfresh v.1 v.2
        hlook).trans (add_le_add le_rfl (le_max_left _ _))

private theorem gpvHop34_succ_le (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {p_max : ℝ≥0∞}
    (hpmax : ∀ u e, gpvCondPre D A u e ≤ p_max)
    (prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)) :
    (((OracleComp.interpret (gpvHandler3 D A) prog).run ([], [])).bind
        (gpvVerifyPost A bound)) true ≤
      (((OracleComp.interpret (gpvSisHandler D A) prog).run ([], [])).map fun res =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract res.2.1 res.1))) true +
      max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
  rw [← gpvHandler3Tagged_map_strip D A prog, PMF.bind_map,
    ← gpvHandler3Tagged_simulates_sis D A prog, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  let run3 := (OracleComp.interpret (gpvHandler3Tagged D A) prog).run ([], [])
  have htsum : ∑' x, run3 x * max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹ =
      max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
    rw [ENNReal.tsum_mul_right, run3.tsum_coe, one_mul]
  rw [← htsum, ← tsum_add]
  refine tsum_le_tsum fun ⟨msig, st⟩ => ?_
  by_cases hmem : (msig, st) ∈ run3.support
  · have hinv : GPVTaggedInv D A st :=
      OracleComp.run_interpret_invariant (gpvHandler3Tagged D A) (GPVTaggedInv D A)
        (gpvTaggedInv_preserve D A) prog ([], []) (fun _ _ _ h => absurd h List.not_mem_nil)
        msig st hmem
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    simpa [PMF.map_comp, Function.comp_def] using
      gpvHop34_pointwise_le D hD A hpmax msig st hinv
  · have hz : run3 (msig, st) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hmem
    change run3 (msig, st) * _ ≤ _
    simp [hz]

private theorem gpvPerKey_succ_le (T : GPVTrapdoor n m w Trapdoor)
    (hT : T.SamplesShortPreimages bound) (D : PMF (Fin m → ℤ))
    (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {tr : Trapdoor}
    (hkeys : (A, tr) ∈ (ProbComp.eval T.trapGen).support)
    {ε_pre ε_syn p_max : ℝ≥0∞}
    (hpre : ∀ u, CloseTo (ProbComp.eval (T.samplePre tr u)) (gpvCondPre D A u) ε_pre)
    (hsyn : CloseTo (PMF.uniformOfFintype (GPVDigest n w)) (gpvSyndromeDist D A) ε_syn)
    (hpmax : ∀ u e, gpvCondPre D A u e ≤ p_max)
    {prog : OracleComp (ROMSignature.ForgerSpec M (GPVQuery M lam) (GPVSig m lam) (GPVDigest n w))
      (M × GPVSig m lam)}
    {q_s q_h : ℕ}
    (hqS : OracleComp.IsCostBounded ROMSignature.signingCost prog q_s)
    (hqH : OracleComp.IsCostBounded ROMSignature.hashCost prog q_h) :
    (((OracleComp.interpret (ROMSignature.handler (gpvSigScheme T M lam bound) tr) prog).run
        ([], [])).bind (gpvVerifyPost A bound)) true ≤
      (((OracleComp.interpret (gpvSisHandler D A) prog).run ([], [])).map fun res =>
        decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract res.2.1 res.1))) true +
      ((q_s : ℝ≥0∞) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn +
        (q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ +
        max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹) := by
  have hQ : OracleComp.IsQueryBounded prog (q_s + q_h) :=
    (hqS.add hqH).of_le fun q => by
      cases q <;> simp [ROMSignature.signingCost, ROMSignature.hashCost]
  have h01 := gpvHop01_closeTo T hT hkeys hqS hqH
  have h12 := gpvHop12_closeTo T D hpre hqS
  have h23 := gpvHop23_closeTo D hsyn hQ
  have hrun : CloseTo
      ((OracleComp.interpret (ROMSignature.handler (gpvSigScheme T M lam bound) tr) prog).run
        ([], []))
      ((OracleComp.interpret (gpvHandler3 D A) prog).run ([], []))
      ((q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ + (q_s : ℝ≥0∞) * ε_pre +
        ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn) := by
    game_trans [(OracleComp.interpret (gpvHandler1 T tr) prog).run ([], []),
      (OracleComp.interpret (gpvHandler2 D A) prog).run ([], [])] using [h01, h12, h23]
  have h03 : CloseTo
      (((OracleComp.interpret (ROMSignature.handler (gpvSigScheme T M lam bound) tr) prog).run
        ([], [])).bind (gpvVerifyPost A bound))
      (((OracleComp.interpret (gpvHandler3 D A) prog).run ([], [])).bind (gpvVerifyPost A bound))
      ((q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ + (q_s : ℝ≥0∞) * ε_pre +
        ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn) :=
    hrun.bind_left _
  have h03_true :
      (((OracleComp.interpret (ROMSignature.handler (gpvSigScheme T M lam bound) tr) prog).run
        ([], [])).bind (gpvVerifyPost A bound)) true ≤
      (((OracleComp.interpret (gpvHandler3 D A) prog).run ([], [])).bind
        (gpvVerifyPost A bound)) true +
      ((q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ + (q_s : ℝ≥0∞) * ε_pre +
        ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn) := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using h03 {true}
  refine h03_true.trans ?_
  calc _ ≤ (((OracleComp.interpret (gpvSisHandler D A) prog).run ([], [])).map fun res =>
            decide (SIS.IsSolution Aᵀ (2 * bound) (gpvSisExtract res.2.1 res.1))) true +
          max p_max ((2 : ℝ≥0∞) ^ (w * n))⁻¹ +
          ((q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ + (q_s : ℝ≥0∞) * ε_pre +
            ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn) :=
        add_le_add (gpvHop34_succ_le D hD A hpmax prog) le_rfl
    _ = _ := by ac_rfl

end GameHops

/-! ### Main EUF-CMA → SIS reduction theorems -/

private theorem gpv_euf_cma_to_sis_per_key {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type}
    [DecidableEq M] (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h) {ε_pre ε_syn p_max : ℝ≥0}
    {keys : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) × Trapdoor}
    (hkeys : keys ∈ (ProbComp.eval T.trapGen).support)
    (hpre : ∀ u, CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ u e, gpvCondPre D keys.1 u e ≤ p_max) :
    (forger.coins.bind fun c =>
      ((OracleComp.interpret (ROMSignature.handler (gpvSigScheme T M lam bound) keys.2)
          (forger.forge keys.1 c)).run ([], [])).bind fun forged =>
        ((OracleComp.interpret (ROMSignature.oracle (Fin n → ZMod (2 ^ w)))
            ((gpvSigScheme T M lam bound).verify keys.1 forged.1.1 forged.1.2)).run
            forged.2.1).bind fun verified =>
          PMF.pure (verified.1 && !forged.2.2.contains forged.1.1)) true ≤
    ((gpvSisSolver D forger keys.1ᵀ).bind fun z =>
      PMF.pure (decide (SIS.IsSolution keys.1ᵀ (2 * bound) z))) true +
    ((q_s : ℝ≥0∞) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn +
      (q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ +
      max (p_max : ℝ≥0∞) ((2 : ℝ≥0∞) ^ (w * n))⁻¹) := by
  let err : ℝ≥0∞ :=
    (q_s : ℝ≥0∞) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn +
      (q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ +
      max (p_max : ℝ≥0∞) ((2 : ℝ≥0∞) ^ (w * n))⁻¹
  have herr_c : ∑' c, forger.coins c * err = err := by
    rw [ENNReal.tsum_mul_right, forger.coins.tsum_coe, one_mul]
  simp only [gpvSisSolver, Matrix.transpose_transpose, pmf_norm, PMF.bind_apply]
  change _ ≤ _ + err
  rw [← herr_c, ← tsum_add]
  refine tsum_le_tsum fun c => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  exact gpvPerKey_succ_le T hT D hD hkeys hpre hsyn hpmax (hcall keys.1 c).1 (hcall keys.1 c).2

/-- Concrete EUF-CMA reduction under `T.trapGen`: any `(q_s, q_h)`-call-bounded ROM forger against
`gpvSigScheme T M lam bound` yields an explicit trapdoor-free SIS solver `gpvSisSolver D forger`
whose success probability on `Aᵀ` (`A ← T.trapGen`) is within
`q_s * ε_pre + (q_s + q_h) * ε_syn + q_s * (q_s + q_h) / 2 ^ lam + max p_max (2 ^ (w * n))⁻¹`
of the forger's EUF-CMA success probability. -/
theorem gpv_euf_cma_to_sis_under_trapGen {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type}
    [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h)
    {ε_pre ε_syn p_max : ℝ≥0}
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u e, gpvCondPre D keys.1 u e ≤ p_max) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigScheme T M lam bound) forger) ≤
      gpvSisProbUnder T bound D forger +
        (q_s : ℝ≥0) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
        ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam +
        max p_max ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  rw [← ENNReal.coe_le_coe]
  simp only [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_max]
  have hdiv : ((((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam : ℝ≥0) : ℝ≥0∞) =
      (q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
    rw [ENNReal.coe_div (by positivity), div_eq_mul_inv, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
  have hinv : ((((2 : ℝ≥0) ^ (w * n))⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (w * n))⁻¹ := by
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [hdiv, hinv]
  let err : ℝ≥0∞ :=
    (q_s : ℝ≥0∞) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0∞) * ε_syn +
      (q_s * (q_s + q_h) : ℕ) * ((2 : ℝ≥0∞) ^ lam)⁻¹ +
      max (p_max : ℝ≥0∞) ((2 : ℝ≥0∞) ^ (w * n))⁻¹
  suffices h : (ROMSignature.eufCmaGame (gpvSigScheme T M lam bound) forger) true ≤
      ((ProbComp.eval T.trapGen).bind fun keys =>
        (gpvSisSolver D forger keys.1ᵀ).bind fun z =>
          PMF.pure (decide (SIS.IsSolution keys.1ᵀ (2 * bound) z))) true + err by
    simpa only [gpvSisProbUnder, Game.coe_succProbability_ennreal, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, err, add_assoc] using h
  have herr_sum : ∑' keys, (ProbComp.eval T.trapGen) keys * err = err := by
    rw [ENNReal.tsum_mul_right, (ProbComp.eval T.trapGen).tsum_coe, one_mul]
  rw [ROMSignature.eufCmaGame, PMF.monad_bind_eq_bind, PMF.bind_apply, PMF.bind_apply,
    ← herr_sum, ← tsum_add]
  refine tsum_le_tsum fun keys => ?_
  by_cases hkeys : keys ∈ (ProbComp.eval T.trapGen).support
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] using
      gpv_euf_cma_to_sis_per_key T hT D hD forger hcall hkeys (hpre keys hkeys) (hsyn keys hkeys)
        (hpmax keys hkeys)
  · change ProbComp.eval T.trapGen keys * _ ≤ _
    simp [(PMF.apply_eq_zero_iff _ _).mpr hkeys]

/-- Concrete EUF-CMA reduction against uniform SIS matrices `A_sis ∈ ℤ_{2^w}^{n × m}`: adding
statistical distance `ε_keyGen` between `T.trapGen.fst` and uniform yields a concrete EUF-CMA
bound in terms of `gpvSisProb` (every winning `z` satisfies `SIS.IsSolution A_sis (2 * bound) z`
and `‖gpvIntToEuclid z‖ ≤ 2 * (√m * bound)` via `gpvSIS_norm_le`). -/
theorem gpv_euf_cma_to_sis {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type} [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound)
    (D : PMF (Fin m → ℤ)) (hD : ∀ e ∈ D.support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (hcall : forger.CallBounded q_s q_h)
    {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))) (gpvSyndromeDist D keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u e, gpvCondPre D keys.1 u e ≤ p_max) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigScheme T M lam bound) forger) ≤
      gpvSisProb bound D forger + ε_keyGen +
        (q_s : ℝ≥0) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
        ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam +
        max p_max ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  have hbase := gpv_euf_cma_to_sis_under_trapGen T hT D hD forger hcall hpre hsyn hpmax
  have hkey_le : gpvSisProbUnder T bound D forger ≤ gpvSisProb bound D forger + ε_keyGen := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_add]
    unfold gpvSisProbUnder gpvSisProb
    rw [Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
    let test (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) : PMF Bool :=
      (gpvSisSolver D forger Aᵀ).bind fun z => PMF.pure (decide (SIS.IsSolution Aᵀ (2 * bound) z))
    have hclose : CloseTo (((ProbComp.eval T.trapGen).map Prod.fst).bind test)
        ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind test) ε_keyGen :=
      hkey.bind_left test
    have htr : (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map
        Matrix.transpose = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod (2 ^ w))) :=
      PMF.uniformOfFintype_map_equiv
        { toFun := Matrix.transpose, invFun := Matrix.transpose,
          left_inv := Matrix.transpose_transpose, right_inv := Matrix.transpose_transpose }
    have hL : (((ProbComp.eval T.trapGen).map Prod.fst).bind test) true =
        ((ProbComp.eval T.trapGen).bind fun keys =>
          (gpvSisSolver D forger keys.1ᵀ).bind fun z =>
            PMF.pure (decide (SIS.IsSolution keys.1ᵀ (2 * bound) z))) true := by
      simp [test, PMF.bind_map]
    have hR : ((PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind test) true =
        ((PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod (2 ^ w)))).bind fun A_sis =>
          (gpvSisSolver D forger A_sis).bind fun z =>
            PMF.pure (decide (SIS.IsSolution A_sis (2 * bound) z))) true := by
      rw [← htr, PMF.bind_map]
      rfl
    simpa only [PMF.toOuterMeasure_apply_singleton, hL, hR, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure] using hclose {true}
  calc _ ≤ gpvSisProbUnder T bound D forger + (q_s : ℝ≥0) * ε_pre +
            ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
            ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam +
            max p_max ((2 : ℝ≥0) ^ (w * n))⁻¹ := hbase
    _ ≤ _ := by gcongr

/-- Concrete EUF-CMA bound directly in terms of `Cslib.Crypto.sisAdvantage` when `D` and
`forger.coins` are `ProbComp` programs. -/
theorem gpv_euf_cma_to_sisAdvantage {n m w lam bound q_s q_h : ℕ} {Trapdoor M : Type}
    [DecidableEq M]
    (T : GPVTrapdoor n m w Trapdoor) (hT : T.SamplesShortPreimages bound)
    (preProg : ProbComp (Fin m → ℤ))
    (hD : ∀ e ∈ (ProbComp.eval preProg).support, ∀ i, (e i).natAbs ≤ bound)
    (forger : ROMSignature.Forger (Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) M (GPVSig m lam)
      (M × GPVSalt lam) (Fin n → ZMod (2 ^ w)))
    (coinsProg : ProbComp forger.Coins) (hcoins : ProbComp.eval coinsProg = forger.coins)
    (hcall : forger.CallBounded q_s q_h)
    {ε_keyGen ε_pre ε_syn p_max : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (T.samplePre keys.2 u))
        (gpvCondPre (ProbComp.eval preProg) keys.1 u) ε_pre)
    (hsyn : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (gpvSyndromeDist (ProbComp.eval preProg) keys.1) ε_syn)
    (hpmax : ∀ keys ∈ (ProbComp.eval T.trapGen).support, ∀ u e,
      gpvCondPre (ProbComp.eval preProg) keys.1 u e ≤ p_max) :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigScheme T M lam bound) forger) ≤
      sisAdvantage (2 ^ w) (2 * bound) (gpvSisSolverProbComp preProg forger coinsProg) +
        ε_keyGen + (q_s : ℝ≥0) * ε_pre + ((q_s + q_h : ℕ) : ℝ≥0) * ε_syn +
        ((q_s * (q_s + q_h) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ lam +
        max p_max ((2 : ℝ≥0) ^ (w * n))⁻¹ := by
  rw [← gpvSisProb_eq_sisAdvantage preProg forger coinsProg hcoins]
  exact gpv_euf_cma_to_sis T hT (ProbComp.eval preProg) hD forger hcall hkey hpre hsyn hpmax

end Cslib.Crypto.GPVSignature
