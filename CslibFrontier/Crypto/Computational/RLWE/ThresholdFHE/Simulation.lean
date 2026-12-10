/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Languages.Probabilistic.Sharing

import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Unconditional Statistical Simulation for 1-Round Threshold BFV and BGV Decryption

Formalizes unconditional statistical simulation of 1-round threshold partial decryption with
polynomial noise smudging (zero computational assumptions), covering both:

1. **Additive `n`-of-`n` secret sharing** (`AdditiveView`, `additiveReal`, `additiveSimOfCorrupt`,
   `additiveSim`, `bfvAdditiveReal`, `bfvAdditiveSim`, `bgvAdditiveReal`, `bgvAdditiveSim`,
   `partialDecrypt_sim_dist_le`, `bfv_partialDecrypt_sim_dist_le`,
   `bgv_partialDecrypt_sim_dist_le`): for any proper corrupt coalition `C ≠ Finset.univ`, real and
   simulated transcripts (given only `(ct, target_pub, s_C)`) satisfy
   `dist ≤ (d * B_e : ℝ) / (2 * B_sm + 1)`.
2. **General monotone access structures via `replicatedAccessScheme`** (`ReplicatedView`,
   `replicatedReal`, `replicatedSimOfCorrupt`, `replicatedSim`, `bfvReplicatedReal`,
   `bfvReplicatedSim`, `bgvReplicatedReal`, `bgvReplicatedSim`,
   `replicated_partialDecrypt_sim_dist_le`, `bfv_replicated_partialDecrypt_sim_dist_le`,
   `bgv_replicated_partialDecrypt_sim_dist_le`): for any monotone access structure `A`
   (`¬ A.authorized ∅`), any authorized decrypting coalition `S`, and any unauthorized corrupt
   coalition `C`, real and simulated transcripts satisfy `dist ≤ (d * B_e : ℝ) / (2 * B_sm + 1)`.

## Scope and modeling boundaries

* Models single-ciphertext, 1-round static passive (honest-but-curious) partial-decryption
  transcripts given a fixed ciphertext `ct` whose phase equals `target_pub + castPoly (scale • e)`
  with `‖e‖_∞ ≤ B_e`; distributed key generation and multi-ciphertext / adaptive-corruption
  composition are outside scope.
* Primary paper PDFs were not locally inspected for internal theorem or section locators; no
  `CslibFrontierResults/` entries are claimed.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Independent Product Sampling over a `Finset` -/

/-- Independent draws from `μ : PMF β` indexed by a finite set `I : Finset α` (requires no
`Fintype β`, so it applies directly to `polyUniformPMF d B_sm` over `Negacyclic ℤ d`). -/
@[expose] noncomputable def iidFinset {α : Type*} {β : Type} (I : Finset α) (μ : PMF β) :
    PMF (I → β) :=
  (PMF.iid μ I.card).map fun v i => v (I.equivFin i)

private theorem iidFinset_apply {α : Type*} {β : Type} (I : Finset α) (μ : PMF β) (f : I → β) :
    iidFinset I μ f = ∏ i : I, μ (f i) := by
  let e : (Fin I.card → β) ≃ (I → β) := Equiv.piCongrLeft' (fun _ => β) I.equivFin.symm
  have hfun : (fun (v : Fin I.card → β) (i : I) => v (I.equivFin i)) = e := by
    ext v i
    simp [e]
  rw [iidFinset, hfun, PMF.map_apply, tsum_eq_single (e.symm f)]
  · rw [ite_eq_left (e.apply_symm_apply f).symm, ← PMF.piFin_const, PMF.piFin_apply]
    exact Fintype.prod_equiv I.equivFin.symm _ _ fun k => by simp [e]
  · intro v hv
    exact ite_eq_right fun h => hv (e.injective (h.symm.trans (e.apply_symm_apply f).symm))

private def combineFinsetElem {α : Type*} [DecidableEq α] {β : Type*}
    {I : Finset α} (x₀ : I) (y : β) (rest : ↥(I.erase x₀.val) → β) : I → β :=
  fun i => if h : i = x₀ then y
    else rest ⟨i.val, Finset.mem_erase.mpr ⟨fun heq => h (Subtype.ext heq), i.property⟩⟩

private theorem iidFinset_eq_bind_erase {α : Type*} [DecidableEq α] {β : Type}
    {I : Finset α} (x₀ : I) (μ : PMF β) :
    iidFinset I μ =
      (iidFinset (I.erase x₀.val) μ).bind fun rest =>
        μ.map fun y => combineFinsetElem x₀ y rest := by
  ext f
  let rest₀ : ↥(I.erase x₀.val) → β := fun i => f ⟨i.val, (Finset.mem_erase.mp i.property).2⟩
  have hcomb : combineFinsetElem x₀ (f x₀) rest₀ = f := by
    ext i
    by_cases h : i = x₀ <;> simp [combineFinsetElem, rest₀, h]
  have huniq : ∀ (rest : ↥(I.erase x₀.val) → β) (y : β),
      combineFinsetElem x₀ y rest = f → rest = rest₀ ∧ y = f x₀ := fun rest y h => by
    refine ⟨funext fun ⟨i, hi⟩ => ?_, ?_⟩
    · have hi' := congrFun h ⟨i, (Finset.mem_erase.mp hi).2⟩
      have hne : (⟨i, (Finset.mem_erase.mp hi).2⟩ : I) ≠ x₀ :=
        fun heq => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val heq)
      simpa [combineFinsetElem, rest₀, hne] using hi'
    · simpa [combineFinsetElem] using congrFun h x₀
  rw [iidFinset_apply, PMF.bind_apply, tsum_eq_single rest₀]
  · rw [PMF.map_apply, tsum_eq_single (f x₀), ite_eq_left hcomb.symm, iidFinset_apply, mul_comm]
    · rw [← Finset.mul_prod_erase Finset.univ (fun i : I => μ (f i)) (Finset.mem_univ x₀)]
      congr 1
      refine (Finset.prod_bij
        (fun (i : ↥(I.erase x₀.val)) _ => (⟨i.val, (Finset.mem_erase.mp i.property).2⟩ : I))
        ?_ ?_ ?_ fun _ _ => rfl).symm
      · intro ⟨i, hi⟩ _
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ h
        exact Subtype.ext (congrArg (fun x : I => x.val) h)
      · intro ⟨i, hi⟩ hmem
        exact ⟨⟨i, Finset.mem_erase.mpr
          ⟨fun heq => (Finset.mem_erase.mp hmem).1 (Subtype.ext heq), hi⟩⟩, Finset.mem_univ _, rfl⟩
    · intro y hy
      exact ite_eq_right fun h => hy (huniq rest₀ y h.symm).2
  · intro rest hrest
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y
    exact ite_eq_right fun h => hrest (huniq rest y h.symm).1

/-! ### Part A: Additive `n`-of-`n` Threshold Partial-Decryption Simulation -/

/-- Adversary transcript space for additive `n`-of-`n` 1-round threshold decryption: corrupt shares
`(s_i)_{i ∈ C}` paired with honest partial decryptions `(p_i)_{i ∈ univ \ C}`. -/
abbrev AdditiveView (d q : ℕ) {n : ℕ} (C : Finset (Fin n)) : Type :=
  ((i : C) → Negacyclic (ZMod q) d) × ((i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d)

/-- Canonical honest party `h* ∉ C` for any proper corrupt coalition `C ≠ Finset.univ`. -/
@[expose] def canonicalHonest {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : Fin n :=
  (Finset.univ \ C).min' (Finset.sdiff_nonempty.mpr fun h => hC (Finset.eq_univ_iff_forall.mpr
    fun i => h (Finset.mem_univ i)))

theorem canonicalHonest_mem_sdiff {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    canonicalHonest C hC ∈ Finset.univ \ C :=
  Finset.min'_mem _ _

theorem canonicalHonest_not_mem {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    canonicalHonest C hC ∉ C :=
  (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2

/-- Real 1-round threshold partial-decryption transcript under uniform additive `n`-of-`n` secret
sharing: adversary sees corrupt shares `(s_i)_{i ∈ C}` and honest partial decryptions
`(ct.mask * s_i + castPoly (scale • e_sm_i))_{i ∉ C}`. -/
@[expose] noncomputable def additiveReal {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) : PMF (AdditiveView d q C) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
    (iidFinset (Finset.univ \ C) (polyUniformPMF d B_sm)).map fun e_sm =>
      (fun i : C => shares i.val,
       fun i : ↥(Finset.univ \ C) => partialScaled scale ct (shares i.val) (e_sm i))

/-- Simulator for honest partial decryptions given only `(ct, target_pub, s_C)` (no knowledge of
`s` or ciphertext error `e`): samples uniform shares for the non-canonical honest parties and
fresh smudging noise, setting the canonical honest party `h*`'s partial decryption via
`ct.body - target_pub - ∑_{i ≠ h*} ct.mask * s_i + castPoly (scale • e_sm_{h*})`. -/
@[expose] noncomputable def additiveSimOfCorrupt {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (s_C : (i : C) → Negacyclic (ZMod q) d) :
    PMF ((i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d) :=
  let hstar := canonicalHonest C hC
  (PMF.uniformOfFintype ((i : ↥((Finset.univ \ C).erase hstar)) → Negacyclic (ZMod q) d)).bind
    fun s_rem =>
      (iidFinset (Finset.univ \ C) (polyUniformPMF d B_sm)).map fun e_sm i =>
        if hi : i.val = hstar then
          ct.body - target_pub - (∑ j : C, ct.mask * s_C j) -
            (∑ j : ↥((Finset.univ \ C).erase hstar), ct.mask * s_rem j) +
            castPoly (scale • e_sm i)
        else
          partialScaled scale ct
            (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩) (e_sm i)

/-- Full simulated additive `n`-of-`n` partial-decryption transcript: samples corrupt shares
uniformly and runs `additiveSimOfCorrupt`. -/
@[expose] noncomputable def additiveSim {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (AdditiveView d q C) :=
  (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
    (additiveSimOfCorrupt scale B_sm ct target_pub C hC s_C).map (s_C, ·)

/-- Real additive `n`-of-`n` BFV partial-decryption transcript (`scale = 1`). -/
@[expose] noncomputable def bfvAdditiveReal {d q n : ℕ} [NeZero q]
    (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset (Fin n)) :
    PMF (AdditiveView d q C) :=
  additiveReal 1 B_sm s ct C

/-- Simulated additive `n`-of-`n` BFV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bfvAdditiveSim {d t q n : ℕ} [NeZero q]
    (B_sm : ℕ) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (AdditiveView d q C) :=
  additiveSim 1 B_sm ct (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) C hC

/-- Real additive `n`-of-`n` BGV partial-decryption transcript (`scale = t`). -/
@[expose] noncomputable def bgvAdditiveReal {d q n : ℕ} [NeZero q]
    (t B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset (Fin n)) :
    PMF (AdditiveView d q C) :=
  additiveReal (t : ℤ) B_sm s ct C

/-- Simulated additive `n`-of-`n` BGV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bgvAdditiveSim {d q n : ℕ} [NeZero q]
    (t B_sm : ℕ) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (AdditiveView d q C) :=
  additiveSim (t : ℤ) B_sm ct (castPoly (BGV.centerLiftPoly m)) C hC

private def splitEraseEquiv {α : Type*} [DecidableEq α] {G : Type*} {U A : Finset α}
    (hAU : A ⊆ U) {x₀ : α} (hx₀A : x₀ ∉ A) :
    (((i : A) → G) × ((i : ↥((U \ A).erase x₀)) → G)) ≃ ((i : ↥(U.erase x₀)) → G) where
  toFun p i :=
    if hi : i.val ∈ A then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp i.property).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp i.property).2, hi⟩⟩⟩
  invFun f :=
    (fun i => f ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hx₀A (h ▸ i.property), hAU i.property⟩⟩,
     fun i => f ⟨i.val, Finset.mem_erase.mpr
       ⟨(Finset.mem_erase.mp i.property).1,
         (Finset.mem_sdiff.mp (Finset.mem_erase.mp i.property).2).1⟩⟩)
  left_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · have hiA : i ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2
      simp [hiA]
  right_inv f := by
    ext ⟨i, hi⟩
    by_cases hiA : i ∈ A <;> simp [hiA]

private theorem sum_splitEraseEquiv {α : Type*} [DecidableEq α] {G : Type*} [AddCommMonoid G]
    {U A : Finset α} (hAU : A ⊆ U) {x₀ : α} (hx₀A : x₀ ∉ A)
    (p : ((i : A) → G) × ((i : ↥((U \ A).erase x₀)) → G)) :
    ∑ i : ↥(U.erase x₀), splitEraseEquiv hAU hx₀A p i =
      (∑ i : A, p.1 i) + ∑ i : ↥((U \ A).erase x₀), p.2 i := by
  classical
  have hpart : U.erase x₀ = A ∪ (U \ A).erase x₀ := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hne, hiU⟩ => by by_cases hiA : i ∈ A <;> simp [hiA, hne, hiU],
      fun h => h.elim (fun hiA => ⟨fun heq => hx₀A (heq ▸ hiA), hAU hiA⟩)
        (fun ⟨hne, hiU, _⟩ => ⟨hne, hiU⟩)⟩
  have hdisj : Disjoint A ((U \ A).erase x₀) :=
    Finset.disjoint_left.mpr fun i hiA hiR =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hiR).2).2 hiA
  let g : α → G := fun i =>
    if hi : i ∈ U.erase x₀ then splitEraseEquiv hAU hx₀A p ⟨i, hi⟩ else 0
  have h1 : ∑ i : ↥(U.erase x₀), splitEraseEquiv hAU hx₀A p i = ∑ i ∈ U.erase x₀, g i := by
    rw [← Finset.sum_attach (U.erase x₀)]
    exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp only [g, dite_eq_left hi]
  rw [h1, hpart, Finset.sum_union hdisj]
  congr 1
  · rw [← Finset.sum_attach A]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
    have hi' : i ∈ U.erase x₀ := Finset.mem_erase.mpr ⟨fun h => hx₀A (h ▸ hi), hAU hi⟩
    simp only [g, dite_eq_left hi', splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_left hi]
  · rw [← Finset.sum_attach ((U \ A).erase x₀)]
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
    have hi' : i ∈ U.erase x₀ := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hi).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).1⟩
    have hiA : i ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2
    simp only [g, dite_eq_left hi', splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_right hiA]

private def additiveBuild {d q n : ℕ} (scale : ℤ) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (s_C : (i : C) → Negacyclic (ZMod q) d)
    (s_rem : (i : ↥((Finset.univ \ C).erase (canonicalHonest C hC))) → Negacyclic (ZMod q) d)
    (e_rem : ↥((Finset.univ \ C).erase (canonicalHonest C hC)) → Negacyclic ℤ d)
    (z : Negacyclic ℤ d) : AdditiveView d q C :=
  let hstar := canonicalHonest C hC
  (s_C, fun i =>
    if hi : i.val = hstar then
      ct.body - target_pub - (∑ j : C, ct.mask * s_C j) -
        (∑ j : ↥((Finset.univ \ C).erase hstar), ct.mask * s_rem j) + castPoly (scale • z)
    else
      partialScaled scale ct (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩)
        (e_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩))

private theorem additiveReal_eq_bind {d q n : ℕ} [NeZero q] [NeZero n]
    (scale : ℤ) (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    additiveReal scale B_sm s ct C =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (PMF.uniformOfFintype
            ((i : ↥((Finset.univ \ C).erase (canonicalHonest C hC))) → Negacyclic (ZMod q) d)).bind
          fun s_rem =>
            (iidFinset ((Finset.univ \ C).erase (canonicalHonest C hC))
                (polyUniformPMF d B_sm)).bind fun e_rem =>
              ((polyUniformPMF d B_sm).map (· - e)).map
                (additiveBuild scale ct target_pub C hC s_C s_rem e_rem) := by
  let Rq := Negacyclic (ZMod q) d
  let hstar := canonicalHonest C hC
  let hstar_sdiff : ↥(Finset.univ \ C) := ⟨hstar, canonicalHonest_mem_sdiff C hC⟩
  let eqv := splitEraseEquiv (G := Rq) (Finset.subset_univ C) (canonicalHonest_not_mem C hC)
  rw [additiveReal, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase hstar s]
  relabel_uniform ← eqv with p
  rcases p with ⟨s_C, s_rem⟩
  rw [iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp]
  congr 1
  funext z
  refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
  · have hne : i ≠ canonicalHonest C hC := fun h => canonicalHonest_not_mem C hC (h ▸ hi)
    dsimp only [Function.comp_apply, additiveBuild]
    rw [ProbComp.completeSharesErase, dite_eq_right hne]
    simp only [eqv, splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_left hi]
  · by_cases hih : i = canonicalHonest C hC
    · have hsum : ∑ k : ↥(Finset.univ.erase hstar), eqv (s_C, s_rem) k =
          (∑ j : C, s_C j) + ∑ j : ↥((Finset.univ \ C).erase hstar), s_rem j :=
        sum_splitEraseEquiv (Finset.subset_univ C) (canonicalHonest_not_mem C hC) (s_C, s_rem)
      have hct1s : ct.mask * s = ct.body - target_pub - castPoly (scale • e) := by
        have := congrArg (ct.body - ·) hphase
        simp only [Ciphertext.phase] at this
        linear_combination this
      have hsub_eq : (⟨i, hi⟩ : ↥(Finset.univ \ C)) = hstar_sdiff := Subtype.ext hih
      dsimp only [Function.comp_apply, additiveBuild]
      rw [dite_eq_left hih, hsub_eq, combineFinsetElem, dite_eq_left rfl, hih,
        partialScaled, ProbComp.completeSharesErase, dite_eq_left rfl, hsum, mul_sub,
        mul_add, Finset.mul_sum, Finset.mul_sum, hct1s, smul_sub, map_sub]
      abel
    · have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
      have hsub_ne : (⟨i, hi⟩ : ↥(Finset.univ \ C)) ≠ hstar_sdiff :=
        fun h => hih (congrArg Subtype.val h)
      dsimp only [Function.comp_apply, additiveBuild]
      rw [dite_eq_right hih, combineFinsetElem, dite_eq_right hsub_ne,
        ProbComp.completeSharesErase, dite_eq_right hih]
      simp only [eqv, splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_right hiC]

private theorem additiveSim_eq_bind {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    additiveSim scale B_sm ct target_pub C hC =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (PMF.uniformOfFintype
            ((i : ↥((Finset.univ \ C).erase (canonicalHonest C hC))) → Negacyclic (ZMod q) d)).bind
          fun s_rem =>
            (iidFinset ((Finset.univ \ C).erase (canonicalHonest C hC))
                (polyUniformPMF d B_sm)).bind fun e_rem =>
              (polyUniformPMF d B_sm).map
                (additiveBuild scale ct target_pub C hC s_C s_rem e_rem) := by
  let hstar := canonicalHonest C hC
  let hstar_sdiff : ↥(Finset.univ \ C) := ⟨hstar, canonicalHonest_mem_sdiff C hC⟩
  rw [additiveSim]
  refine congrArg _ (funext fun s_C => ?_)
  rw [additiveSimOfCorrupt, PMF.map_bind]
  refine congrArg _ (funext fun s_rem => ?_)
  rw [iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext z
  refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
  by_cases hih : i = canonicalHonest C hC
  · subst hih
    simp [additiveBuild, combineFinsetElem, hstar_sdiff, hstar]
  · have hsub_ne : (⟨i, hi⟩ : ↥(Finset.univ \ C)) ≠ hstar_sdiff :=
      fun h => hih (congrArg Subtype.val h)
    simp [additiveBuild, hih, combineFinsetElem, hsub_ne]

/-- Unified additive `n`-of-`n` unconditional statistical simulation: for any ciphertext with
`ct.phase s = target_pub + castPoly (scale • e)` (`‖e‖_∞ ≤ B_e`) and any proper corrupt coalition
`C ≠ Finset.univ`, the real and simulated 1-round partial-decryption transcripts have statistical
distance at most `(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem partialDecrypt_sim_dist_le {d q n B_e B_sm : ℕ} [NeZero q] [NeZero n]
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (additiveReal scale B_sm s ct C) (additiveSim scale B_sm ct target_pub C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  refine (closeTo_ofReal_iff_dist_le (by positivity)).mp ?_
  rw [additiveReal_eq_bind scale B_sm s ct target_pub e hphase C hC,
    additiveSim_eq_bind scale B_sm ct target_pub C hC]
  peel_binds s_C s_rem e_rem
  exact ((polySmudging_sub_closeTo e he).map
    (additiveBuild scale ct target_pub C hC s_C s_rem e_rem)).symm

/-- Threshold BFV additive `n`-of-`n` simulation: for any proper corrupt coalition
`C ≠ Finset.univ`, real and simulated BFV partial decryptions have statistical distance
`≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem bfv_partialDecrypt_sim_dist_le {d t q n B_e B_sm : ℕ} [NeZero q] [NeZero n]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (bfvAdditiveReal B_sm s ct C) (bfvAdditiveSim B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  partialDecrypt_sim_dist_le 1 s ct (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) e
    (by simpa only [map_add, one_smul] using hphase) he C hC

/-- Threshold BGV additive `n`-of-`n` simulation: for any proper corrupt coalition `C ≠ Finset.univ`
and BGV phase `BGV.centerLiftPoly m + t • e` with `‖e‖_∞ ≤ B_e`, real and simulated BGV partial
decryptions have statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem bgv_partialDecrypt_sim_dist_le {d t q n B_e B_sm : ℕ} [NeZero q] [NeZero n]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (BGV.centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (bgvAdditiveReal t B_sm s ct C) (bgvAdditiveSim t B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  partialDecrypt_sim_dist_le (t : ℤ) s ct (castPoly (BGV.centerLiftPoly m)) e
    (by simpa only [map_add] using hphase) he C hC

/-! ### Part B: General Monotone Access Structure Simulation via `replicatedAccessScheme` -/

section ReplicatedSimulation

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- Adversary transcript space for replicated-SS 1-round threshold decryption: `C`'s replicated
shares paired with the honest decryptors' partial decryptions over `S \ C`. -/
abbrev ReplicatedView (A : AccessStructure Party) [DecidablePred A.authorized]
    (d q : ℕ) (S C : Finset Party) : Type _ :=
  ((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) ×
    ((i : ↥(S \ C)) → Negacyclic (ZMod q) d)

/-- Canonical hidden maximal unqualified set `T* ∈ hiddenShares A C` for any unauthorized corrupt
coalition `C` (`¬ A.authorized C`). -/
@[expose] noncomputable def canonicalHiddenSet (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (hC : ¬ A.authorized C) : Finset Party :=
  Classical.choose (hiddenShares_nonempty A hC)

theorem canonicalHiddenSet_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    canonicalHiddenSet A C hC ∈ hiddenShares A C :=
  Classical.choose_spec (hiddenShares_nonempty A hC)

theorem canonicalHiddenSet_mem_maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    canonicalHiddenSet A C hC ∈ maxUnqual A :=
  ((mem_hiddenShares A C _).mp (canonicalHiddenSet_mem A C hC)).1

theorem subset_canonicalHiddenSet (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    C ⊆ canonicalHiddenSet A C hC :=
  ((mem_hiddenShares A C _).mp (canonicalHiddenSet_mem A C hC)).2

/-- Canonical honest party in an authorized coalition `S` owning the hidden set `T* ⊇ C`:
necessarily satisfies `h* ∈ S \ C`. -/
@[expose] noncomputable def replicatedCanonicalHonest (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C) : Party :=
  replicatedOwner A S hS ⟨canonicalHiddenSet A C hC, canonicalHiddenSet_mem_maxUnqual A C hC⟩

theorem replicatedCanonicalHonest_mem_sdiff (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    replicatedCanonicalHonest A S hS C hC ∈ S \ C :=
  Finset.mem_sdiff.mpr ⟨replicatedOwner_mem A S hS _, fun hiC =>
    replicatedOwner_not_mem A S hS _ (subset_canonicalHiddenSet A C hC hiC)⟩

/-- Extract the distinct visible shares `(T : visibleShares A C) → G` deterministically from
coalition `C`'s replicated share tuple `(i : C) → ReplicatedShare A G i.val`. -/
@[expose] noncomputable def extractVisibleShares (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} (C : Finset Party)
    (s_C : (i : C) → ReplicatedShare A G i.val) (T : visibleShares A C) : G :=
  let h := (mem_visibleShares_iff_exists A C T.val).mp T.property
  let i : Party := Classical.choose h.2
  have hi : i ∈ C ∧ i ∉ T.val := Classical.choose_spec h.2
  s_C ⟨i, hi.1⟩ ⟨T.val, (mem_maxUnqualNotMem A i T.val).mpr ⟨h.1, hi.2⟩⟩

@[simp] theorem extractVisibleShares_replicateView (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} (C : Finset Party)
    (vis : (T : visibleShares A C) → G) :
    extractVisibleShares A C (replicateView A C vis) = vis := by
  ext ⟨T, hT⟩
  simp [extractVisibleShares, replicateView]

/-- Combine visible shares on `visibleShares A C` with remaining hidden shares outside `T*`
into a single assignment on `(maxUnqual A).erase T*`. -/
@[expose] noncomputable def replicatedVal {G : Type*} (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (U : ↥((maxUnqual A).erase (canonicalHiddenSet A C hC))) : G :=
  if hvis : U.val ∈ visibleShares A C then vis ⟨U.val, hvis⟩
  else
    hid_rem ⟨U.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp U.property).1,
      (mem_hiddenShares A C U.val).mpr ⟨(Finset.mem_erase.mp U.property).2,
        by_contra fun hnot => hvis ((mem_visibleShares A C U.val).mpr
          ⟨(Finset.mem_erase.mp U.property).2, hnot⟩)⟩⟩⟩

/-- Effective additive share of party `i` from maximal unqualified sets outside `T*`. -/
@[expose] noncomputable def replicatedEff {G : Type*} [AddCommGroup G] (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (i : Party) : G :=
  ∑ U : ↥((maxUnqual A).erase (canonicalHiddenSet A C hC)),
    if replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i then
      replicatedVal A C hC vis hid_rem U
    else 0

/-- Real 1-round threshold partial-decryption transcript under `replicatedAccessScheme` for
arbitrary monotone access structure `A`, authorized decrypting coalition `S`, and corrupt coalition
`C`: adversary sees `(replicatedShare_i)_{i ∈ C}` and honest partial decryptions over `S \ C`. -/
@[expose] noncomputable def replicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset Party) :
    PMF (ReplicatedView A d q S C) :=
  (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
    (iidFinset (S \ C) (polyUniformPMF d B_sm)).map fun e_sm =>
      (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val,
       fun i : ↥(S \ C) =>
         partialScaled scale ct
           (replicatedEffectiveShare A S hS i.val
             ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val))
           (e_sm i))

/-- Simulator for honest partial decryptions in `replicatedAccessScheme` given only
`(ct, target_pub, s_C)` (no knowledge of `s` or ciphertext error `e`): extracts `vis` from `s_C`,
samples remaining hidden shares outside `T*` uniformly, and sets `h*`'s partial decryption so that
the total combines to `ct.body - target_pub + castPoly (scale • e_sm_{h*})`. -/
@[expose] noncomputable def replicatedSimOfCorrupt {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (s_C : (i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) :
    PMF ((i : ↥(S \ C)) → Negacyclic (ZMod q) d) :=
  let Tstar := canonicalHiddenSet A C hC
  let hstar := replicatedCanonicalHonest A S hS C hC
  let vis := extractVisibleShares A C s_C
  (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → Negacyclic (ZMod q) d)).bind
    fun hid_rem =>
      let eff := replicatedEff A S hS C hC vis hid_rem
      (iidFinset (S \ C) (polyUniformPMF d B_sm)).map fun e_sm i =>
        if i.val = hstar then
          ct.body - target_pub - (∑ j ∈ S.erase hstar, ct.mask * eff j) + castPoly (scale • e_sm i)
        else
          partialScaled scale ct (eff i.val) (e_sm i)

/-- Full simulated replicated-SS partial-decryption transcript: samples `C`'s corrupt view from its
exact secret-independent distribution `(uniformOfFintype _).map (replicateView A C)` and runs
`replicatedSimOfCorrupt`. -/
@[expose] noncomputable def replicatedSim {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C) : PMF (ReplicatedView A d q S C) :=
  ((PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
      (replicateView A C)).bind fun s_C =>
    (replicatedSimOfCorrupt A S hS scale B_sm ct target_pub C hC s_C).map (s_C, ·)

/-- Real replicated-SS threshold BFV partial-decryption transcript (`scale = 1`). -/
@[expose] noncomputable def bfvReplicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset Party) :
    PMF (ReplicatedView A d q S C) :=
  replicatedReal A hempty S hS 1 B_sm s ct C

/-- Simulated replicated-SS threshold BFV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bfvReplicatedSim {d t q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (B_sm : ℕ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    PMF (ReplicatedView A d q S C) :=
  replicatedSim A S hS 1 B_sm ct (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) C hC

/-- Real replicated-SS threshold BGV partial-decryption transcript (`scale = t`). -/
@[expose] noncomputable def bgvReplicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (t B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset Party) :
    PMF (ReplicatedView A d q S C) :=
  replicatedReal A hempty S hS (t : ℤ) B_sm s ct C

/-- Simulated replicated-SS threshold BGV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bgvReplicatedSim {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (t B_sm : ℕ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    PMF (ReplicatedView A d q S C) :=
  replicatedSim A S hS (t : ℤ) B_sm ct (castPoly (BGV.centerLiftPoly m)) C hC

/-- Exact conditional distribution of `replicatedAllShares` under uniform keys for any unauthorized
coalition `C`: visible shares on `visibleShares A C` and remaining hidden shares outside `T*` are
independent uniform, while the `T*`-coordinate is uniquely fixed to make the total sum to `s`. -/
theorem replicatedAllShares_uniform_eq {G : Type} [AddCommGroup G] [Fintype G]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (C : Finset Party) (hC : ¬ A.authorized C) (s : G) :
    let Tstar := canonicalHiddenSet A C hC
    (PMF.uniformOfFintype (ReplicatedKey A G)).map (fun r => replicatedAllShares A r s) =
      (PMF.uniformOfFintype ((T : visibleShares A C) → G)).bind fun vis =>
        (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → G)).map fun hid_rem =>
          fun T : maxUnqual A =>
            if h : T.val = Tstar then
              s - ∑ U : ↥((maxUnqual A).erase Tstar), replicatedVal A C hC vis hid_rem U
            else
              replicatedVal A C hC vis hid_rem ⟨T.val, Finset.mem_erase.mpr ⟨h, T.property⟩⟩ := by
  classical
  dsimp only
  let Tstar := canonicalHiddenSet A C hC
  let hTstar : Tstar ∈ maxUnqual A := canonicalHiddenSet_mem_maxUnqual A C hC
  have hTstar_unauth : ¬ A.authorized Tstar := ((mem_maxUnqual A Tstar).mp hTstar).1
  have hvis_Tstar : visibleShares A Tstar = (maxUnqual A).erase Tstar := by
    ext U
    simp only [mem_visibleShares, Finset.mem_erase]
    exact ⟨fun ⟨hU, hnsub⟩ => ⟨fun h => hnsub (h ▸ Finset.Subset.rfl), hU⟩,
      fun ⟨hne, hU⟩ => ⟨hU, fun hsub => hne (maxUnqual_eq_of_subset A hTstar hU hsub).symm⟩⟩
  have hvis_sub : visibleShares A C ⊆ maxUnqual A := Finset.filter_subset _ _
  have hTstar_nvis : Tstar ∉ visibleShares A C :=
    fun h => ((mem_visibleShares A C Tstar).mp h).2 (subset_canonicalHiddenSet A C hC)
  have hsdiff_eq : maxUnqual A \ visibleShares A C = hiddenShares A C := by
    ext T
    simp only [Finset.mem_sdiff, mem_visibleShares, mem_hiddenShares]
    tauto
  let completeAt : ((U : ↥((maxUnqual A).erase Tstar)) → G) → (maxUnqual A → G) :=
    fun f T =>
      if h : T.val = Tstar then s - ∑ U : ↥((maxUnqual A).erase Tstar), f U
      else f ⟨T.val, Finset.mem_erase.mpr ⟨h, T.property⟩⟩
  let eqVis : visibleShares A Tstar ≃ ↥((maxUnqual A).erase Tstar) :=
    Equiv.subtypeEquivRight fun U => by simp [hvis_Tstar]
  let eqSplit :
      (((T : visibleShares A C) → G) × ((T : ↥((hiddenShares A C).erase Tstar)) → G)) ≃
      ((U : ↥((maxUnqual A).erase Tstar)) → G) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrLeft' (fun _ => G)
      (Equiv.subtypeEquivRight fun T => by simp [hsdiff_eq]))).trans
      (splitEraseEquiv hvis_sub hTstar_nvis)
  have hcomp : (fun r : ReplicatedKey A G => replicatedAllShares A r s) =
      completeAt ∘ (Equiv.piCongrLeft' (fun _ => G) eqVis) ∘
        (fun r (T : visibleShares A Tstar) =>
          replicatedAllShares A r s
            ⟨T.val, ((mem_visibleShares A Tstar T.val).mp T.property).1⟩) := by
    funext r
    ext ⟨T, hT⟩
    by_cases hEq : T = Tstar
    · subst hEq
      have hsum := sum_replicatedAllShares A hempty r s
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨Tstar, hT⟩ : maxUnqual A))] at hsum
      simp only [Function.comp_apply, completeAt, Equiv.piCongrLeft'_apply, eqVis,
        Equiv.subtypeEquivRight_symm_apply, ↓reduceDIte, Tstar]
      refine (eq_sub_of_add_eq hsum).trans (congrArg (s - ·) ?_)
      refine Finset.sum_bij (fun (U : maxUnqual A) hU =>
          (⟨U.val, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp hU).1 (Subtype.ext h), U.property⟩⟩ :
            ↥((maxUnqual A).erase Tstar)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : ↥((maxUnqual A).erase Tstar) => x.val) h))
        (fun U _ => ⟨⟨U.val, (Finset.mem_erase.mp U.property).2⟩, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp U.property).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    · simp only [Function.comp_apply, completeAt, Equiv.piCongrLeft'_apply, hEq, ↓reduceDIte, eqVis]
      rfl
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
    replicatedUniform_visibleSharesDist_eq A G hTstar_unauth s]
  relabel_uniform ← ((Equiv.piCongrLeft' (fun _ => G) eqVis).trans eqSplit.symm).symm with p

private theorem replicated_eff_sum_erase {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G) :
    let Tstar := canonicalHiddenSet A C hC
    let hstar := replicatedCanonicalHonest A S hS C hC
    ∑ U : ↥((maxUnqual A).erase Tstar), replicatedVal A C hC vis hid_rem U =
      replicatedEff A S hS C hC vis hid_rem hstar +
        ∑ j ∈ S.erase hstar, replicatedEff A S hS C hC vis hid_rem j := by
  dsimp only
  have hhstar : replicatedCanonicalHonest A S hS C hC ∈ S :=
    (Finset.mem_sdiff.mp (replicatedCanonicalHonest_mem_sdiff A S hS C hC)).1
  rw [Finset.add_sum_erase S (replicatedEff A S hS C hC vis hid_rem) hhstar]
  simp only [replicatedEff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_eq_single (replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩)]
  · simp
  · intro j _ hne
    simp [hne.symm]
  · intro h
    exact absurd (replicatedOwner_mem A S hS _) h

private noncomputable def replicatedBuild {d q : ℕ} (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (scale : ℤ) (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → Negacyclic (ZMod q) d)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) →
      Negacyclic (ZMod q) d)
    (e_rem : ↥((S \ C).erase (replicatedCanonicalHonest A S hS C hC)) → Negacyclic ℤ d)
    (z : Negacyclic ℤ d) : ReplicatedView A d q S C :=
  let hstar := replicatedCanonicalHonest A S hS C hC
  let eff := replicatedEff A S hS C hC vis hid_rem
  (replicateView A C vis, fun i =>
    if hi : i.val = hstar then
      ct.body - target_pub - (∑ j ∈ S.erase hstar, ct.mask * eff j) + castPoly (scale • z)
    else
      partialScaled scale ct (eff i.val) (e_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩))

private noncomputable def replicatedFullShares {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) (s : G)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (T : maxUnqual A) : G :=
  let Tstar := canonicalHiddenSet A C hC
  if h : T.val = Tstar then
    s - ∑ U : ↥((maxUnqual A).erase Tstar), replicatedVal A C hC vis hid_rem U
  else replicatedVal A C hC vis hid_rem ⟨T.val, Finset.mem_erase.mpr ⟨h, T.property⟩⟩

private theorem replicatedEffectiveShare_split_hidden {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (C : Finset Party) (hC : ¬ A.authorized C) (s : G)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G) (i : Party) :
    let Tstar := canonicalHiddenSet A C hC
    let hTstar := canonicalHiddenSet_mem_maxUnqual A C hC
    let hstar := replicatedCanonicalHonest A S hS C hC
    replicatedEffectiveShare A S hS i
        (replicatedShareOfAdditive A (replicatedFullShares A C hC s vis hid_rem) i) =
      (if hstar = i then replicatedFullShares A C hC s vis hid_rem ⟨Tstar, hTstar⟩ else 0) +
        replicatedEff A S hS C hC vis hid_rem i := by
  dsimp only
  let Tstar := canonicalHiddenSet A C hC
  let hTstar : Tstar ∈ maxUnqual A := canonicalHiddenSet_mem_maxUnqual A C hC
  simp only [replicatedEffectiveShare, replicatedShareOfAdditive, dite_eq_ite, Subtype.eta,
    replicatedEff]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨Tstar, hTstar⟩ : maxUnqual A))]
  congr 1
  refine Finset.sum_bij (fun (U : maxUnqual A) hU =>
      (⟨U.val, Finset.mem_erase.mpr
        ⟨fun heq => (Finset.mem_erase.mp hU).1 (Subtype.ext heq), U.property⟩⟩ :
        ↥((maxUnqual A).erase Tstar)))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : ↥((maxUnqual A).erase Tstar) => x.val) h))
    (fun U _ => ⟨⟨U.val, (Finset.mem_erase.mp U.property).2⟩,
      Finset.mem_erase.mpr
        ⟨fun heq => (Finset.mem_erase.mp U.property).1 (congrArg Subtype.val heq),
          Finset.mem_univ _⟩, rfl⟩)
    fun U hU => by
      have hne : U.val ≠ canonicalHiddenSet A C hC :=
        fun heq => (Finset.mem_erase.mp hU).1 (Subtype.ext heq)
      simp [replicatedFullShares, hne]

private theorem replicatedReal_eq_bind {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    replicatedReal A hempty S hS scale B_sm s ct C =
      (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).bind fun vis =>
        (PMF.uniformOfFintype
            ((T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) →
              Negacyclic (ZMod q) d)).bind fun hid_rem =>
          (iidFinset ((S \ C).erase (replicatedCanonicalHonest A S hS C hC))
              (polyUniformPMF d B_sm)).bind fun e_rem =>
            ((polyUniformPMF d B_sm).map (· - e)).map
              (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem) := by
  let hstar := replicatedCanonicalHonest A S hS C hC
  let hstar_sdiff : ↥(S \ C) := ⟨hstar, replicatedCanonicalHonest_mem_sdiff A S hS C hC⟩
  have hfactor : replicatedReal A hempty S hS scale B_sm s ct C =
      ((PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).map
          (fun r => replicatedAllShares A r s)).bind
        fun shares => (iidFinset (S \ C) (polyUniformPMF d B_sm)).map fun e_sm =>
          (fun i : C => replicatedShareOfAdditive A shares i.val,
           fun i : ↥(S \ C) => partialScaled scale ct
             (replicatedEffectiveShare A S hS i.val (replicatedShareOfAdditive A shares i.val))
             (e_sm i)) := by
    rw [replicatedReal, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    simp only [Function.comp_apply, replicatedAccessScheme, replicatedShare_eq_ofAdditive]
  rw [hfactor, replicatedAllShares_uniform_eq A hempty C hC s, PMF.bind_bind]
  refine congrArg _ (funext fun vis => ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun hid_rem => ?_)
  rw [Function.comp_apply, iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext z
  let full := replicatedFullShares A C hC s vis hid_rem
  refine Prod.ext (funext fun ⟨i, hiC⟩ => funext fun ⟨T, hT⟩ => ?_)
    (funext fun ⟨i, hiSC⟩ => ?_)
  · have hTne : T ≠ canonicalHiddenSet A C hC := fun heq =>
      ((mem_maxUnqualNotMem A i T).mp hT).2 (heq ▸ subset_canonicalHiddenSet A C hC hiC)
    have hTvis : T ∈ visibleShares A C := (mem_visibleShares_iff_exists A C T).mpr
      ⟨((mem_maxUnqualNotMem A i T).mp hT).1, i, hiC, ((mem_maxUnqualNotMem A i T).mp hT).2⟩
    simp only [Function.comp_apply, replicatedBuild, replicateView, replicatedShareOfAdditive,
      replicatedVal, hTne, hTvis, ↓reduceDIte]
  · change partialScaled scale ct
        (replicatedEffectiveShare A S hS i (replicatedShareOfAdditive A full i))
        (combineFinsetElem hstar_sdiff z e_rem ⟨i, hiSC⟩) =
      (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem (z - e)).2 ⟨i, hiSC⟩
    dsimp only [replicatedBuild]
    by_cases hih : i = hstar
    · have heff_h : replicatedEffectiveShare A S hS hstar (replicatedShareOfAdditive A full hstar) =
          s - ∑ j ∈ S.erase hstar, replicatedEff A S hS C hC vis hid_rem j := by
        rw [replicatedEffectiveShare_split_hidden A S hS C hC s vis hid_rem hstar, ite_eq_left rfl]
        simp only [replicatedFullShares, ↓reduceDIte]
        rw [replicated_eff_sum_erase A S hS C hC vis hid_rem]
        abel
      have hct1s : ct.mask * s = ct.body - target_pub - castPoly (scale • e) := by
        have := congrArg (ct.body - ·) hphase
        simp only [Ciphertext.phase] at this
        linear_combination this
      have hsub_eq : (⟨i, hiSC⟩ : ↥(S \ C)) = hstar_sdiff := Subtype.ext hih
      rw [dite_eq_left hih, hsub_eq, combineFinsetElem, dite_eq_left rfl, hih,
        partialScaled, heff_h, mul_sub, Finset.mul_sum, hct1s, smul_sub, map_sub]
      abel
    · have hsub_ne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff :=
        fun h => hih (congrArg Subtype.val h)
      rw [dite_eq_right hih, combineFinsetElem, dite_eq_right hsub_ne,
        replicatedEffectiveShare_split_hidden A S hS C hC s vis hid_rem i,
        ite_eq_right (Ne.symm hih), zero_add]

private theorem replicatedSim_eq_bind {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    replicatedSim A S hS scale B_sm ct target_pub C hC =
      (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).bind fun vis =>
        (PMF.uniformOfFintype
            ((T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) →
              Negacyclic (ZMod q) d)).bind fun hid_rem =>
          (iidFinset ((S \ C).erase (replicatedCanonicalHonest A S hS C hC))
              (polyUniformPMF d B_sm)).bind fun e_rem =>
            (polyUniformPMF d B_sm).map
              (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem) := by
  let hstar := replicatedCanonicalHonest A S hS C hC
  let hstar_sdiff : ↥(S \ C) := ⟨hstar, replicatedCanonicalHonest_mem_sdiff A S hS C hC⟩
  rw [replicatedSim, PMF.bind_map]
  refine congrArg _ (funext fun vis => ?_)
  dsimp only [Function.comp_apply, replicatedSimOfCorrupt]
  rw [extractVisibleShares_replicateView, PMF.map_bind]
  refine congrArg _ (funext fun hid_rem => ?_)
  rw [iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext z
  refine Prod.ext rfl (funext fun ⟨i, hiSC⟩ => ?_)
  by_cases hih : i = replicatedCanonicalHonest A S hS C hC
  · subst hih
    simp [replicatedBuild, combineFinsetElem, hstar_sdiff, hstar]
  · have hsub_ne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff :=
      fun h => hih (congrArg Subtype.val h)
    simp [replicatedBuild, hih, combineFinsetElem, hsub_ne]

/-- General monotone access structure unconditional statistical simulation: for any monotone
access structure `A` (`¬ A.authorized ∅`), any authorized decrypting coalition `S`, and any
unauthorized corrupt coalition `C`, the real and simulated 1-round partial-decryption transcripts
under `replicatedAccessScheme` have statistical distance at most
`(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem replicated_partialDecrypt_sim_dist_le {d q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (replicatedReal A hempty S hS scale B_sm s ct C)
        (replicatedSim A S hS scale B_sm ct target_pub C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  refine (closeTo_ofReal_iff_dist_le (by positivity)).mp ?_
  rw [replicatedReal_eq_bind A hempty S hS scale B_sm s ct target_pub e hphase C hC,
    replicatedSim_eq_bind A S hS scale B_sm ct target_pub C hC]
  peel_binds vis hid_rem e_rem
  exact ((polySmudging_sub_closeTo e he).map
    (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem)).symm

/-- Threshold BFV general access structure simulation: statistical distance
`≤ (d * B_e : ℝ) / (2 * B_sm + 1)` against any unauthorized coalition `C`. -/
theorem bfv_replicated_partialDecrypt_sim_dist_le {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (bfvReplicatedReal A hempty S hS B_sm s ct C)
        (bfvReplicatedSim A S hS B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  replicated_partialDecrypt_sim_dist_le A hempty S hS 1 s ct
    (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) e
    (by simpa only [map_add, one_smul] using hphase) he C hC

/-- Threshold BGV general access structure simulation: statistical distance
`≤ (d * B_e : ℝ) / (2 * B_sm + 1)` against any unauthorized coalition `C`. -/
theorem bgv_replicated_partialDecrypt_sim_dist_le {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (BGV.centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (bgvReplicatedReal A hempty S hS t B_sm s ct C)
        (bgvReplicatedSim A S hS t B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  replicated_partialDecrypt_sim_dist_le A hempty S hS (t : ℤ) s ct
    (castPoly (BGV.centerLiftPoly m)) e (by simpa only [map_add] using hphase) he C hC

end ReplicatedSimulation

end Cslib.Crypto.RLWE.ThresholdFHE
