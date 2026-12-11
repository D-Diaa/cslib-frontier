/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ObliviousRoutingPSI.Router
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Tactic.UniformRelabel

/-!
# Routed Fuzzy Private Set Intersection

Formalizes the routed fuzzy PSI protocol of [RichardsonRosulekXu2024] (ePrint 2024/1642) over any
`ObliviousRouter` (`CslibFrontier.Crypto.Protocols.ObliviousRoutingPSI.Router`), sharing one
unified execution distribution `ObliviousRouter.routedFuzzyPSI` across:

* `ObliviousRouter.routedFuzzyPSI_correct`: zero false negatives and false-positive probability at
  most `nS * nR * |ι| / |G|`.
* `ObliviousRouter.routedFuzzyPSI_receiver_private`: exact uniformity of the sender's routed
  answers (`senderView_eq_uniform`).
* `ObliviousRouter.routedFuzzyPSI_sender_private`: exact simulation of the receiver's view from
  the honest match pattern `matchPattern` alone (hiding which dyadic node/slot matched) and joint
  view-plus-output bound `≤ nS * nR * |ι| / |G|`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)

namespace Cslib.Crypto.Protocols.ObliviousRoutingPSI

variable {X Y Addr ι G : Type*} [DecidableEq Addr] [Fintype ι] [DecidableEq ι]
  [Fintype G] [DecidableEq G] [Nonempty G] {nR nS : ℕ}

/-- Joint protocol coins: for each `(sender item, receiver item)` pair, the receiver's routing key
and one routing mask per probe slot. -/
abbrev Coins (nS nR : ℕ) (ι G : Type*) : Type _ := Fin nS → Fin nR → G × (ι → G)

/-- Full transcript of one routed fuzzy PSI execution. -/
structure Transcript (nS nR : ℕ) (ι G : Type*) where
  /-- Receiver's routing keys, one per `(sender slot, receiver item)` pair. -/
  keys : Fin nS → Fin nR → G
  /-- Sender's routed answers at every probe slot (the sender's view). -/
  answers : Fin nS → Fin nR → ι → G
  /-- Sender-to-receiver message: the unordered set of routed tags per pair. -/
  tags : Fin nS → Fin nR → Finset G
  /-- Receiver's output. -/
  output : Finset (Fin nS)

/-- Receiver's decision rule: output sender slot `i` iff some key appears among its tags. -/
def psiDecide (keys : Fin nS → Fin nR → G) (tags : Fin nS → Fin nR → Finset G) :
    Finset (Fin nS) :=
  Finset.univ.filter fun i => ∃ j, keys i j ∈ tags i j

/-- Simulator slot: plant the key at a fixed slot iff the pair matches. -/
def simSlot [Nonempty ι] (b : Bool) (k : G) (v : ι → G) : ι → G :=
  ObliviousRouter.routeSlot (if b then some (Classical.arbitrary ι) else none) k v

/-- Simulated receiver view from the match pattern `M` alone (fresh keys, planted tags). -/
def simReceiverView [Nonempty ι] (M : Fin nS → Fin nR → Bool) :
    PMF ((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) :=
  (uniformOfFintype (Coins nS nR ι G)).map fun ω =>
    (fun i j => (ω i j).1, fun i j => Finset.univ.image (simSlot (M i j) (ω i j).1 (ω i j).2))

/-- Ideal receiver joint distribution: simulated view together with the ideal output `out`. -/
def idealReceiverJoint [Nonempty ι] (M : Fin nS → Fin nR → Bool) (out : Finset (Fin nS)) :
    PMF (((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) × Finset (Fin nS)) :=
  (simReceiverView (ι := ι) M).map fun v => (v, out)

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

/-- Deterministic transcript of the routed fuzzy PSI protocol on coins `ω`. -/
def transcript (R : Fin nR → Y) (S : Fin nS → X) (ω : Coins nS nR ι G) :
    Transcript nS nR ι G where
  keys i j := (ω i j).1
  answers i j := ρ.route (S i) (R j) (ω i j).1 (ω i j).2
  tags i j := Finset.univ.image (ρ.route (S i) (R j) (ω i j).1 (ω i j).2)
  output := psiDecide (fun i j => (ω i j).1)
    fun i j => Finset.univ.image (ρ.route (S i) (R j) (ω i j).1 (ω i j).2)

/-- **Unified execution distribution** of routed fuzzy PSI, shared by correctness and both
privacy statements. -/
def routedFuzzyPSI (R : Fin nR → Y) (S : Fin nS → X) : PMF (Transcript nS nR ι G) :=
  (uniformOfFintype (Coins nS nR ι G)).map (ρ.transcript R S)

open Classical in
/-- Ideal fuzzy intersection: sender slots near some receiver item. -/
def fuzzyInter (R : Fin nR → Y) (S : Fin nS → X) : Finset (Fin nS) :=
  Finset.univ.filter fun i => ∃ j, ρ.near (S i) (R j)

open Classical in
/-- Honest match pattern (the leakage of the routed protocol). -/
def matchPattern (R : Fin nR → Y) (S : Fin nS → X) : Fin nS → Fin nR → Bool :=
  fun i j => decide (ρ.near (S i) (R j))

/-- Sender's view: all routed answers. -/
def senderView (R : Fin nR → Y) (S : Fin nS → X) : PMF (Fin nS → Fin nR → ι → G) :=
  (ρ.routedFuzzyPSI R S).map Transcript.answers

/-- Receiver's view: its keys and the sender's tag sets. -/
def receiverView (R : Fin nR → Y) (S : Fin nS → X) :
    PMF ((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) :=
  (ρ.routedFuzzyPSI R S).map fun t => (t.keys, t.tags)

/-- Receiver's real joint view and output. -/
def receiverJoint (R : Fin nR → Y) (S : Fin nS → X) :
    PMF (((Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G)) × Finset (Fin nS)) :=
  (ρ.routedFuzzyPSI R S).map fun t => ((t.keys, t.tags), t.output)

omit [DecidableEq ι] in
/-- Membership in the ideal fuzzy intersection. -/
theorem mem_fuzzyInter {R : Fin nR → Y} {S : Fin nS → X} {i : Fin nS} :
    i ∈ ρ.fuzzyInter R S ↔ ∃ j, ρ.near (S i) (R j) := by
  unfold fuzzyInter
  simp

omit [Fintype G] [Nonempty G] in
/-- No false negatives, on every execution. -/
theorem mem_output_of_mem_fuzzyInter (R : Fin nR → Y) (S : Fin nS → X) (ω : Coins nS nR ι G)
    {i : Fin nS} (hi : i ∈ ρ.fuzzyInter R S) : i ∈ (ρ.transcript R S ω).output := by
  obtain ⟨j, hj⟩ := ρ.mem_fuzzyInter.1 hi
  obtain ⟨l, ⟨-, hroute⟩, -⟩ := ρ.route_unique_hit (G := G) hj
  simp only [transcript, psiDecide, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, Finset.mem_image.2 ⟨l, Finset.mem_univ _, by simp [hroute]⟩⟩

omit [Fintype G] [Nonempty G] in
private theorem output_ne_subset (R : Fin nR → Y) (S : Fin nS → X) :
    {ω : Coins nS nR ι G | (ρ.transcript R S ω).output ≠ ρ.fuzzyInter R S} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin nS × Fin nR × ι)),
        {ω | (ω t.1 t.2.1).2 t.2.2 = (ω t.1 t.2.1).1} := by
  intro ω hne
  have hsub : ρ.fuzzyInter R S ⊆ (ρ.transcript R S ω).output :=
    fun i hi => ρ.mem_output_of_mem_fuzzyInter R S ω hi
  obtain ⟨i, hio, hif⟩ :=
    Finset.not_subset.1 fun hcon => hne (Finset.Subset.antisymm hcon hsub)
  simp only [transcript, psiDecide, Finset.mem_filter, Finset.mem_univ, true_and] at hio
  obtain ⟨j, hj⟩ := hio
  have hnear : ¬ ρ.near (S i) (R j) := fun h => hif (ρ.mem_fuzzyInter.2 ⟨j, h⟩)
  rw [ρ.route_of_not_near hnear] at hj
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hj
  exact Set.mem_iUnion₂.2 ⟨(i, j, l), Finset.mem_univ _, hl⟩

end ObliviousRouter

omit [DecidableEq G] in
private theorem prob_slot_collision (i : Fin nS) (j : Fin nR) (l : ι) :
    ((uniformOfFintype (Coins nS nR ι G)).toOuterMeasure
      {ω | (ω i j).2 l = (ω i j).1}).toReal = 1 / Fintype.card G := by
  classical
  have hset : {ω : Coins nS nR ι G | (ω i j).2 l = (ω i j).1} =
      (fun ω => ω i j) ⁻¹' {p | p.2 l = p.1} := rfl
  have hmap : (uniformOfFintype (Coins nS nR ι G)).map (fun ω => ω i j) =
      uniformOfFintype (G × (ι → G)) := by
    rw [show (fun ω : Coins nS nR ι G => ω i j) = (fun f => f j) ∘ (fun ω => ω i) from rfl,
      ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_pi_map_eval,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_eval]
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard : (Finset.univ.filter fun p : G × (ι → G) =>
      p ∈ {p : G × (ι → G) | p.2 l = p.1}).card = Fintype.card (ι → G) := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij' (fun p => p.2) (fun u => (u l, u))
      (fun _ _ => Finset.mem_univ _) (fun _ _ => by simp)
      (fun _ hp => Prod.ext (by simpa using hp) rfl) (fun _ _ => rfl)
  rw [hcard, Fintype.card_prod]
  have h1 : (Fintype.card (ι → G) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  push_cast
  rw [mul_comm (Fintype.card G : ℝ), div_mul_cancel_left₀ h1, one_div]

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

/-- **Correctness of routed fuzzy PSI**: zero false negatives (`fuzzyInter ⊆ output` on every
execution) and false-positive probability at most `nS * nR * |ι| / |G|`. -/
theorem routedFuzzyPSI_correct (R : Fin nR → Y) (S : Fin nS → X) :
    (∀ t ∈ (ρ.routedFuzzyPSI (G := G) R S).support, ρ.fuzzyInter R S ⊆ t.output) ∧
      ((ρ.routedFuzzyPSI (G := G) R S).toOuterMeasure
          {t | t.output ≠ ρ.fuzzyInter R S}).toReal ≤
        ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  refine ⟨fun t ht i hi => ?_, ?_⟩
  · rw [routedFuzzyPSI, PMF.support_map] at ht
    obtain ⟨ω, -, rfl⟩ := ht
    exact ρ.mem_output_of_mem_fuzzyInter R S ω hi
  · rw [routedFuzzyPSI, PMF.toOuterMeasure_map_apply]
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ (ρ.output_ne_subset R S)).trans
      ((Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans (le_of_eq ?_))
    simp only [prob_slot_collision, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_one_div, mul_assoc]

/-- The sender's routed view is exactly uniform, whatever the receiver's set. -/
theorem senderView_eq_uniform (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.senderView (G := G) R S = uniformOfFintype (Fin nS → Fin nR → ι → G) := by
  let E : Coins nS nR ι G ≃ (Fin nS → Fin nR → (ι → G) × G) :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun j => slotEquiv (ρ.hitSlot (S i) (R j))
  let F : (Fin nS → Fin nR → (ι → G) × G) ≃
      (Fin nS → Fin nR → ι → G) × (Fin nS → Fin nR → G) :=
    (Equiv.piCongrRight fun _ => Equiv.arrowProdEquivProdArrow _ _ _).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have h : Transcript.answers ∘ ρ.transcript (G := G) R S = Prod.fst ∘ (E.trans F) := by
    funext ω i j
    exact (slotEquiv_fst _ (ω i j)).symm
  rw [senderView, routedFuzzyPSI, PMF.map_comp, h, ← PMF.map_comp, uniformOfFintype_map_equiv,
    Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]

/-- **Receiver privacy of routed fuzzy PSI**: the sender's view is identically distributed for
any two receiver sets (hence within `nS * nR * |ι| / |G|`). -/
theorem routedFuzzyPSI_receiver_private (R₁ R₂ : Fin nR → Y) (S : Fin nS → X) :
    ρ.senderView (G := G) R₁ S = ρ.senderView R₂ S ∧
      dist (ρ.senderView (G := G) R₁ S) (ρ.senderView R₂ S) ≤
        ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  have h : ρ.senderView (G := G) R₁ S = ρ.senderView R₂ S := by
    rw [senderView_eq_uniform, senderView_eq_uniform]
  refine ⟨h, ?_⟩
  rw [h, dist_self]
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end ObliviousRouter

private def slotPerm [Nonempty ι] : Option ι → (G × (ι → G) ≃ G × (ι → G))
  | none => Equiv.refl _
  | some l => Equiv.prodCongr (Equiv.refl G)
      ((Equiv.swap l (Classical.arbitrary ι)).arrowCongr (Equiv.refl G))

omit [Fintype ι] [DecidableEq G] [Fintype G] [Nonempty G] in
private theorem slotPerm_fst [Nonempty ι] (o : Option ι) (p : G × (ι → G)) :
    (slotPerm o p).1 = p.1 := by
  cases o <;> rfl

omit [Fintype G] [Nonempty G] in
private theorem image_routeSlot_eq [Nonempty ι] (o : Option ι) (k : G) (u : ι → G) :
    Finset.univ.image (ObliviousRouter.routeSlot o k u) =
      Finset.univ.image (simSlot o.isSome k (slotPerm o (k, u)).2) := by
  cases o with
  | none => simp [simSlot, slotPerm]
  | some l =>
    set σ := Equiv.swap l (Classical.arbitrary ι) with hσ
    have hcomp : ObliviousRouter.routeSlot (some l) k u = simSlot true k (u ∘ σ) ∘ σ := by
      funext x
      by_cases hx : x = l
      · subst hx
        simp [simSlot, ObliviousRouter.routeSlot, σ]
      · have hne : σ x ≠ Classical.arbitrary ι := by
          rw [Ne, hσ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
          exact hx
        simp [simSlot, ObliviousRouter.routeSlot, Ne.symm hx, Ne.symm hne, σ]
    rw [hcomp, ← Finset.image_image, Finset.image_univ_equiv]
    simp only [slotPerm]
    rfl

namespace ObliviousRouter

variable (ρ : ObliviousRouter X Y Addr ι)

omit [DecidableEq ι] in
private theorem matchPattern_eq_isSome (R : Fin nR → Y) (S : Fin nS → X) (i : Fin nS)
    (j : Fin nR) : ρ.matchPattern R S i j = (ρ.hitSlot (S i) (R j)).isSome := by
  unfold matchPattern
  cases h : ρ.hitSlot (S i) (R j) with
  | none => simp [ρ.hitSlot_eq_none_iff.1 h]
  | some l => simp [ρ.near_iff_exists_slot.2 ⟨l, ρ.hitSlot_eq_some_iff.1 h⟩]

/-- The receiver's real view equals the simulation from the honest match pattern. -/
theorem receiverView_eq_sim [Nonempty ι] (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.receiverView (G := G) R S = simReceiverView (ι := ι) (G := G) (ρ.matchPattern R S) := by
  let P : Coins nS nR ι G ≃ Coins nS nR ι G :=
    Equiv.piCongrRight fun i => Equiv.piCongrRight fun j => slotPerm (ρ.hitSlot (S i) (R j))
  let simF : Coins nS nR ι G → (Fin nS → Fin nR → G) × (Fin nS → Fin nR → Finset G) :=
    fun ω => (fun i j => (ω i j).1,
      fun i j => Finset.univ.image (simSlot (ρ.matchPattern R S i j) (ω i j).1 (ω i j).2))
  have h : (fun t : Transcript nS nR ι G => (t.keys, t.tags)) ∘ ρ.transcript R S = simF ∘ P := by
    funext ω
    refine Prod.ext (funext fun i => funext fun j => (slotPerm_fst _ (ω i j)).symm)
      (funext fun i => funext fun j => ?_)
    change Finset.univ.image (routeSlot (ρ.hitSlot (S i) (R j)) (ω i j).1 (ω i j).2) =
      Finset.univ.image (simSlot (ρ.matchPattern R S i j) (slotPerm _ (ω i j)).1
        (slotPerm _ (ω i j)).2)
    rw [slotPerm_fst, matchPattern_eq_isSome]
    exact image_routeSlot_eq _ _ _
  rw [receiverView, routedFuzzyPSI, simReceiverView, PMF.map_comp, h]
  relabel_uniform P

/-- **Sender privacy of routed fuzzy PSI**: the receiver's view is exactly simulated from the
honest match pattern (hiding which dyadic node / probe slot matched), and its joint view and
output is within `nS * nR * |ι| / |G|` of the simulated view paired with `fuzzyInter`. -/
theorem routedFuzzyPSI_sender_private [Nonempty ι] (R : Fin nR → Y) (S : Fin nS → X) :
    ρ.receiverView (G := G) R S = simReceiverView (ι := ι) (G := G) (ρ.matchPattern R S) ∧
      dist (ρ.receiverJoint (G := G) R S)
          (idealReceiverJoint (ι := ι) (G := G) (ρ.matchPattern R S) (ρ.fuzzyInter R S)) ≤
        ((nS : ℝ) * nR * Fintype.card ι) / Fintype.card G := by
  refine ⟨ρ.receiverView_eq_sim R S, ?_⟩
  have hreal : ρ.receiverJoint (G := G) R S =
      (ρ.receiverView R S).map fun v => (v, psiDecide v.1 v.2) := by
    rw [receiverJoint, receiverView, routedFuzzyPSI, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  have hideal : idealReceiverJoint (ι := ι) (G := G) (ρ.matchPattern R S) (ρ.fuzzyInter R S) =
      (ρ.receiverView R S).map fun v => (v, ρ.fuzzyInter R S) := by
    rw [idealReceiverJoint, ρ.receiverView_eq_sim]
  rw [hreal, hideal]
  refine (Cslib.Probability.PMF.dist_map_map_le _ _ _).trans
    (le_trans (le_of_eq ?_) (ρ.routedFuzzyPSI_correct R S).2)
  rw [receiverView, routedFuzzyPSI, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  congr 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, true_and]
  rfl

end ObliviousRouter

/-- Non-vacuity witness (`w = 4`, `y = 7`, `δ = 3`, `G = Fin 29`): false-positive bound `≤ 5 / 29`
strictly `< 1`, together with exact uniformity and simulation privacy. -/
private example :
    (((ballRouter 4 3).routedFuzzyPSI (G := Fin 29) ![7] ![(6 : Fin (2 ^ 4))]).toOuterMeasure
        {t | t.output ≠ (ballRouter 4 3).fuzzyInter ![7] ![(6 : Fin (2 ^ 4))]}).toReal ≤
      5 / 29 ∧ (5 / 29 : ℝ) < 1 := by
  refine ⟨?_, (div_lt_one (Nat.cast_pos.2 (by decide))).2 (Nat.cast_lt.2 (by decide))⟩
  have := ((ballRouter 4 3).routedFuzzyPSI_correct (G := Fin 29) ![7]
    ![(6 : Fin (2 ^ 4))]).2
  simpa [Fintype.card_fin] using this

end Cslib.Crypto.Protocols.ObliviousRoutingPSI
