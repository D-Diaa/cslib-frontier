/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.Product

/-!
# Sponge Construction Indifferentiability

This module proves indifferentiability upper bounds for the sponge construction with any
non-empty injective padding whose last block is nonzero (`IsSpongePadding`, instantiated with
`Cslib.BitString.pad10star`, which is *not* prefix-free) after
[BertoniDaemenPeetersVanAssche2008]:

* **Random Transformation (`spongeRF_indifferentiable`)**: distinguishing advantage at most
  `Q² / |C|` for total primitive-call budget `Q`.
* **Random Permutation (`spongeRP_indifferentiable`)**: distinguishing advantage at most
  `Q² / |C| + Q (Q - 1) / (2 |R| |C|)` (proved via the sharper bound `Q² / |C|`) for bidirectional
  `(P, P⁻¹)` queries of total budget `Q`.

Both theorems share a single weighted consistency proof (`spongeCoupled_weighted`) over the unified
two-phase coupling from `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeSim`.

## Scope

* **Citation status (unregistered steps):** `[BertoniDaemenPeetersVanAssche2008]` is cited as
  background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main results

* `Cslib.Crypto.spongeRF_indifferentiable`: random-transformation sponge indifferentiability bound
  `Q² / |C|`.
* `Cslib.Crypto.spongeRP_indifferentiable`: random-permutation sponge indifferentiability bound
  `Q² / |C| + Q (Q - 1) / (2 |R| |C|)`.
* `Cslib.Crypto.spongeRF_pad10star_indifferentiable`: random-transformation instantiation with
  `Cslib.BitString.pad10star`.
* `Cslib.Crypto.spongeRP_pad10star_indifferentiable`: random-permutation instantiation with
  `Cslib.BitString.pad10star`.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

section SpongeWeighted

/-! ### Weight function and pending-count transitions -/

private noncomputable def spongeWeight {M R C : Type} [AddGroup R] [Fintype R] [Zero C] [Fintype C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R)
    (st : SpongeCoupledState M R C k) : ℝ≥0∞ :=
  (Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
    (Fintype.card R : ℝ≥0∞) ^ spongePending pad st

private theorem spongeCard_inv_mul_prod {R C : Type} [Fintype R]
    [Fintype C] [Nonempty C] :
    (Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card (R × C) : ℝ≥0∞) = (Fintype.card R : ℝ≥0∞) := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_left_comm,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]

private theorem spongeCard_inv_mul_rc {R C : Type} [Fintype R] [Nonempty R]
    [Fintype C] [Nonempty C] :
    (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card (R × C) : ℝ≥0∞) = 1 := by
  rw [mul_assoc, spongeCard_inv_mul_prod,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

private theorem spongeFilter_length_flip_one {α β : Type}
    {l : List (α × β)} (hnd : l.Pairwise (fun a b => a.1 ≠ b.1))
    {P Q : α × β → Bool} {p : α × β} (hp : p ∈ l) (hP : P p = true) (hQ : Q p = false)
    (hother : ∀ q ∈ l, q.1 ≠ p.1 → Q q = P q) :
    (l.filter Q).length + 1 = (l.filter P).length := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hnd with ⟨ha, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hr
    · have hflt : rest.filter Q = rest.filter P :=
        List.filter_congr fun q hq => hother q (List.mem_cons_of_mem _ hq) (Ne.symm (ha q hq))
      simp [hP, hQ, hflt]
    · have hne : a.1 ≠ p.1 := ha p hr
      have haeq := hother a List.mem_cons_self hne
      have hih := ih hrest hr (fun q hq => hother q (List.mem_cons_of_mem _ hq))
      simp only [List.filter_cons, haeq]
      cases P a <;> simp <;> omega

private theorem spongeWalk_cons_fwd_isNone_other {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    (hpad : IsSpongePadding pad) {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {prevR : R} {pref : List R} {m : M} {j : Fin (k + 1)}
    (hct : st.capTree x.2 = some (prevR, pref))
    (hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1])
    {m' : M} {j' : Fin (k + 1)} (hne : (m', j') ≠ (m, j)) :
    (spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone =
      (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone := by
  cases hw : spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0) with
  | some v => simp [spongeWalk_cons_preserve hx hw]
  | none =>
    cases hw2 : spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0) with
    | none => rfl
    | some v =>
      rcases spongeWalk_cons_fwd hinv hfresh hw2 with hold | ⟨pR, pr, hct', hblks', _⟩
      · rw [hw] at hold; cases hold
      · rw [hct] at hct'; cases hct'
        obtain ⟨rfl, hj⟩ := spongePad_replicate_inj hpad (hblks'.trans hblks.symm)
        exact (hne (Prod.ext rfl (Fin.ext hj))).elim

private theorem spongePending_cons_fwd_nondecode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    (hnodec : ∀ prevR pref m (j : Fin (k + 1)), st.capTree x.2 = some (prevR, pref) →
      pad m ++ List.replicate j.val 0 ≠ pref ++ [-prevR + x.1])
    (ct' : C → Option (R × List R)) (b' : Bool) :
    spongePending pad { st with table := (x, y) :: st.table, capTree := ct', bad := b' } =
      spongePending pad st := by
  unfold spongePending; congr 1
  refine List.filter_congr fun ⟨⟨m, j⟩, _⟩ _ => ?_
  dsimp only
  cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
  | some v => simp [spongeWalk_cons_preserve hx hw]
  | none =>
    cases hw2 : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) with
    | none => rfl
    | some v =>
      rcases spongeWalk_cons_fwd hinv hfresh hw2 with hold | ⟨pR, pr, hct', hblks', _⟩
      · rw [hw] at hold; cases hold
      · exact absurd hblks' (hnodec pR pr m j hct')

private theorem spongePending_cons_fwd_decode_hit {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    (hpad : IsSpongePadding pad) {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {prevR : R} {pref : List R} {m : M} {j : Fin (k + 1)} {yr : R}
    (hct : st.capTree x.2 = some (prevR, pref))
    (hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1])
    (hc : st.cacheF.lookup (m, j) = some yr) (ct' : C → Option (R × List R)) (b' : Bool) :
    spongePending pad { st with table := (x, y) :: st.table, capTree := ct', bad := b' } + 1 =
      spongePending pad st := by
  have hold_none : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none := by
    rw [hblks, spongeWalk_concat, hinv.capTree_walk x.2 prevR pref hct]
    simp [add_neg_cancel_left, hx]
  have hnew_some : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) =
      some y := by
    rw [hblks, spongeWalk_concat,
      spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref hct)]
    simp [add_neg_cancel_left]
  unfold spongePending
  refine spongeFilter_length_flip_one hinv.cacheF_nodup (List.mem_of_lookup_eq_some hc)
    (by simp [hold_none]) (by simp [hnew_some]) fun ⟨⟨m', j'⟩, _⟩ _ hne =>
    spongeWalk_cons_fwd_isNone_other hpad hinv hx hfresh hct hblks hne

private theorem spongePending_cons_fwd_decode_miss {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    (hpad : IsSpongePadding pad) {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {prevR : R} {pref : List R} {m : M} {j : Fin (k + 1)} {yr : R}
    (hct : st.capTree x.2 = some (prevR, pref))
    (hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1])
    (hc : st.cacheF.lookup (m, j) = none) (ct' : C → Option (R × List R)) (b' : Bool) :
    spongePending pad
      { st with cacheF := ((m, j), yr) :: st.cacheF,
                table := (x, y) :: st.table, capTree := ct', bad := b' } =
      spongePending pad st := by
  have hnew_some : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) =
      some y := by
    rw [hblks, spongeWalk_concat,
      spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref hct)]
    simp [add_neg_cancel_left]
  unfold spongePending
  simp only [List.filter_cons, hnew_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact List.filter_congr fun ⟨⟨m', j'⟩, _⟩ hq =>
    spongeWalk_cons_fwd_isNone_other hpad hinv hx hfresh hct hblks
      (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc _ hq)))

private theorem spongePending_cons_inv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table x.2) (b' : Bool) :
    spongePending pad { st with table := (x, y) :: st.table, bad := b' } =
      spongePending pad st := by
  unfold spongePending; congr 1
  exact List.filter_congr fun ⟨⟨m', j'⟩, _⟩ _ => by
    dsimp only; rw [spongeWalk_cons_inv hinv hfresh]

private theorem spongeFillMsg_apply_eq_pow_inv {M R : Type} [DecidableEq M]
    [Fintype R] [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M)
    (d : Fin (k + 1) → R) (hagree : ∀ j r, c.lookup (m, j) = some r → d j = r) :
    spongeFillMsg c m d =
      (Fintype.card R : ℝ≥0∞)⁻¹ ^
        (Finset.univ.filter fun j : Fin (k + 1) => (c.lookup (m, j)).isNone).card := by
  rw [spongeFillMsg, Probability.PMF.pi_apply, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hl : c.lookup (m, j) with
  | some r => simp [hagree j r hl]
  | none => simp

private theorem spongePending_stepH {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    (m : M) (d : Fin (k + 1) → R) :
    spongePending pad (spongeStepH st m d) =
      spongePending pad st +
        (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
  let P : (M × Fin (k + 1)) × R → Bool := fun ((m', j'), _) =>
    (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone
  let step := fun (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) =>
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      js.Nodup → (∀ j ∈ js, acc.lookup (m, j) = none →
        spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none) →
      ((js.foldl step acc).filter P).length =
        (acc.filter P).length + (js.filter fun j => (acc.lookup (m, j)).isNone).length := by
    intro js; induction js with
    | nil => intro acc _ _; simp
    | cons j₀ js ih =>
      intro acc hnd hnone
      rcases List.nodup_cons.mp hnd with ⟨hj₀, hnd_js⟩
      rw [List.foldl_cons, List.filter_cons]
      have hother : ∀ j ∈ js, (step acc j₀).lookup (m, j) = acc.lookup (m, j) := fun j hj => by
        dsimp only [step]
        cases acc.lookup (m, j₀) with
        | some _ => rfl
        | none =>
          have hne : (m, j) ≠ (m, j₀) := fun h => hj₀ ((Prod.mk.inj h).2 ▸ hj)
          rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      have hih := ih (step acc j₀) hnd_js fun j hj hl =>
        hnone j (List.mem_cons_of_mem _ hj) (hother j hj ▸ hl)
      have hflt : (js.filter fun j => ((step acc j₀).lookup (m, j)).isNone) =
          (js.filter fun j => (acc.lookup (m, j)).isNone) :=
        List.filter_congr fun j hj => by rw [hother j hj]
      rw [hih, hflt]
      dsimp only [step]
      cases hlu : acc.lookup (m, j₀) with
      | some _ => simp
      | none =>
        have hp : P ((m, j₀), d j₀) = true := by simp [P, hnone j₀ List.mem_cons_self hlu]
        simp [hp]; omega
  have hnone0 : ∀ j ∈ List.finRange (k + 1), st.cacheF.lookup (m, j) = none →
      spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none := fun j _ hl => by
    cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
    | none => rfl
    | some v => have := hinv.completed_eq_cache m j v hw; rw [hl] at this; cases this
  have hcard : ((List.finRange (k + 1)).filter fun j => (st.cacheF.lookup (m, j)).isNone).length =
      (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (k + 1)).filter _)]
    congr 1; ext j; simp
  rw [spongePending, spongeStepH, spongeInsertMissing, ← hcard]
  exact hfold (List.finRange (k + 1)) st.cacheF (List.nodup_finRange (k + 1)) hnone0

/-! ### Generic `tsum` / uniform-draw weighted cancellation helpers -/

open Classical in
private theorem spongeBind_tsum_le {α β : Type} (p : PMF α) (k : α → PMF β)
    (P : α → Prop) (Q : β → Prop) (w : β → ℝ≥0∞)
    (hback : ∀ a b, a ∈ p.support → b ∈ (k a).support → Q b → P a) :
    (∑' b : β, if b ∈ (p.bind k).support ∧ Q b then (p.bind k) b * w b else 0) ≤
      ∑' a : α, if a ∈ p.support ∧ P a then
        p a * (∑' b : β, if b ∈ (k a).support ∧ Q b then k a b * w b else 0) else 0 := by
  calc _ ≤ ∑' b, ∑' a, if a ∈ p.support ∧ b ∈ (k a).support ∧ Q b then
            p a * (k a b * w b) else 0 := by
          refine tsum_le_tsum fun b => ?_
          split_ifs with hb
          · rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
            refine tsum_le_tsum fun a => ?_
            by_cases h1 : a ∈ p.support
            · by_cases h2 : b ∈ (k a).support
              · rw [ite_eq_left_iff.mpr fun h => absurd ⟨h1, h2, hb.2⟩ h, mul_assoc]
              · rw [(PMF.apply_eq_zero_iff _ _).mpr h2, mul_zero, zero_mul]; exact zero_le
            · rw [(PMF.apply_eq_zero_iff _ _).mpr h1, zero_mul, zero_mul]; exact zero_le
          · exact zero_le
    _ = ∑' a, ∑' b, if a ∈ p.support ∧ b ∈ (k a).support ∧ Q b then
          p a * (k a b * w b) else 0 := tsum_comm
    _ ≤ _ := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ p.support ∧ P a
          · rw [ite_eq_left_iff.mpr fun h => absurd ha h, ← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun b => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
            · exact zero_le
            · rw [mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
            exact le_of_eq (tsum_eq_zero_iff.mpr fun b => by
              split_ifs with hab
              · exact absurd ⟨hab.1, hback a b hab.1 hab.2.1 hab.2.2⟩ ha
              · rfl)

open Classical in
private theorem spongeWeighted_uniformRC_single {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (eval : PermQuery (R × C) → R × C)
    (y0 : R × C) (st : SpongeCoupledState M R C k)
    (F : R × C → SpongeCoupledState M R C k) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : (y0, F y0) ∈ ((PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc))).support →
      spongeConsistent pad eval (F y0) → g (y0, F y0) ≤ c * spongeWeight pad (F y0))
    (hwt : spongeConsistent pad eval (F y0) →
      (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * spongeWeight pad (F y0) =
        spongeWeight pad st) :
    let step := (PMF.uniformOfFintype R).bind fun yr =>
      (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc))
    (∑' y : (R × C) × SpongeCoupledState M R C k,
        if y ∈ step.support ∧ spongeConsistent pad eval y.2 ∧ y.1 = y0 then step y * g y else 0) ≤
      c * spongeWeight pad st := by
  intro step
  rw [tsum_eq_single (y0, F y0)]
  · split_ifs with h
    · have hmass : step (y0, F y0) = (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ := by
        simp only [step, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single y0.1]
        · rw [tsum_eq_single y0.2]
          · simp
          · intro yc hyc
            simp [show y0 ≠ (y0.1, yc) from fun heq => hyc (congrArg Prod.snd heq).symm]
        · intro yr hyr
          exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a => by
            simp [show y0 ≠ (yr, a) from fun heq => hyr (congrArg Prod.fst heq).symm])
      rw [hmass]
      calc _ ≤ ((Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹) *
                (c * spongeWeight pad (F y0)) :=
            mul_le_mul_of_nonneg_left (hg h.1 h.2.1) zero_le
        _ = c * ((Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
              spongeWeight pad (F y0)) := by ring
        _ = c * spongeWeight pad st := by rw [hwt h.2.1]
    · exact zero_le
  · intro y hy
    split_ifs with h
    · exfalso; have hmem := h.1
      simp only [step, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
      obtain ⟨yr, _, yc, _, rfl⟩ := hmem
      exact hy (Prod.ext h.2.2 (congrArg F h.2.2))
    · rfl

open Classical in
private theorem spongeWeighted_uniformC_single {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (eval : PermQuery (R × C) → R × C)
    (y0 : R × C) (yr : R) (st : SpongeCoupledState M R C k)
    (F : C → SpongeCoupledState M R C k) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : (y0, F y0.2) ∈ ((PMF.uniformOfFintype C).map fun yc => ((yr, yc), F yc)).support →
      spongeConsistent pad eval (F y0.2) → g (y0, F y0.2) ≤ c * spongeWeight pad (F y0.2))
    (hwt : spongeConsistent pad eval (F y0.2) →
      (Fintype.card C : ℝ≥0∞)⁻¹ * spongeWeight pad (F y0.2) = spongeWeight pad st) :
    let step := (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F yc)
    (∑' y : (R × C) × SpongeCoupledState M R C k,
        if y ∈ step.support ∧ spongeConsistent pad eval y.2 ∧ y.1 = y0 then step y * g y else 0) ≤
      c * spongeWeight pad st := by
  intro step
  rw [tsum_eq_single (y0, F y0.2)]
  · split_ifs with h
    · have hyr : yr = y0.1 := by
        have hmem := h.1; simp only [step, PMF.mem_support_map_iff] at hmem
        obtain ⟨yc, _, heq⟩ := hmem; exact congrArg (Prod.fst ∘ Prod.fst) heq
      have hmass : step (y0, F y0.2) = (Fintype.card C : ℝ≥0∞)⁻¹ := by
        simp only [step, PMF.map_apply]
        rw [tsum_eq_single y0.2]
        · simp [hyr]
        · intro yc hyc
          simp [show y0 ≠ (yr, yc) from fun heq => hyc (congrArg Prod.snd heq).symm]
      rw [hmass]
      calc _ ≤ (Fintype.card C : ℝ≥0∞)⁻¹ * (c * spongeWeight pad (F y0.2)) :=
            mul_le_mul_of_nonneg_left (hg h.1 h.2.1) zero_le
        _ = c * ((Fintype.card C : ℝ≥0∞)⁻¹ * spongeWeight pad (F y0.2)) := by ring
        _ = c * spongeWeight pad st := by rw [hwt h.2.1]
    · exact zero_le
  · intro y hy
    split_ifs with h
    · exfalso; have hmem := h.1; simp only [step, PMF.mem_support_map_iff] at hmem
      obtain ⟨yc, _, rfl⟩ := hmem
      have hyc : yc = y0.2 := congrArg Prod.snd h.2.2
      exact hy (Prod.ext h.2.2 (congrArg F hyc))
    · rfl

/-! ### Shared forward-step weighted lemma (reused by Phase 1 AND Phase 2) -/

open Classical in
private theorem spongeFwdStep_weighted_decode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (x : R × C) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (prevR : R) (pref : List R) (m : M) (j : Fin (k + 1))
    (hl : st.table.lookup x = none) (hct : st.capTree x.2 = some (prevR, pref))
    (hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j))
    (c : ℝ≥0∞) (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ y ∈ (spongeCoupledFwdStep k padInv x st).support,
      spongeConsistent pad eval y.2 → y.1 = eval (.forward x) → g y ≤ c * spongeWeight pad y.2) :
    (∑' y, if y ∈ (spongeCoupledFwdStep k padInv x st).support ∧
        spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward x) then
      spongeCoupledFwdStep k padInv x st y * g y else 0) ≤ c * spongeWeight pad st := by
  have hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1] :=
    ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mp hdec).symm
  cases hcm : st.cacheF.lookup (m, j) with
  | some yr =>
    have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype C).map fun yc =>
        ((yr, yc), spongeStepFwdOnTree st x (pref ++ [-prevR + x.1]) (yr, yc)) := by
      simp [spongeCoupledFwdStep, hl, hct, hdec, hcm]
    rw [hstep]
    refine spongeWeighted_uniformC_single eval (eval (.forward x)) yr st _ c g
      (fun h1 h2 => hg _ (hstep ▸ h1) h2 rfl) fun hcons => ?_
    have hfr : ¬spongeTouchedCap st.table (eval (.forward x)).2 := by
      rw [← spongeTouchedCapBool_eq_true_iff]
      have := hcons.1; simp [spongeStepFwdOnTree, hc.1] at this; simp [this]
    have hp := spongePending_cons_fwd_decode_hit hpad hc.2.1 (y := (yr, (eval (.forward x)).2))
      hl hfr hct hblks hcm
      (spongeUpdateCapTree st.capTree (yr, (eval (.forward x)).2) (pref ++ [-prevR + x.1]))
      (st.bad || spongeTouchedCapBool st.table (eval (.forward x)).2)
    unfold spongeWeight; simp only [spongeStepFwdOnTree, List.length_cons, pow_succ']
    calc _ = ((Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card (R × C) : ℝ≥0∞)) *
              (Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
              (Fintype.card R : ℝ≥0∞) ^ spongePending pad _ := by ring
      _ = (Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
            ((Fintype.card R : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞) ^ spongePending pad _) := by
          rw [spongeCard_inv_mul_prod]; ring
      _ = _ := by rw [← pow_succ', hp]
  | none =>
    have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc =>
          ((yr, yc), spongeStepFwdDecodeMiss st x (pref ++ [-prevR + x.1]) m j (yr, yc)) := by
      simp [spongeCoupledFwdStep, hl, hct, hdec, hcm]
    rw [hstep]
    refine spongeWeighted_uniformRC_single eval (eval (.forward x)) st _ c g
      (fun h1 h2 => hg _ (hstep ▸ h1) h2 rfl) fun hcons => ?_
    have hfr : ¬spongeTouchedCap st.table (eval (.forward x)).2 := by
      rw [← spongeTouchedCapBool_eq_true_iff]
      have := hcons.1; simp [spongeStepFwdDecodeMiss, hc.1] at this; simp [this]
    have hp := spongePending_cons_fwd_decode_miss hpad hc.2.1 hl hfr hct hblks hcm
      (yr := (eval (.forward x)).1)
      (spongeUpdateCapTree st.capTree (eval (.forward x)) (pref ++ [-prevR + x.1]))
      (st.bad || spongeTouchedCapBool st.table (eval (.forward x)).2)
    unfold spongeWeight; simp only [spongeStepFwdDecodeMiss, List.length_cons, pow_succ', hp]
    rw [← mul_assoc, ← mul_assoc, spongeCard_inv_mul_rc, one_mul]

private theorem spongeWeight_step_nondecode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    (hs : st.bad = false) {x y : R × C} (hl : st.table.lookup x = none)
    (hnodec : ∀ prevR pref m (j : Fin (k + 1)), st.capTree x.2 = some (prevR, pref) →
      pad m ++ List.replicate j.val 0 ≠ pref ++ [-prevR + x.1])
    (ct' : C → Option (R × List R))
    (hb : (st.bad || spongeTouchedCapBool st.table y.2) = false) :
    (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
      spongeWeight pad
        { st with table := (x, y) :: st.table, capTree := ct',
                  bad := st.bad || spongeTouchedCapBool st.table y.2 } = spongeWeight pad st := by
  have hfr : ¬spongeTouchedCap st.table y.2 := by
    rw [← spongeTouchedCapBool_eq_true_iff]; simp [hs] at hb; simp [hb]
  have hp := spongePending_cons_fwd_nondecode hinv hl hfr hnodec ct'
    (st.bad || spongeTouchedCapBool st.table y.2)
  unfold spongeWeight; simp only [List.length_cons, pow_succ', hp]
  rw [← mul_assoc, ← mul_assoc, spongeCard_inv_mul_rc, one_mul]

open Classical in
private theorem spongeFwdStep_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (x : R × C) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ y ∈ (spongeCoupledFwdStep k padInv x st).support,
      spongeConsistent pad eval y.2 → y.1 = eval (.forward x) → g y ≤ c * spongeWeight pad y.2) :
    (∑' y, if y ∈ (spongeCoupledFwdStep k padInv x st).support ∧
        spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward x) then
      spongeCoupledFwdStep k padInv x st y * g y else 0) ≤ c * spongeWeight pad st := by
  cases hl : st.table.lookup x with
  | some y =>
    have hstep : spongeCoupledFwdStep k padInv x st = PMF.pure (y, st) := by
      simp [spongeCoupledFwdStep, hl]
    rw [hstep, tsum_eq_single (y, st)]
    · split_ifs with h
      · rw [PMF.pure_apply_self, one_mul]; exact hg _ (hstep ▸ h.1) h.2.1 h.2.2
      · exact zero_le
    · intro z hz; split_ifs <;> simp [PMF.pure_apply_of_ne _ _ hz]
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype R).bind fun yr =>
          (PMF.uniformOfFintype C).map fun yc =>
            ((yr, yc), spongeStepFwdOffTree st x (yr, yc)) := by
        simp [spongeCoupledFwdStep, hl, hct]
      rw [hstep]
      exact spongeWeighted_uniformRC_single eval (eval (.forward x)) st _ c g
        (fun h1 h2 => hg _ (hstep ▸ h1) h2 rfl) fun hcons =>
        spongeWeight_step_nondecode hc.2.1 hc.1 hl
          (fun _ _ _ _ h => by rw [hct] at h; cases h) st.capTree hcons.1
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      cases hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | none =>
        have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype R).bind fun yr =>
            (PMF.uniformOfFintype C).map fun yc =>
              ((yr, yc), spongeStepFwdOnTree st x (pref ++ [-prevR + x.1]) (yr, yc)) := by
          simp [spongeCoupledFwdStep, hl, hct, hdec]
        rw [hstep]
        exact spongeWeighted_uniformRC_single eval (eval (.forward x)) st _ c g
          (fun h1 h2 => hg _ (hstep ▸ h1) h2 rfl) fun hcons =>
          spongeWeight_step_nondecode hc.2.1 hc.1 hl (fun _ _ m j h1 h2 => by
            rw [hct] at h1; cases h1
            have := (spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mpr h2.symm
            rw [hdec] at this; cases this) _ hcons.1
      | some mj =>
        exact spongeFwdStep_weighted_decode hpad hpadInv eval x st hc prevR pref mj.1 mj.2
          hl hct hdec c g hg

/-! ### Phase 2 weighted consistency -/

open Classical in
private theorem spongePhase2Blocks_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (cur : R × C) (suf : List R)
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (g : SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ x ∈ ((spongePhase2Blocks k padInv cur suf).run st).support,
      spongeConsistent pad eval x.2 → g x.2 ≤ spongeWeight pad x.2) :
    (∑' x : (R × C) × SpongeCoupledState M R C k,
        if x ∈ ((spongePhase2Blocks k padInv cur suf).run st).support ∧
            spongeConsistent pad eval x.2 then
          ((spongePhase2Blocks k padInv cur suf).run st) x * g x.2 else 0) ≤
      spongeWeight pad st := by
  induction suf generalizing cur st with
  | nil =>
    rw [tsum_eq_single (cur, st)]
    · split_ifs with h1
      · simp only [spongePhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
          PMF.pure_apply_self, one_mul]; exact hg _ h1.1 h1.2
      · exact zero_le
    · intro x hx; split_ifs <;> simp [spongePhase2Blocks, PMF.pure_apply_of_ne _ _ hx]
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (spongeBind_tsum_le _ _
      (fun y : (R × C) × SpongeCoupledState M R C k =>
        spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward (cur.1 + b, cur.2)))
      (fun x : (R × C) × SpongeCoupledState M R C k => spongeConsistent pad eval x.2)
      (fun x => g x.2) ?_).trans ?_
    · intro y x hy1 hx2 hxcons
      have hg1 := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy1
      have hg2 := spongePhase2Blocks_grow k padInv y.1 bs y.2 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
        have hxb := hxcons.1; rw [hg2.2.1 hb] at hxb; exact Bool.noConfusion hxb
      have hyeq : y.1 = eval (.forward (cur.1 + b, cur.2)) :=
        (hxcons.2.2.1 _ (hg2.2.2.1 _ hg1.2.2.2.1)).symm
      have hyinv := spongeFwdStep_preserves_goodInv hpad hpadInv (cur.1 + b, cur.2) st
        hc.1 hc.2.1 y.1 y.2 hy1 hybad
      exact ⟨⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hg2.2.2.1 e he),
        fun e he => hxcons.2.2.2 e (hg2.2.2.2.1 e he)⟩, hyeq⟩
    · have hstep := spongeFwdStep_weighted hpad hpadInv eval (cur.1 + b, cur.2) st hc 1
        (fun y => ∑' x : (R × C) × SpongeCoupledState M R C k,
          if x ∈ ((spongePhase2Blocks k padInv y.1 bs).run y.2).support ∧
              spongeConsistent pad eval x.2 then
            ((spongePhase2Blocks k padInv y.1 bs).run y.2) x * g x.2 else 0)
        fun y hy1 hycons _ => by
          rw [one_mul]
          exact ih y.1 y.2 hycons fun x hx2 hxcons =>
            hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons
      rw [one_mul] at hstep
      refine (tsum_le_tsum fun y => ?_).trans hstep
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1 h2
      · exact bot_le
      · exact le_rfl

private theorem spongePhase2All_cons_pending {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {m : M} {ms : List M} {st : SpongeCoupledState M R C k}
    (hs : st.bad = false) (hinv : SpongeGoodInv pad st)
    (hpend : ∀ m' (j : Fin (k + 1)), (st.cacheF.lookup (m', j)).isSome →
      (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0)).isNone → m' ∈ m :: ms)
    {y : (R × C) × SpongeCoupledState M R C k}
    (hy1 : y ∈ ((spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)).run st).support)
    (hybad : y.2.bad = false) :
    ∀ m' (j : Fin (k + 1)), (y.2.cacheF.lookup (m', j)).isSome →
      (spongeWalk y.2.table (0, 0) (pad m' ++ List.replicate j.val 0)).isNone → m' ∈ ms := by
  obtain ⟨hyinv, hypre⟩ := spongePhase2Blocks_preserves_goodInv hpad hpadInv (pref := [])
    (suf := pad m ++ List.replicate k 0) hs hinv rfl hy1 hybad
  have hgrow := spongePhase2Blocks_grow k padInv (0, 0) (pad m ++ List.replicate k 0) st y hy1
  intro m' j hcf hnone
  have hne : m' ≠ m := fun heq => by
    subst heq
    have hpre : pad m' ++ List.replicate j.val 0 <+: [] ++ (pad m' ++ List.replicate k 0) := by
      use List.replicate (k - j.val) 0
      rw [List.nil_append, List.append_assoc, ← List.replicate_add]
      have hj : j.val + (k - j.val) = k := by omega
      rw [hj]
    have := hypre _ hpre; simp [Option.isNone_iff_eq_none] at hnone; simp [hnone] at this
  have hmem : m' ∈ y.2.hQueries := hyinv.pending_in_hQueries m' j hcf hnone
  rw [hgrow.2.2.2.2] at hmem
  have hcf0 : (st.cacheF.lookup (m', j)).isSome := hinv.hQueries_in_cache m' hmem j
  have hn0 : (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0)).isNone := by
    cases hw : spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0) with
    | none => rfl
    | some v => simp [spongeWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup_dom hw] at hnone
  rcases List.mem_cons.mp (hpend m' j hcf0 hn0) with rfl | hrest
  · exact absurd rfl hne
  · exact hrest

open Classical in
private theorem spongePhase2All_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (ms : List M) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st)
    (hpend : ∀ m (j : Fin (k + 1)), (st.cacheF.lookup (m, j)).isSome →
      (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone → m ∈ ms) :
    (∑' x : Unit × SpongeCoupledState M R C k,
        if x ∈ ((spongePhase2All pad k padInv ms).run st).support ∧
            spongeConsistent pad eval x.2 then
          ((spongePhase2All pad k padInv ms).run st) x *
            (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length else 0) ≤
      spongeWeight pad st := by
  induction ms generalizing st with
  | nil =>
    have hp0 : spongePending pad st = 0 := by
      unfold spongePending; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ⟨⟨m', j'⟩, _⟩ hp hnone
      exact List.not_mem_nil (hpend m' j'
        (by simp [(List.lookup_eq_some_iff_mem (List.nodup_iff_pairwise_ne.mpr
          (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp]) hnone)
    rw [tsum_eq_single ((), st)]
    · split_ifs <;> simp [spongePhase2All, spongeWeight, hp0]
    · intro x hx; split_ifs <;> simp [spongePhase2All, PMF.pure_apply_of_ne _ _ hx]
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (spongeBind_tsum_le _ _
      (fun y : (R × C) × SpongeCoupledState M R C k => spongeConsistent pad eval y.2)
      (fun x : Unit × SpongeCoupledState M R C k => spongeConsistent pad eval x.2)
      (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ?_).trans ?_
    · intro y x hy1 hx2 hxcons
      have hmon := spongePhase2All_mono pad k padInv ms y.2 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
        have hxb := hxcons.1; rw [hmon.1 hb] at hxb; exact Bool.noConfusion hxb
      have hyinv := (spongePhase2Blocks_preserves_goodInv hpad hpadInv (pref := [])
        (suf := pad m ++ List.replicate k 0) hc.1 hc.2.1 rfl hy1 hybad).1
      exact ⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
        fun e he => hxcons.2.2.2 e (hmon.2.2.1 e he)⟩
    · refine (tsum_le_tsum fun y => by split_ifs <;> exact le_rfl).trans
        (spongePhase2Blocks_weighted hpad hpadInv eval (0, 0) (pad m ++ List.replicate k 0) st hc
          (fun s => ∑' x : Unit × SpongeCoupledState M R C k,
            if x ∈ ((spongePhase2All pad k padInv ms).run s).support ∧
                spongeConsistent pad eval x.2 then
              ((spongePhase2All pad k padInv ms).run s) x *
                (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length else 0)
          fun y hy1 hycons => ih y.2 hycons
            (spongePhase2All_cons_pending hpad hpadInv hc.1 hc.2.1 hpend hy1 hycons.1))

/-! ### Phase 1 + Phase 2 unified weighted consistency (`spongeCoupled_weighted`) -/

open Classical in
private theorem spongeCoupled_weighted_pure {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (a b : Bool) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) :
    let D : ProbOracleComp (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
      pure a
    (∑' st' : SpongeCoupledState M R C k,
        if (b, st') ∈ (spongeCoupledFrom pad k padInv D st).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv D st (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval D b * spongeWeight pad st := by
  intro D; dsimp only [D]
  unfold spongeCoupledFrom indiffRealFixed
  simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind]
  by_cases hab : b = a
  · subst hab; rw [PMF.pure_apply_self, one_mul]
    set p := (spongePhase2All pad k padInv st.hQueries).run st
    have hmap : (∑' st', if (b, st') ∈ (p.map fun (_, s) => (b, s)).support ∧
          spongeConsistent pad eval st' then
        (p.map fun (_, s) => (b, s)) (b, st') * (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length
        else 0) =
        ∑' x : Unit × SpongeCoupledState M R C k,
          if x ∈ p.support ∧ spongeConsistent pad eval x.2 then
            p x * (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length else 0 := by
      rw [tsum_prod', tsum_eq_single () (fun u hu => absurd (Subsingleton.elim u ()) hu)]
      refine tsum_congr fun st' => ?_
      have hsupp : (b, st') ∈ (p.map fun (_, s) => (b, s)).support ↔ ((), st') ∈ p.support := by
        simp only [PMF.mem_support_map_iff, Prod.mk.injEq, true_and, Prod.exists, exists_eq_right]
        exact ⟨fun ⟨u, hu⟩ => Subsingleton.elim u () ▸ hu, fun h => ⟨(), h⟩⟩
      have happly : (p.map fun (_, s) => (b, s)) (b, st') = p ((), st') := by
        rw [PMF.map_apply, tsum_prod',
          tsum_eq_single () (fun u hu => absurd (Subsingleton.elim u ()) hu), tsum_eq_single st']
        · simp
        · intro s hs; simp [Ne.symm hs]
      rw [happly]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨hsupp.mp h1.1, h1.2⟩ h2
      · exact absurd ⟨hsupp.mpr h2.1, h2.2⟩ h1
      · rfl
    rw [hmap]
    exact spongePhase2All_weighted hpad hpadInv eval st.hQueries st hc hc.2.1.pending_in_hQueries
  · rw [PMF.pure_apply_of_ne _ _ hab, zero_mul]
    refine le_of_eq (tsum_eq_zero_iff.mpr fun st' => ?_)
    split_ifs with h
    · exfalso; have := h.1; simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at this
      obtain ⟨_, _, hba, _⟩ := this; exact hab hba.symm
    · rfl

open Classical in
private theorem spongeCoupled_weighted_push {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (b : Bool) (q : ℕ ⊕ (M ⊕ PermQuery (R × C)))
    (cont : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q →
      ProbOracleComp (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool)
    (st : SpongeCoupledState M R C k) :
    let D : ProbOracleComp (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
      query q >>= cont
    (∑' st' : SpongeCoupledState M R C k,
        if (b, st') ∈ (spongeCoupledFrom pad k padInv D st).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv D st (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      ∑' y, spongePhase1Handler k padInv q st y *
        (∑' st' : SpongeCoupledState M R C k,
          if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont y.1) y.2).support ∧
              spongeConsistent pad eval st' then
            spongeCoupledFrom pad k padInv (cont y.1) y.2 (b, st') *
              (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) := by
  intro D
  have heq : spongeCoupledFrom pad k padInv D st =
      (spongePhase1Handler k padInv q st).bind fun y =>
        spongeCoupledFrom pad k padInv (cont y.1) y.2 := by
    dsimp only [D]; simp [spongeCoupledFrom, PMF.monad_bind_eq_bind, PMF.bind_bind]; rfl
  rw [heq]
  calc _ ≤ ∑' st', ∑' y, spongePhase1Handler k padInv q st y *
            (if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont y.1) y.2).support ∧
                spongeConsistent pad eval st' then
              spongeCoupledFrom pad k padInv (cont y.1) y.2 (b, st') *
                (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) := by
          refine tsum_le_tsum fun st' => ?_
          split_ifs with hst'
          · rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
            refine tsum_le_tsum fun y => ?_
            by_cases hmem : (b, st') ∈ (spongeCoupledFrom pad k padInv (cont y.1) y.2).support
            · rw [ite_eq_left_iff.mpr fun h => absurd ⟨hmem, hst'.2⟩ h, mul_assoc]
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, mul_zero, zero_mul]; exact zero_le
          · exact zero_le
    _ = _ := by rw [tsum_comm]; exact tsum_congr fun y => ENNReal.tsum_mul_left

private theorem spongeStepH_consistent_and_weight {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (m : M) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) :
    let d0 := spongeEval (fun x => eval (.forward x)) pad k m
    spongeConsistent pad eval (spongeStepH st m d0) ∧
      (Fintype.card R : ℝ≥0∞)⁻¹ ^
        (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card *
        spongeWeight pad (spongeStepH st m d0) = spongeWeight pad st := by
  intro d0
  have hagree0 : ∀ j r, st.cacheF.lookup (m, j) = some r → d0 j = r := fun j r hl =>
    by simpa using hc.2.2.2 _ (List.mem_of_lookup_eq_some hl)
  have hd0_supp : d0 ∈ (spongeFillMsg st.cacheF m).support := by
    rw [PMF.mem_support_iff, spongeFillMsg_apply_eq_pow_inv st.cacheF m d0 hagree0]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hinv' := spongePhase1_preserves_goodInv_H (padInv := padInv) m st hc.2.1 d0 _
    (by simp only [spongePhase1Handler, PMF.mem_support_map_iff]; exact ⟨d0, hd0_supp, rfl⟩)
  refine ⟨⟨hc.1, hinv', hc.2.2.1, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨hall, hother, _, _⟩ := spongeInsertMissing_lookup m d0 st.cacheF hagree0
    have hlu := (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv'.cacheF_nodup))).mpr hp
    rcases p with ⟨⟨m', j'⟩, r⟩; dsimp only [spongeStepH] at hlu ⊢
    by_cases hmm : m' = m
    · subst hmm; have h1 := hall j'; rw [hlu] at h1; exact (Option.some.inj h1).symm
    · rw [hother m' j' hmm] at hlu
      exact by simpa using hc.2.2.2 _ (List.mem_of_lookup_eq_some hlu)
  · unfold spongeWeight; rw [spongePending_stepH hc.2.1 m d0, pow_add, spongeStepH]
    have hinvR : (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card R : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)
    set u := (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card
    have hp : (Fintype.card R : ℝ≥0∞)⁻¹ ^ u * (Fintype.card R : ℝ≥0∞) ^ u = 1 := by
      rw [← mul_pow, hinvR, one_pow]
    calc _ = (Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
              (Fintype.card R : ℝ≥0∞) ^ spongePending pad st *
              ((Fintype.card R : ℝ≥0∞)⁻¹ ^ u * (Fintype.card R : ℝ≥0∞) ^ u) := by ring
      _ = _ := by rw [hp, mul_one]

open Classical in
private theorem spongeCoupled_weighted_H {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (b : Bool) (m : M)
    (cont : (Fin (k + 1) → R) →
      IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (ih : ∀ a s', spongeConsistent pad eval s' →
      (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont a) s').support ∧
          spongeConsistent pad eval st' then
        spongeCoupledFrom pad k padInv (cont a) s' (b, st') *
          (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont a) b * spongeWeight pad s') :
    let d0 := spongeEval (fun x => eval (.forward x)) pad k m
    (∑' y, spongePhase1Handler k padInv (.inr (.inl m)) st y *
        (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont y.1) y.2).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv (cont y.1) y.2 (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont d0) b * spongeWeight pad st := by
  intro d0
  have hagree0 : ∀ j r, st.cacheF.lookup (m, j) = some r → d0 j = r := fun j r hl =>
    by simpa using hc.2.2.2 _ (List.mem_of_lookup_eq_some hl)
  have hstep : spongePhase1Handler k padInv (.inr (.inl m)) st =
      (spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d) := rfl
  obtain ⟨hcons', hcancel⟩ := spongeStepH_consistent_and_weight (padInv := padInv) eval m st hc
  rw [hstep, tsum_eq_single (d0, spongeStepH st m d0)]
  · have hmass : ((spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d))
        (d0, spongeStepH st m d0) = (Fintype.card R : ℝ≥0∞)⁻¹ ^
          (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
      rw [PMF.map_apply, tsum_eq_single d0]
      · simp [spongeFillMsg_apply_eq_pow_inv st.cacheF m d0 hagree0]
      · intro d hd; simp [show d0 ≠ d from hd.symm]
    rw [hmass]
    calc _ ≤ (Fintype.card R : ℝ≥0∞)⁻¹ ^ _ *
              (indiffRealFixed (spongeRPConstruction pad k) eval (cont d0) b *
                spongeWeight pad (spongeStepH st m d0)) :=
          mul_le_mul_of_nonneg_left (ih d0 _ hcons') zero_le
      _ = indiffRealFixed (spongeRPConstruction pad k) eval (cont d0) b *
            ((Fintype.card R : ℝ≥0∞)⁻¹ ^ _ * spongeWeight pad (spongeStepH st m d0)) := by ring
      _ = _ := by rw [hcancel]
  · intro y hy
    by_cases hmem : y ∈ ((spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d)).support
    · rw [PMF.mem_support_map_iff] at hmem; obtain ⟨d, hd, rfl⟩ := hmem
      have hdne : d ≠ d0 := fun heq => hy (by subst heq; rfl)
      rw [tsum_eq_zero_iff.mpr fun st' => by
        split_ifs with h'
        · exfalso; apply hdne; funext j
          have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
            have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
            simp only [hl, PMF.mem_support_pure_iff] at h; exact h
          exact (by simpa using h'.2.2.2.2 _ ((spongeCoupled_run_mono pad k padInv _ _ st' b
            h'.1).2.2 _ (List.mem_of_lookup_eq_some ((spongeInsertMissing_lookup m d st.cacheF
            hagree).1 j))) : _ = d j).symm
        · rfl, mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]

open Classical in
private theorem spongeCoupled_weighted_fwd {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (b : Bool) (x : R × C)
    (cont : R × C → IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (ih : ∀ a s', spongeConsistent pad eval s' →
      (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont a) s').support ∧
          spongeConsistent pad eval st' then
        spongeCoupledFrom pad k padInv (cont a) s' (b, st') *
          (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont a) b * spongeWeight pad s') :
    (∑' y, spongePhase1Handler k padInv (.inr (.inr (.forward x))) st y *
        (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont y.1) y.2).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv (cont y.1) y.2 (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont (eval (.forward x))) b *
        spongeWeight pad st := by
  let g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞ := fun y =>
    ∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont y.1) y.2).support ∧
        spongeConsistent pad eval st' then
      spongeCoupledFrom pad k padInv (cont y.1) y.2 (b, st') *
        (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0
  have hle : (∑' y, spongeCoupledFwdStep k padInv x st y * g y) ≤
      ∑' y, if y ∈ (spongeCoupledFwdStep k padInv x st).support ∧
          spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward x) then
        spongeCoupledFwdStep k padInv x st y * g y else 0 := by
    refine tsum_le_tsum fun y => ?_
    split_ifs with h
    · exact le_rfl
    · by_cases hsupp : y ∈ (spongeCoupledFwdStep k padInv x st).support
      · have hz : g y = 0 := tsum_eq_zero_iff.mpr fun st' => by
          split_ifs with h'
          · exfalso; apply h
            have hmon := spongeCoupled_run_mono pad k padInv _ _ st' b h'.1
            have hgr := spongeFwdStep_grow k padInv x st y hsupp
            have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
              have hxb := h'.2.1; rw [hmon.1 hb] at hxb; exact Bool.noConfusion hxb
            have hinv' := spongeFwdStep_preserves_goodInv hpad hpadInv x st hc.1 hc.2.1
              y.1 y.2 hsupp hybad
            exact ⟨hsupp, ⟨hybad, hinv', fun e he => h'.2.2.2.1 e (hmon.2.1 e he),
              fun e he => h'.2.2.2.2 e (hmon.2.2 e he)⟩,
              (h'.2.2.2.1 _ (hmon.2.1 _ hgr.2.2.2.1)).symm⟩
          · rfl
        rw [hz, mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]
  exact hle.trans (spongeFwdStep_weighted hpad hpadInv eval x st hc
    (indiffRealFixed (spongeRPConstruction pad k) eval (cont (eval (.forward x))) b) g
    fun y _ hycons hyeq => hyeq ▸ ih y.1 y.2 hycons)

private theorem spongeStepInv_back {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C)
    (hbij : ∀ x y, eval (.forward x) = y ↔ x = eval (.inverse y))
    {y : R × C} {st : SpongeCoupledState M R C k} (hc : spongeConsistent pad eval st)
    (hi : invLookup st.table y = none)
    {cont : R × C → IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)}
    {b : Bool} {xr : R} {xc : C} {st' : SpongeCoupledState M R C k}
    (hmem : (b, st') ∈ (spongeCoupledFrom pad k padInv (cont (xr, xc))
      (spongeStepInv st (xr, xc) y)).support) (hcons : spongeConsistent pad eval st') :
    spongeConsistent pad eval (spongeStepInv st (xr, xc) y) ∧ (xr, xc) = eval (.inverse y) := by
  have hmon := spongeCoupled_run_mono pad k padInv _ _ st' b hmem
  have hzbad : (spongeStepInv st (xr, xc) y).bad = false := Bool.eq_false_iff.mpr fun hb => by
    have := hcons.1; rw [hmon.1 hb] at this; exact Bool.noConfusion this
  have hfr : ¬spongeTouchedCap st.table xc := by
    rw [← spongeTouchedCapBool_eq_true_iff]; simp [spongeStepInv, hc.1] at hzbad; simp [hzbad]
  have hev : eval (.forward (xr, xc)) = y := hcons.2.2.1 _ (hmon.2.1 _ List.mem_cons_self)
  exact ⟨⟨hzbad, spongeGoodInv_cons_inv hc.2.1 hi hfr _,
    fun e he => hcons.2.2.1 e (hmon.2.1 e he),
    fun e he => hcons.2.2.2 e (hmon.2.2 e he)⟩, (hbij (xr, xc) y).mp hev⟩

open Classical in
private theorem spongeCoupled_weighted_inv_none {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C)
    (hbij : ∀ x y, eval (.forward x) = y ↔ x = eval (.inverse y))
    (b : Bool) (y : R × C) (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (hi : invLookup st.table y = none)
    (cont : R × C → IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (ih : ∀ a s', spongeConsistent pad eval s' →
      (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont a) s').support ∧
          spongeConsistent pad eval st' then
        spongeCoupledFrom pad k padInv (cont a) s' (b, st') *
          (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont a) b * spongeWeight pad s') :
    let step := (PMF.uniformOfFintype R).bind fun xr =>
      (PMF.uniformOfFintype C).map fun xc => ((xr, xc), spongeStepInv st (xr, xc) y)
    (∑' z, step z *
        (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont z.1) z.2).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv (cont z.1) z.2 (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont (eval (.inverse y))) b *
        spongeWeight pad st := by
  intro step
  let g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞ := fun z =>
    ∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont z.1) z.2).support ∧
        spongeConsistent pad eval st' then
      spongeCoupledFrom pad k padInv (cont z.1) z.2 (b, st') *
        (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0
  have hle : (∑' z, step z * g z) ≤
      ∑' z, if z ∈ step.support ∧ spongeConsistent pad eval z.2 ∧ z.1 = eval (.inverse y) then
        step z * g z else 0 := by
    refine tsum_le_tsum fun z => ?_
    split_ifs with h
    · exact le_rfl
    · by_cases hsupp : z ∈ step.support
      · have hz : g z = 0 := tsum_eq_zero_iff.mpr fun st' => by
          split_ifs with h'
          · exfalso; apply h
            have hsupp' := hsupp
            simp only [step, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hsupp'
            obtain ⟨xr, _, xc, _, rfl⟩ := hsupp'
            exact ⟨hsupp, spongeStepInv_back eval hbij hc hi h'.1 h'.2⟩
          · rfl
        rw [hz, mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]
  refine hle.trans (spongeWeighted_uniformRC_single eval (eval (.inverse y)) st
    (fun x => spongeStepInv st x y)
    (indiffRealFixed (spongeRPConstruction pad k) eval (cont (eval (.inverse y))) b) g
    (fun _ hcons => ih (eval (.inverse y)) _ hcons) fun hcons => ?_)
  have hfr : ¬spongeTouchedCap st.table (eval (.inverse y)).2 := by
    rw [← spongeTouchedCapBool_eq_true_iff]
    have := hcons.1; simp [spongeStepInv, hc.1] at this; simp [this]
  have hp := spongePending_cons_inv hc.2.1 (y := y) hfr
    (st.bad || spongeTouchedCapBool st.table (eval (.inverse y)).2)
  unfold spongeWeight; simp only [spongeStepInv, List.length_cons, pow_succ', hp]
  rw [← mul_assoc, ← mul_assoc, spongeCard_inv_mul_rc, one_mul]

open Classical in
private theorem spongeCoupled_weighted_inv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C)
    (hbij : ∀ x y, eval (.forward x) = y ↔ x = eval (.inverse y))
    (b : Bool) (y : R × C)
    (cont : R × C → IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (ih : ∀ a s', spongeConsistent pad eval s' →
      (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont a) s').support ∧
          spongeConsistent pad eval st' then
        spongeCoupledFrom pad k padInv (cont a) s' (b, st') *
          (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont a) b * spongeWeight pad s') :
    (∑' z, spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st z *
        (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont z.1) z.2).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv (cont z.1) z.2 (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont (eval (.inverse y))) b *
        spongeWeight pad st := by
  cases hi : invLookup st.table y with
  | some x =>
    have hxeq : x = eval (.inverse y) :=
      (hbij x y).mp (hc.2.2.1 _ (mem_of_invLookup_eq_some hi))
    have hstep : spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st = PMF.pure (x, st) := by
      simp [spongePhase1Handler, hi]
    rw [hstep, tsum_eq_single (x, st)]
    · rw [PMF.pure_apply_self, one_mul, ← hxeq]; exact ih x st hc
    · intro z hz; rw [PMF.pure_apply_of_ne _ _ hz, zero_mul]
  | none =>
    have hstep : spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st =
        (PMF.uniformOfFintype R).bind fun xr =>
          (PMF.uniformOfFintype C).map fun xc => ((xr, xc), spongeStepInv st (xr, xc) y) := by
      simp [spongePhase1Handler, hi]
    rw [hstep]
    exact spongeCoupled_weighted_inv_none eval hbij b y st hc hi cont ih

open Classical in
private theorem spongeCoupled_weighted_unif {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (b : Bool) (n : ℕ)
    (cont : Fin (n + 1) → IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (ih : ∀ i s', spongeConsistent pad eval s' →
      (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont i) s').support ∧
          spongeConsistent pad eval st' then
        spongeCoupledFrom pad k padInv (cont i) s' (b, st') *
          (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont i) b * spongeWeight pad s') :
    let D1 : ProbOracleComp
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
      query (Sum.inl n) >>= cont
    (∑' y, spongePhase1Handler k padInv (.inl n) st y *
        (∑' st', if (b, st') ∈ (spongeCoupledFrom pad k padInv (cont y.1) y.2).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv (cont y.1) y.2 (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0)) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval D1 b * spongeWeight pad st := by
  intro D1
  have hreal : indiffRealFixed (spongeRPConstruction pad k) eval D1 b =
      ((ProbComp.unifOracle n).bind fun i =>
        indiffRealFixed (spongeRPConstruction pad k) eval (cont i)) b := by
    simp [D1, indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind]
  rw [hreal, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  have hstep : spongePhase1Handler k padInv (.inl n) st =
      (ProbComp.unifOracle n).map (·, st) := by
    simp only [spongePhase1Handler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  rw [hstep, tsum_prod']
  refine tsum_le_tsum fun i => ?_
  rw [tsum_eq_single st]
  · have hm : ((ProbComp.unifOracle n).map (·, st)) (i, st) = ProbComp.unifOracle n i := by
      rw [PMF.map_apply, tsum_eq_single i]; · simp
      · intro j hj; simp [Ne.symm hj]
    rw [hm, mul_assoc]; exact mul_le_mul_of_nonneg_left (ih i st hc) zero_le
  · intro s hs
    have hz : ((ProbComp.unifOracle n).map (·, st)) (i, s) = 0 := by
      rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun j => by simp [hs]
    simp [hz]

private theorem spongeRealFixed_bind_P {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) (eval : PermQuery (R × C) → R × C)
    (p : PermQuery (R × C))
    (cont : R × C → ProbOracleComp
      (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool) (b : Bool) :
    let D1 : ProbOracleComp
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
      query (Sum.inr (Sum.inr p)) >>= cont
    indiffRealFixed (spongeRPConstruction pad k) eval D1 b =
      indiffRealFixed (spongeRPConstruction pad k) eval (cont (eval p)) b := by
  intro D1
  simp [D1, indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind,
    PMF.pure_bind]

open Classical in
private theorem spongeCoupled_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (hinv_ok : (∀ x y, eval (.forward x) = y ↔ x = eval (.inverse y)) ∨
      QueriesSatisfy (fun q : ℕ ⊕ (M ⊕ PermQuery (R × C)) =>
        match q with | .inr (.inr (.inverse _)) => False | _ => True) D)
    (b : Bool) (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st) :
    (∑' st' : SpongeCoupledState M R C k,
        if (b, st') ∈ (spongeCoupledFrom pad k padInv D st).support ∧
            spongeConsistent pad eval st' then
          spongeCoupledFrom pad k padInv D st (b, st') *
            (Fintype.card (R × C) : ℝ≥0∞) ^ st'.table.length else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval D b * spongeWeight pad st := by
  induction D using OracleComp.induction generalizing st with
  | pure a => exact spongeCoupled_weighted_pure hpad hpadInv eval a b st hc
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    have hih (a) (s') (hcs : spongeConsistent pad eval s') := ih a
      (hinv_ok.imp id fun h => (QueriesSatisfy.liftBind_iff.mp h).2 a) s' hcs
    refine (spongeCoupled_weighted_push eval b q cont st).trans ?_
    rcases q with n | (m | (x | y))
    · exact spongeCoupled_weighted_unif eval b n cont st hc hih
    · let D1 : ProbOracleComp
          (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
        query (Sum.inr (Sum.inl m)) >>= cont
      have hreal : indiffRealFixed (spongeRPConstruction pad k) eval D1 b =
          indiffRealFixed (spongeRPConstruction pad k) eval
            (cont (spongeEval (fun x => eval (.forward x)) pad k m)) b := by
        simp [D1, indiffRealFixed, interpret_bind, interpret_query,
          interpret_spongeRPConstruction_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
      change _ ≤ indiffRealFixed (spongeRPConstruction pad k) eval D1 b * _
      rw [hreal]; exact spongeCoupled_weighted_H eval b m cont st hc hih
    · rw [spongeRealFixed_bind_P pad k eval (.forward x) cont b]
      exact spongeCoupled_weighted_fwd hpad hpadInv eval b x cont st hc hih
    · rcases hinv_ok with hbij | hnoinv
      · rw [spongeRealFixed_bind_P pad k eval (.inverse y) cont b]
        exact spongeCoupled_weighted_inv eval hbij b y cont st hc hih
      · exact absurd (QueriesSatisfy.liftBind_iff.mp hnoinv).1 False.elim

end SpongeWeighted

/-! ### Sponge RF and Sponge RP Indifferentiability -/

/-- Random-transformation sponge indifferentiability upper bound (unregistered step after
[BertoniDaemenPeetersVanAssche2008]): the sponge construction over a random transformation
`f : R × C → R × C` with any non-empty injective last-nonzero padding `pad` (not required to be
prefix-free) is indifferentiable from a random oracle via `simSpongeRF`, with advantage at most
`Q² / |C|` for primitive-call budget `Q`. -/
theorem spongeRF_indifferentiable {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRFCost pad k) Q) :
    indiffAdvantage (spongeRFConstruction pad k) (indiffEagerUniformFunc (R × C) (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C := by
  unfold indiffAdvantage
  rw [indiffEagerUniformFunc, indiffRealGame_eagerOracle,
    indiffIdealGame_simSpongeRF_eq_simSpongeRP_liftRF]
  let evalF : (R × C → R × C) → PermQuery (R × C) → R × C := fun f q =>
    match q with | .forward x => f x | .inverse _ => (0, 0)
  have hdom (b : Bool) :
      (spongeCoupledRun pad k padInv (spongeLiftRF D)).toOuterMeasure
          {x | x.1 = b ∧ ¬(x.2.bad = true)} ≤
        ((PMF.uniformOfFintype (R × C → R × C)).bind
          (fun f => indiffRealFixed (spongeRFConstruction pad k) f D)) b := by
    refine indiff_toOuterMeasure_good_le_of_weighted
      (PMF.uniformOfFintype (R × C → R × C))
      (fun f => indiffRealFixed (spongeRFConstruction pad k) f D)
      (spongeCoupledRun pad k padInv (spongeLiftRF D)) (fun s => s.bad = true)
      (fun f s => ∀ p ∈ s.table, f p.1 = p.2)
      (fun s => (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length) ?_ ?_ b
    · intro b' s hsupp hgood
      have hinv := (spongeCoupledRun_good_inv_and_done hpad hpadInv (spongeLiftRF D) hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      exact indiff_one_le_card_pow_mul_extFuncs s.table hinv.table_nodup_dom
    · intro f b'
      have hc0 : spongeConsistent pad (evalF f) (spongeCoupledInit (k := k)) :=
        ⟨rfl, spongeGoodInv_init pad hpad, fun _ h => by simp [spongeCoupledInit] at h,
          fun _ h => by simp [spongeCoupledInit] at h⟩
      have hw := spongeCoupled_weighted hpad hpadInv (evalF f) (spongeLiftRF D)
        (Or.inr (spongeLiftRF_no_inverse D)) b' spongeCoupledInit hc0
      rw [indiffRealFixed_spongeLiftRF pad k f (evalF f) (fun _ => rfl) D] at hw
      have hw0 : spongeWeight pad (spongeCoupledInit (M := M) (R := R) (C := C) (k := k)) = 1 := by
        simp [spongeWeight, spongeCoupledInit, spongePending]
      rw [hw0, mul_one] at hw
      refine (tsum_le_tsum fun s => ?_).trans hw
      split_ifs with h1 h2
      · exact le_rfl
      · by_cases hsupp : (b', s) ∈ (spongeCoupledRun pad k padInv (spongeLiftRF D)).support
        · exact absurd ⟨hsupp, (spongeCoupledRun_good_inv_and_done hpad hpadInv (spongeLiftRF D)
            hsupp (Bool.eq_false_iff.mpr h1.1)).2 (evalF f) h1.2⟩ h2
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]
      · exact zero_le
      · exact le_rfl
  have hdiff := indiff_abs_sub_le_of_good_le _ _ (spongeCoupledRun pad k padInv (spongeLiftRF D))
    (fun s => s.bad = true) (spongeCoupledRun_map_fst pad k padInv (spongeLiftRF D)) hdom
  have hbad := spongeCoupledRun_bad_le pad k padInv (costBounded_spongeLiftRF hQ)
  have htop : ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  refine hdiff.trans ?_
  simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv] using
    ENNReal.toReal_mono htop hbad

private theorem spongeRP_indifferentiable_sharp {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    indiffAdvantage (spongeRPConstruction pad k) (indiffEagerUniformPerm (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C := by
  unfold indiffAdvantage
  rw [indiffEagerUniformPerm, indiffRealGame_eagerOracle]
  have hdom (b : Bool) :
      (spongeCoupledRun pad k padInv D).toOuterMeasure {x | x.1 = b ∧ ¬(x.2.bad = true)} ≤
        ((PMF.uniformOfFintype (Equiv.Perm (R × C))).bind
          (fun π => indiffRealFixed (spongeRPConstruction pad k) (evalPerm π) D)) b := by
    refine indiff_toOuterMeasure_good_le_of_weighted
      (PMF.uniformOfFintype (Equiv.Perm (R × C)))
      (fun π => indiffRealFixed (spongeRPConstruction pad k) (evalPerm π) D)
      (spongeCoupledRun pad k padInv D) (fun s => s.bad = true)
      (fun π s => RandomPermutation.AgreesWith s.table π)
      (fun s => (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length) ?_ ?_ b
    · intro b' s hsupp hgood
      have hinv := (spongeCoupledRun_good_inv_and_done hpad hpadInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      exact indiff_one_le_card_pow_mul_extPerms s.table hinv.table_nodup_dom hinv.table_nodup_rng
    · intro π b'
      have hc0 : spongeConsistent pad (evalPerm π) (spongeCoupledInit (k := k)) :=
        ⟨rfl, spongeGoodInv_init pad hpad, fun _ h => by simp [spongeCoupledInit] at h,
          fun _ h => by simp [spongeCoupledInit] at h⟩
      have hbij : ∀ x y, evalPerm π (.forward x) = y ↔ x = evalPerm π (.inverse y) :=
        fun x y => π.eq_symm_apply.symm
      have hw := spongeCoupled_weighted hpad hpadInv (evalPerm π) D (Or.inl hbij) b'
        spongeCoupledInit hc0
      have hw0 : spongeWeight pad (spongeCoupledInit (M := M) (R := R) (C := C) (k := k)) = 1 := by
        simp [spongeWeight, spongeCoupledInit, spongePending]
      rw [hw0, mul_one] at hw
      refine (tsum_le_tsum fun s => ?_).trans hw
      split_ifs with h1 h2
      · exact le_rfl
      · by_cases hsupp : (b', s) ∈ (spongeCoupledRun pad k padInv D).support
        · exact absurd ⟨hsupp, (spongeCoupledRun_good_inv_and_done hpad hpadInv D hsupp
            (Bool.eq_false_iff.mpr h1.1)).2 (evalPerm π) h1.2⟩ h2
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]
      · exact zero_le
      · exact le_rfl
  have hdiff := indiff_abs_sub_le_of_good_le _ _ (spongeCoupledRun pad k padInv D)
    (fun s => s.bad = true) (spongeCoupledRun_map_fst pad k padInv D) hdom
  have hbad := spongeCoupledRun_bad_le pad k padInv hQ
  have htop : ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  refine hdiff.trans ?_
  simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv] using
    ENNReal.toReal_mono htop hbad

/-- Random-permutation sponge indifferentiability upper bound (unregistered step after
[BertoniDaemenPeetersVanAssche2008]): the sponge construction over an invertible random permutation
`(P, P⁻¹)` on `R × C` with any non-empty injective last-nonzero padding `pad` is indifferentiable
from a random oracle via `simSpongeRP`, with advantage at most `Q² / |C| + Q (Q - 1) / (2 |R| |C|)`
for total query budget `Q`. -/
theorem spongeRP_indifferentiable {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    indiffAdvantage (spongeRPConstruction pad k) (indiffEagerUniformPerm (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C +
        (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C) := by
  have hsharp := spongeRP_indifferentiable_sharp pad hpad k padInv hpadInv D Q hQ
  have hnonneg : (0 : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C) := by
    refine div_nonneg ?_ (by positivity)
    cases Q with
    | zero => simp
    | succ q =>
      have h1 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have h2 : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by push_cast; ring
      rw [h2]; positivity
  linarith

/-! ### Instantiation with `pad10star` (non-prefix-free standard sponge padding) -/

/-- Random-transformation sponge indifferentiability upper bound instantiated with
`Cslib.BitString.pad10star` (unregistered step after [BertoniDaemenPeetersVanAssche2008]): the
standard sponge over a random transformation on `BitString r × BitString c` with `r > 0` has
indifferentiability advantage at most `Q² / 2^c`. -/
theorem spongeRF_pad10star_indifferentiable {r c : ℕ} (hr : 0 < r) (k : ℕ)
    (D : IndiffDistinguisher (List Bool) (Fin (k + 1) → BitString r)
      (BitString r × BitString c) (BitString r × BitString c)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRFCost (spongePad10Star r) k) Q) :
    indiffAdvantage (spongeRFConstruction (spongePad10Star r) k)
      (indiffEagerUniformFunc (BitString r × BitString c) (BitString r × BitString c))
      (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r))
      (simSpongeRF k (spongeUnpad10Star r)) D ≤
      (Q : ℝ) ^ 2 / Fintype.card (BitString c) :=
  spongeRF_indifferentiable (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) D Q hQ

/-- Random-permutation sponge indifferentiability upper bound instantiated with
`Cslib.BitString.pad10star` (unregistered step after [BertoniDaemenPeetersVanAssche2008]): the
standard sponge over an invertible random permutation `(P, P⁻¹)` on `BitString r × BitString c`
with `r > 0` has indifferentiability advantage at most
`Q² / 2^c + Q (Q - 1) / (2 · 2^r · 2^c)`. -/
theorem spongeRP_pad10star_indifferentiable {r c : ℕ} (hr : 0 < r) (k : ℕ)
    (D : IndiffDistinguisher (List Bool) (Fin (k + 1) → BitString r)
      (PermQuery (BitString r × BitString c)) (BitString r × BitString c)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost (spongePad10Star r) k) Q) :
    indiffAdvantage (spongeRPConstruction (spongePad10Star r) k)
      (indiffEagerUniformPerm (BitString r × BitString c))
      (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r))
      (simSpongeRP k (spongeUnpad10Star r)) D ≤
      (Q : ℝ) ^ 2 / Fintype.card (BitString c) +
        (Q : ℝ) * ((Q : ℝ) - 1) /
          (2 * Fintype.card (BitString r) * Fintype.card (BitString c)) :=
  spongeRP_indifferentiable (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) D Q hQ

end Cslib.Crypto
