/-
Copyright (c) 2024 James Sundstrom. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James Sundstrom, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Annuli in pseudo(e)metric spaces

This module defines annuli and exterior sets in pseudo(e)metric spaces by pulling back real or
`ℝ≥0∞` intervals along `dist · x` and `edist · x`, respectively. In the Hadamard factorization
pipeline (`HadamardFactorization`), `annulusIcc` and `annulusIcc_eq` supply compact annuli separated
from a center `z₀` for bounding canonical-product quotients `divisorCanonicalProduct / (z - z₀) ^ k`
(`bddAbove_norm_divisorCanonicalProduct_div_pow_annulus`).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Topology.MetricSpace.Annulus`). The countable union lemmas are
generalized from `ℕ` to any archimedean linear successor order with `⊥`, and the extended-metric
definitions expose `@[simp]` membership lemmas matching the metric annulus family.

## Main definitions

* `Cslib.ForMathlib.Metric.annulusIoo`, `annulusIoc`, `annulusIco`, `annulusIcc`, `annulusIoi`,
  `annulusIci`: annuli and exteriors `{y | dist y x ∈ I}` in a `PseudoMetricSpace`.
* `Cslib.ForMathlib.Metric.eannulusIoo`, `eannulusIoc`, `eannulusIco`, `eannulusIcc`,
  `eannulusIoi`, `eannulusIci`: extended-metric annuli and exteriors `{y | edist y x ∈ I}` in a
  `PseudoEMetricSpace`.

## Main results

* `Cslib.ForMathlib.Metric.annulusIoo_eq` (with `annulusIoc_eq`, `annulusIco_eq`, `annulusIcc_eq`,
  `annulusIoi_eq`, `annulusIci_eq`): intersections and complements of `Metric.ball` and
  `Metric.closedBall`.
* `Cslib.ForMathlib.Metric.annulusIoo_mono` (with the remaining bounded annulus and extended-metric
  monotonicity companions): monotonicity in the inner and outer radii.
* `Cslib.ForMathlib.Metric.annulusIoc_union_annulusIoo` (and the remaining adjacent-interval union
  identities): splitting and gluing adjacent annuli and exteriors.
* `Cslib.ForMathlib.Metric.iUnion_annulusIco_eq_annulusIci`,
  `Cslib.ForMathlib.Metric.iUnion_annulusIoc_eq_annulusIoi`: exhaustive unions over unbounded
  sequences indexed by an archimedean linear successor order with `⊥`.
* `Cslib.ForMathlib.Metric.pairwise_disjoint_on_annulusIco_succ` (with the remaining successor
  disjointness companions): pairwise disjointness along monotone radius families.
* `Cslib.ForMathlib.Metric.eannulusIoo_ofReal` (with `eannulusIoc_ofReal`, `eannulusIco_ofReal`,
  `eannulusIcc_ofReal`, `eannulusIoi_ofReal`, `eannulusIci_ofReal`): `ENNReal.ofReal` bridge
  identities between extended-metric and metric annuli.
-/

public section

open Metric Set
open scoped ENNReal Function

namespace Cslib.ForMathlib.Metric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Annuli defined using `dist` -/

/-- The open annulus `{y | dist y x ∈ Set.Ioo r R}` in a pseudo metric space. -/
def annulusIoo (x : X) (r R : ℝ) : Set X := (dist · x) ⁻¹' Ioo r R

/-- The half-open annulus `{y | dist y x ∈ Set.Ioc r R}` in a pseudo metric space. -/
def annulusIoc (x : X) (r R : ℝ) : Set X := (dist · x) ⁻¹' Ioc r R

/-- The half-open annulus `{y | dist y x ∈ Set.Ico r R}` in a pseudo metric space. -/
def annulusIco (x : X) (r R : ℝ) : Set X := (dist · x) ⁻¹' Ico r R

/-- The closed annulus `{y | dist y x ∈ Set.Icc r R}` in a pseudo metric space. -/
def annulusIcc (x : X) (r R : ℝ) : Set X := (dist · x) ⁻¹' Icc r R

/-- The open exterior `{y | dist y x ∈ Set.Ioi r}` (complement of `Metric.closedBall x r`). -/
def annulusIoi (x : X) (r : ℝ) : Set X := (dist · x) ⁻¹' Ioi r

/-- The closed exterior `{y | dist y x ∈ Set.Ici r}` (complement of `Metric.ball x r`). -/
def annulusIci (x : X) (r : ℝ) : Set X := (dist · x) ⁻¹' Ici r

variable {x y : X} {r r' R r₁ R₁ r₂ R₂ : ℝ}

/-- Membership characterization for `annulusIoo`. -/
@[simp] theorem mem_annulusIoo : y ∈ annulusIoo x r R ↔ r < dist y x ∧ dist y x < R := Iff.rfl

/-- Membership characterization for `annulusIoc`. -/
@[simp] theorem mem_annulusIoc : y ∈ annulusIoc x r R ↔ r < dist y x ∧ dist y x ≤ R := Iff.rfl

/-- Membership characterization for `annulusIco`. -/
@[simp] theorem mem_annulusIco : y ∈ annulusIco x r R ↔ r ≤ dist y x ∧ dist y x < R := Iff.rfl

/-- Membership characterization for `annulusIcc`. -/
@[simp] theorem mem_annulusIcc : y ∈ annulusIcc x r R ↔ r ≤ dist y x ∧ dist y x ≤ R := Iff.rfl

/-- Membership characterization for `annulusIoi`. -/
@[simp] theorem mem_annulusIoi : y ∈ annulusIoi x r ↔ r < dist y x := Iff.rfl

/-- Membership characterization for `annulusIci`. -/
@[simp] theorem mem_annulusIci : y ∈ annulusIci x r ↔ r ≤ dist y x := Iff.rfl

/-- Write `annulusIoo x r R` as `ball x R ∩ (closedBall x r)ᶜ`. -/
theorem annulusIoo_eq : annulusIoo x r R = ball x R ∩ (closedBall x r)ᶜ := by
  ext z
  simp [and_comm]

/-- Write `annulusIoc x r R` as `closedBall x R ∩ (closedBall x r)ᶜ`. -/
theorem annulusIoc_eq : annulusIoc x r R = closedBall x R ∩ (closedBall x r)ᶜ := by
  ext z
  simp [and_comm]

/-- Write `annulusIco x r R` as `ball x R ∩ (ball x r)ᶜ`. -/
theorem annulusIco_eq : annulusIco x r R = ball x R ∩ (ball x r)ᶜ := by
  ext z
  simp [and_comm]

/-- Write `annulusIcc x r R` as `closedBall x R ∩ (ball x r)ᶜ`. -/
theorem annulusIcc_eq : annulusIcc x r R = closedBall x R ∩ (ball x r)ᶜ := by
  ext z
  simp [and_comm]

/-- Write `annulusIoi x r` as `(closedBall x r)ᶜ`. -/
theorem annulusIoi_eq : annulusIoi x r = (closedBall x r)ᶜ := by
  ext z
  simp

/-- Write `annulusIci x r` as `(ball x r)ᶜ`. -/
theorem annulusIci_eq : annulusIci x r = (ball x r)ᶜ := by
  ext z
  simp

/-- `annulusIoo x r R` is empty when `R ≤ r`. -/
@[simp] theorem annulusIoo_eq_empty (h : R ≤ r) : annulusIoo x r R = ∅ := by
  simp [annulusIoo, Ioo_eq_empty_of_le h]

/-- `annulusIoc x r R` is empty when `R ≤ r`. -/
@[simp] theorem annulusIoc_eq_empty (h : R ≤ r) : annulusIoc x r R = ∅ := by
  simp [annulusIoc, Ioc_eq_empty_of_le h]

/-- `annulusIco x r R` is empty when `R ≤ r`. -/
@[simp] theorem annulusIco_eq_empty (h : R ≤ r) : annulusIco x r R = ∅ := by
  simp [annulusIco, Ico_eq_empty_of_le h]

/-- `annulusIcc x r R` is empty when `R < r`. -/
@[simp] theorem annulusIcc_eq_empty (h : R < r) : annulusIcc x r R = ∅ := by
  simp [annulusIcc, Icc_eq_empty_of_lt h]

/-- `annulusIoo` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem annulusIoo_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    annulusIoo x r₁ R₁ ⊆ annulusIoo x r₂ R₂ :=
  fun _ hy => ⟨hr.trans_lt hy.1, hy.2.trans_le hR⟩

/-- `annulusIoc` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem annulusIoc_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    annulusIoc x r₁ R₁ ⊆ annulusIoc x r₂ R₂ :=
  fun _ hy => ⟨hr.trans_lt hy.1, hy.2.trans hR⟩

/-- `annulusIco` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem annulusIco_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    annulusIco x r₁ R₁ ⊆ annulusIco x r₂ R₂ :=
  fun _ hy => ⟨hr.trans hy.1, hy.2.trans_le hR⟩

/-- `annulusIcc` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem annulusIcc_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    annulusIcc x r₁ R₁ ⊆ annulusIcc x r₂ R₂ :=
  fun _ hy => ⟨hr.trans hy.1, hy.2.trans hR⟩

/-- `annulusIoo x r R` is contained in `ball x R`. -/
theorem annulusIoo_subset_ball : annulusIoo x r R ⊆ ball x R :=
  fun _ hy => mem_ball.2 hy.2

/-- `annulusIoc x r R` is contained in `closedBall x R`. -/
theorem annulusIoc_subset_closedBall : annulusIoc x r R ⊆ closedBall x R :=
  fun _ hy => mem_closedBall.2 hy.2

/-- `annulusIco x r R` is contained in `ball x R`. -/
theorem annulusIco_subset_ball : annulusIco x r R ⊆ ball x R :=
  fun _ hy => mem_ball.2 hy.2

/-- `annulusIcc x r R` is contained in `closedBall x R`. -/
theorem annulusIcc_subset_closedBall : annulusIcc x r R ⊆ closedBall x R :=
  fun _ hy => mem_closedBall.2 hy.2

/-- Union of adjacent `Ioc` and `Ioo` annuli. -/
@[simp] theorem annulusIoc_union_annulusIoo (h₁ : r ≤ r') (h₂ : r' < R) :
    annulusIoc x r r' ∪ annulusIoo x r' R = annulusIoo x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ioc_union_Ioo_eq_Ioo h₁ h₂)

/-- Union of adjacent `Ioc` annuli. -/
@[simp] theorem annulusIoc_union_annulusIoc (h₁ : r ≤ r') (h₂ : r' ≤ R) :
    annulusIoc x r r' ∪ annulusIoc x r' R = annulusIoc x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ioc_union_Ioc_eq_Ioc h₁ h₂)

/-- Union of adjacent `Ioo` and `Ico` annuli. -/
@[simp] theorem annulusIoo_union_annulusIco (h₁ : r < r') (h₂ : r' ≤ R) :
    annulusIoo x r r' ∪ annulusIco x r' R = annulusIoo x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ioo_union_Ico_eq_Ioo h₁ h₂)

/-- Union of adjacent `Ioo` and `Icc` annuli. -/
@[simp] theorem annulusIoo_union_annulusIcc (h₁ : r < r') (h₂ : r' ≤ R) :
    annulusIoo x r r' ∪ annulusIcc x r' R = annulusIoc x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ioo_union_Icc_eq_Ioc h₁ h₂)

/-- Union of adjacent `Icc` and `Ioo` annuli. -/
@[simp] theorem annulusIcc_union_annulusIoo (h₁ : r ≤ r') (h₂ : r' < R) :
    annulusIcc x r r' ∪ annulusIoo x r' R = annulusIco x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Icc_union_Ioo_eq_Ico h₁ h₂)

/-- Union of adjacent `Icc` and `Ioc` annuli. -/
@[simp] theorem annulusIcc_union_annulusIoc (h₁ : r ≤ r') (h₂ : r' ≤ R) :
    annulusIcc x r r' ∪ annulusIoc x r' R = annulusIcc x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Icc_union_Ioc_eq_Icc h₁ h₂)

/-- Union of adjacent `Ico` annuli. -/
@[simp] theorem annulusIco_union_annulusIco (h₁ : r ≤ r') (h₂ : r' ≤ R) :
    annulusIco x r r' ∪ annulusIco x r' R = annulusIco x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ico_union_Ico_eq_Ico h₁ h₂)

/-- Union of adjacent `Ico` and `Icc` annuli. -/
@[simp] theorem annulusIco_union_annulusIcc (h₁ : r ≤ r') (h₂ : r' ≤ R) :
    annulusIco x r r' ∪ annulusIcc x r' R = annulusIcc x r R :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ico_union_Icc_eq_Icc h₁ h₂)

/-- Union of an `Ioc` annulus with the matching `Ioi` exterior. -/
@[simp] theorem annulusIoc_union_annulusIoi (h : r ≤ R) :
    annulusIoc x r R ∪ annulusIoi x R = annulusIoi x r :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ioc_union_Ioi_eq_Ioi h)

/-- Union of an `Ioo` annulus with the matching `Ici` exterior. -/
@[simp] theorem annulusIoo_union_annulusIci (h : r < R) :
    annulusIoo x r R ∪ annulusIci x R = annulusIoi x r :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ioo_union_Ici_eq_Ioi h)

/-- Union of an `Icc` annulus with the matching `Ioi` exterior. -/
@[simp] theorem annulusIcc_union_annulusIoi (h : r ≤ R) :
    annulusIcc x r R ∪ annulusIoi x R = annulusIci x r :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Icc_union_Ioi_eq_Ici h)

/-- Union of an `Ico` annulus with the matching `Ici` exterior. -/
@[simp] theorem annulusIco_union_annulusIci (h : r ≤ R) :
    annulusIco x r R ∪ annulusIci x R = annulusIci x r :=
  (preimage_union ..).symm.trans <| congrArg ((dist · x) ⁻¹' ·) (Ico_union_Ici_eq_Ici h)

/-! ### Indexed unions and pairwise disjointness over successor orders -/

variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]

/-- Exhaustive union of `annulusIco` shells along an unbounded radius sequence. -/
theorem iUnion_annulusIco_eq_annulusIci [OrderBot ι] [IsSuccArchimedean ι] {f : ι → ℝ}
    (hf : ∀ i, f ⊥ ≤ f i) (h2f : ¬BddAbove (range f)) :
    (⋃ i : ι, annulusIco x (f i) (f (Order.succ i))) = annulusIci x (f ⊥) :=
  (preimage_iUnion ..).symm.trans <|
    congrArg ((dist · x) ⁻¹' ·) (iUnion_Ico_map_succ_eq_Ici hf h2f)

/-- Exhaustive union of `annulusIoc` shells along an unbounded radius sequence. -/
theorem iUnion_annulusIoc_eq_annulusIoi [OrderBot ι] [IsSuccArchimedean ι] {f : ι → ℝ}
    (hf : ∀ i, f ⊥ ≤ f i) (h2f : ¬BddAbove (range f)) :
    (⋃ i : ι, annulusIoc x (f i) (f (Order.succ i))) = annulusIoi x (f ⊥) :=
  (preimage_iUnion ..).symm.trans <|
    congrArg ((dist · x) ⁻¹' ·) (iUnion_Ioc_map_succ_eq_Ioi hf h2f)

/-- Successive `annulusIco` shells of a monotone radius family are pairwise disjoint. -/
theorem pairwise_disjoint_on_annulusIco_succ {f : ι → ℝ} (hf : Monotone f) :
    Pairwise (Disjoint on fun i : ι => annulusIco x (f i) (f (Order.succ i))) :=
  fun _ _ hij => (hf.pairwise_disjoint_on_Ico_succ hij).preimage (dist · x)

/-- Successive `annulusIoc` shells of a monotone radius family are pairwise disjoint. -/
theorem pairwise_disjoint_on_annulusIoc_succ {f : ι → ℝ} (hf : Monotone f) :
    Pairwise (Disjoint on fun i : ι => annulusIoc x (f i) (f (Order.succ i))) :=
  fun _ _ hij => (hf.pairwise_disjoint_on_Ioc_succ hij).preimage (dist · x)

/-- Successive `annulusIoo` shells of a monotone radius family are pairwise disjoint. -/
theorem pairwise_disjoint_on_annulusIoo_succ {f : ι → ℝ} (hf : Monotone f) :
    Pairwise (Disjoint on fun i : ι => annulusIoo x (f i) (f (Order.succ i))) :=
  fun _ _ hij => (hf.pairwise_disjoint_on_Ioo_succ hij).preimage (dist · x)

end PseudoMetric

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-! ### Annuli defined using `edist` -/

/-- The open annulus `{y | edist y x ∈ Set.Ioo r R}` in a pseudo emetric space. -/
def eannulusIoo (x : X) (r R : ℝ≥0∞) : Set X := (edist · x) ⁻¹' Ioo r R

/-- The half-open annulus `{y | edist y x ∈ Set.Ioc r R}` in a pseudo emetric space. -/
def eannulusIoc (x : X) (r R : ℝ≥0∞) : Set X := (edist · x) ⁻¹' Ioc r R

/-- The half-open annulus `{y | edist y x ∈ Set.Ico r R}` in a pseudo emetric space. -/
def eannulusIco (x : X) (r R : ℝ≥0∞) : Set X := (edist · x) ⁻¹' Ico r R

/-- The closed annulus `{y | edist y x ∈ Set.Icc r R}` in a pseudo emetric space. -/
def eannulusIcc (x : X) (r R : ℝ≥0∞) : Set X := (edist · x) ⁻¹' Icc r R

/-- The open exterior `{y | edist y x ∈ Set.Ioi r}` in a pseudo emetric space. -/
def eannulusIoi (x : X) (r : ℝ≥0∞) : Set X := (edist · x) ⁻¹' Ioi r

/-- The closed exterior `{y | edist y x ∈ Set.Ici r}` in a pseudo emetric space. -/
def eannulusIci (x : X) (r : ℝ≥0∞) : Set X := (edist · x) ⁻¹' Ici r

variable {x y : X} {r R r₁ R₁ r₂ R₂ : ℝ≥0∞}

/-- Membership characterization for `eannulusIoo`. -/
@[simp] theorem mem_eannulusIoo : y ∈ eannulusIoo x r R ↔ r < edist y x ∧ edist y x < R := Iff.rfl

/-- Membership characterization for `eannulusIoc`. -/
@[simp] theorem mem_eannulusIoc : y ∈ eannulusIoc x r R ↔ r < edist y x ∧ edist y x ≤ R := Iff.rfl

/-- Membership characterization for `eannulusIco`. -/
@[simp] theorem mem_eannulusIco : y ∈ eannulusIco x r R ↔ r ≤ edist y x ∧ edist y x < R := Iff.rfl

/-- Membership characterization for `eannulusIcc`. -/
@[simp] theorem mem_eannulusIcc : y ∈ eannulusIcc x r R ↔ r ≤ edist y x ∧ edist y x ≤ R := Iff.rfl

/-- Membership characterization for `eannulusIoi`. -/
@[simp] theorem mem_eannulusIoi : y ∈ eannulusIoi x r ↔ r < edist y x := Iff.rfl

/-- Membership characterization for `eannulusIci`. -/
@[simp] theorem mem_eannulusIci : y ∈ eannulusIci x r ↔ r ≤ edist y x := Iff.rfl

/-- `eannulusIoo x r R` is empty when `R ≤ r`. -/
@[simp] theorem eannulusIoo_eq_empty (h : R ≤ r) : eannulusIoo x r R = ∅ := by
  simp [eannulusIoo, Ioo_eq_empty_of_le h]

/-- `eannulusIoc x r R` is empty when `R ≤ r`. -/
@[simp] theorem eannulusIoc_eq_empty (h : R ≤ r) : eannulusIoc x r R = ∅ := by
  simp [eannulusIoc, Ioc_eq_empty_of_le h]

/-- `eannulusIco x r R` is empty when `R ≤ r`. -/
@[simp] theorem eannulusIco_eq_empty (h : R ≤ r) : eannulusIco x r R = ∅ := by
  simp [eannulusIco, Ico_eq_empty_of_le h]

/-- `eannulusIcc x r R` is empty when `R < r`. -/
@[simp] theorem eannulusIcc_eq_empty (h : R < r) : eannulusIcc x r R = ∅ := by
  simp [eannulusIcc, Icc_eq_empty_of_lt h]

/-- `eannulusIoo` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem eannulusIoo_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    eannulusIoo x r₁ R₁ ⊆ eannulusIoo x r₂ R₂ :=
  fun _ hy => ⟨hr.trans_lt hy.1, hy.2.trans_le hR⟩

/-- `eannulusIoc` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem eannulusIoc_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    eannulusIoc x r₁ R₁ ⊆ eannulusIoc x r₂ R₂ :=
  fun _ hy => ⟨hr.trans_lt hy.1, hy.2.trans hR⟩

/-- `eannulusIco` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem eannulusIco_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    eannulusIco x r₁ R₁ ⊆ eannulusIco x r₂ R₂ :=
  fun _ hy => ⟨hr.trans hy.1, hy.2.trans_le hR⟩

/-- `eannulusIcc` is antitone in the inner radius and monotone in the outer radius. -/
@[gcongr] theorem eannulusIcc_mono (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    eannulusIcc x r₁ R₁ ⊆ eannulusIcc x r₂ R₂ :=
  fun _ hy => ⟨hr.trans hy.1, hy.2.trans hR⟩

variable {ι : Type*} [LinearOrder ι] [SuccOrder ι]

/-- Successive `eannulusIco` shells of a monotone radius family are pairwise disjoint. -/
theorem pairwise_disjoint_on_eannulusIco_succ {f : ι → ℝ≥0∞} (hf : Monotone f) :
    Pairwise (Disjoint on fun i : ι => eannulusIco x (f i) (f (Order.succ i))) :=
  fun _ _ hij => (hf.pairwise_disjoint_on_Ico_succ hij).preimage (edist · x)

/-- Successive `eannulusIoc` shells of a monotone radius family are pairwise disjoint. -/
theorem pairwise_disjoint_on_eannulusIoc_succ {f : ι → ℝ≥0∞} (hf : Monotone f) :
    Pairwise (Disjoint on fun i : ι => eannulusIoc x (f i) (f (Order.succ i))) :=
  fun _ _ hij => (hf.pairwise_disjoint_on_Ioc_succ hij).preimage (edist · x)

/-- Successive `eannulusIoo` shells of a monotone radius family are pairwise disjoint. -/
theorem pairwise_disjoint_on_eannulusIoo_succ {f : ι → ℝ≥0∞} (hf : Monotone f) :
    Pairwise (Disjoint on fun i : ι => eannulusIoo x (f i) (f (Order.succ i))) :=
  fun _ _ hij => (hf.pairwise_disjoint_on_Ioo_succ hij).preimage (edist · x)

end PseudoEMetric

section OfReal

/-! ### `ENNReal.ofReal` bridge lemmas in a pseudo metric space -/

variable {X : Type*} [PseudoMetricSpace X] {x : X} {r R : ℝ}

/-- Express `eannulusIoo` at `ENNReal.ofReal` radii as `annulusIoo` when `0 ≤ r`. -/
theorem eannulusIoo_ofReal (hr : 0 ≤ r) :
    eannulusIoo x (ENNReal.ofReal r) (ENNReal.ofReal R) = annulusIoo x r R := by
  ext y
  simp [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]

/-- Express `eannulusIoc` at `ENNReal.ofReal` radii as `annulusIoc` when `0 ≤ r`. -/
theorem eannulusIoc_ofReal (hr : 0 ≤ r) :
    eannulusIoc x (ENNReal.ofReal r) (ENNReal.ofReal R) = annulusIoc x r R := by
  ext y
  simp only [mem_eannulusIoc, mem_annulusIoc, edist_dist,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr, ENNReal.ofReal_le_ofReal_iff']
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.resolve_right (not_le.mpr (hr.trans_lt h₁))⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁, Or.inl h₂⟩⟩

/-- Express `eannulusIco` at `ENNReal.ofReal` radii as `annulusIco`. -/
theorem eannulusIco_ofReal :
    eannulusIco x (ENNReal.ofReal r) (ENNReal.ofReal R) = annulusIco x r R := by
  ext y
  simp [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]

/-- Express `eannulusIcc` at `ENNReal.ofReal` radii as `annulusIcc` when `0 < r ∨ 0 ≤ R`. -/
theorem eannulusIcc_ofReal (h : 0 < r ∨ 0 ≤ R) :
    eannulusIcc x (ENNReal.ofReal r) (ENNReal.ofReal R) = annulusIcc x r R := by
  by_cases hR : 0 ≤ R
  · ext y
    simp [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, ENNReal.ofReal_le_ofReal_iff hR]
  · have hr : 0 < r := h.resolve_right hR
    have hRr : R < r := (lt_of_not_ge hR).trans hr
    rw [eannulusIcc_eq_empty ((ENNReal.ofReal_lt_ofReal_iff').2 ⟨hRr, hr⟩),
      annulusIcc_eq_empty hRr]

/-- Express `eannulusIoi` at an `ENNReal.ofReal` radius as `annulusIoi` when `0 ≤ r`. -/
theorem eannulusIoi_ofReal (hr : 0 ≤ r) :
    eannulusIoi x (ENNReal.ofReal r) = annulusIoi x r := by
  ext y
  simp [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr]

/-- Express `eannulusIci` at an `ENNReal.ofReal` radius as `annulusIci`. -/
theorem eannulusIci_ofReal :
    eannulusIci x (ENNReal.ofReal r) = annulusIci x r := by
  ext y
  simp [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

end OfReal

private example : (3 / 2 : ℝ) ∈ annulusIcc (0 : ℝ) 1 2 := by
  simp [Real.dist_eq]
  norm_num

private example : eannulusIco (0 : ℝ) (ENNReal.ofReal (-1)) (ENNReal.ofReal 2) =
    annulusIco (0 : ℝ) (-1) 2 :=
  eannulusIco_ofReal

private example : (0 : ℝ) ∈ eannulusIcc (0 : ℝ) (ENNReal.ofReal (-2)) (ENNReal.ofReal (-1)) := by
  simp

private example : (0 : ℝ) ∉ annulusIcc (0 : ℝ) (-2) (-1) := by
  simp

end Cslib.ForMathlib.Metric
