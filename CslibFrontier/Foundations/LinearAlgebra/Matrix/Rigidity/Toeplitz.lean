/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.LinearCode
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Random
import Mathlib.FieldTheory.Finiteness
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(n)`-bit Toeplitz and Hankel matrix rigidity over finite fields

`Matrix.one_sub_inv_pow_lt_card_sq_div_log_le_rigidity`
(`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Random`) samples all
`n ^ 2` entries of an `n × n` matrix independently (`Ω(n ^ 2)` random field elements). This module
proves unconditional **random / existential** matrix rigidity lower bounds for `n × n` **Toeplitz**
(`Matrix.toeplitz`) and **Hankel** (`Matrix.hankel`) matrices specified by only `2 n - 1` field
elements (`t : Fin (n + n - 1) → K`) over **every** finite field `K`:

1. **Hankel rigidity transfer:**
   * `Matrix.hankel` (`(toeplitz t).submatrix id Fin.rev`) and
     `Matrix.hankel_rigidity_eq_toeplitz`: column reversal preserves `Matrix.rigidity` identically.
2. **Simultaneous random / existential `Ω(n ^ 2 / log_q n)` Toeplitz and Hankel rigidity up to
   `r ≤ ⌊√n⌋ / 2`:**
   * Partitioning `Fin n × Fin n` into `stridedBlockCount n = (n / k) * (n / k ^ 2) * k`
     (`k = 2 * (Nat.sqrt n / 2)`) pairwise cell-disjoint `k × k` strided submatrices whose entries
     within each block read `k ^ 2` distinct Toeplitz diagonals reduces per-block rigidity to
     `Matrix.one_sub_inv_pow_lt_card_sq_div_log_le_rigidity` via a uniform-fiber projection.
   * `Matrix.one_sub_card_sq_mul_inv_pow_lt_card_toeplitz_rigidity`: simultaneous bound across all
     `r ≤ Nat.sqrt n / 2` with failure probability `< n ^ 2 * |K| ^ -((Nat.sqrt n / 2) ^ 2 / 2)`.
   * `Matrix.half_lt_card_toeplitz_rigidity` / `Matrix.half_lt_card_hankel_rigidity` (`144 ≤ n`):
     strictly more than `1 / 2` of all `t : Fin (n + n - 1) → K` satisfy
     `n ^ 2 / (32 * (4 * Nat.log |K| n + 6)) ≤ (toeplitz t).rigidity r` (and identically for
     `hankel t`) simultaneously for every `r ≤ Nat.sqrt n / 2`.
3. **High-rank (`r ≤ n / 8`, `16 ≤ n`) Toeplitz and Hankel rigidity `Ω(n ^ 2 / (r log_q n))`:**
   * `Matrix.toeplitz_transpose`: `(toeplitz t)ᵀ = toeplitz (t ∘ Fin.rev)`.
   * Combining `toeplitz_transpose` with `Matrix.toeplitz_mulVec_surjective` shows that for every
     nonzero `d : Fin n → K`, `t ↦ d ᵥ* toeplitz t` is surjective with exact uniform fiber size
     `|K| ^ (n - 1)`.
   * `Matrix.one_sub_card_mul_inv_pow_lt_card_toeplitz_highRank_rigidity` and
     `Matrix.half_lt_card_toeplitz_highRank_rigidity` (`16 ≤ n`, `r ≤ n / 8`): strictly more than
     `1 / 2` of all `t : Fin (n + n - 1) → K` satisfy
     `(n / (r + 1)) * (n / (4 * (Nat.log |K| n + 2)) + 1) ≤ (toeplitz t).rigidity r` (and
     identically for `hankel t`).

## Baseline and scope

* The strided-block decomposition gives `Ω(n ^ 2 / log_q n)` simultaneously across all
  `r ≤ Nat.sqrt n / 2`.
* Section 3 proves the elementary left-kernel bound `Ω(n ^ 2 / (r log_q n))` for `> 1 / 2` of all
  `O(n)`-bit seeds up to `r ≤ n / 8` via `Matrix.toeplitz_mulVec_surjective`. Note that the
  identity matrix `1 : Matrix (Fin n) (Fin n) K` is itself Toeplitz with deterministic rigidity
  `n - r`, so the `Ω(n ^ 2 / (r log_q n))` bound beats `1` in the `r ≪ n / log_q n` regime (while
  `half_lt_card_toeplitz_highRank_rigidity` shows the bound holds for a strict majority of random
  seeds). This module does not formalize Goldreich and Tal's stronger `Ω(n ^ 3 / (r ^ 2 log_q n))`
  correlated block-counting bound for `r > √n` [GoldreichTal2018].

## Main definitions

* `Matrix.hankel`: the `m × n` Hankel matrix `(toeplitz t).submatrix id Fin.rev` obtained by
  reversing the columns of `Matrix.toeplitz`.
* `Matrix.stridedBlockCount`: count `(n / k) * (n / k ^ 2) * k` (`k = 2 * (Nat.sqrt n / 2)`) of
  pairwise cell-disjoint strided `k × k` submatrices reading distinct Toeplitz diagonals.

## Main results

* `Matrix.hankel_rigidity_eq_toeplitz`
* `Matrix.one_sub_card_sq_mul_inv_pow_lt_card_toeplitz_rigidity`
* `Matrix.half_lt_card_toeplitz_rigidity`, `Matrix.half_lt_card_hankel_rigidity`,
  `Matrix.exists_toeplitz_hankel_simultaneous_rigidity`
* `Matrix.toeplitz_transpose`, `Matrix.card_filter_vecMul_toeplitz_eq`
* `Matrix.one_sub_card_mul_inv_pow_lt_card_toeplitz_highRank_rigidity`
* `Matrix.half_lt_card_toeplitz_highRank_rigidity`,
  `Matrix.half_lt_card_hankel_highRank_rigidity`,
  `Matrix.exists_toeplitz_hankel_highRank_rigidity`

## References

* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [S. V. Lokam, *Complexity lower bounds using linear algebra*][Lokam2009]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Matrix

open Finset
open scoped Matrix

/-! ### Section 1: Hankel matrices and rigidity transfer -/

/-- The `m × n` *Hankel matrix* with anti-diagonals `t`, obtained from `toeplitz t` by reversing
columns: its `(i, j)` entry is `toeplitz t i j.rev`. -/
@[expose] def hankel {m n : ℕ} {α : Type*} (t : Fin (m + n - 1) → α) :
    Matrix (Fin m) (Fin n) α :=
  (toeplitz t).submatrix id Fin.rev

private theorem submatrix_id_rev_rigidity_le {m n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (r : ℕ) :
    (A.submatrix id Fin.rev).rigidity r ≤ A.rigidity r := by
  have h := sum_submatrix_rigidity_le (κ := Unit) A (fun _ => id) (fun _ => Fin.rev)
    (fun _ p₁ p₂ hp => by
      simp only [Prod.mk.injEq, id_eq] at hp
      exact Prod.ext hp.1 (Fin.rev_injective hp.2))
    (fun _ _ hne => absurd (Subsingleton.elim _ _) hne) r
  simpa only [univ_unique, sum_singleton] using h

/-- Reversing columns transforms `toeplitz t` into `hankel t` without changing matrix rigidity. -/
theorem hankel_rigidity_eq_toeplitz {m n : ℕ} {K : Type*} [Field K]
    (t : Fin (m + n - 1) → K) (r : ℕ) :
    (hankel t).rigidity r = (toeplitz t).rigidity r := by
  refine le_antisymm (submatrix_id_rev_rigidity_le (toeplitz t) r) ?_
  have hrev : (hankel t).submatrix id Fin.rev = toeplitz t := by
    ext i j
    simp only [hankel, submatrix_apply, id_eq, Fin.rev_rev]
  simpa only [hrev] using submatrix_id_rev_rigidity_le (hankel t) r

/-! ### Section 2: Strided `k × k` submatrices and simultaneous Toeplitz/Hankel rigidity -/

/-- Row embedding of the `a`-th contiguous `k`-row strip inside `Fin n`. -/
private def stridedRow (n k : ℕ) (a : Fin (n / k)) (u : Fin k) : Fin n :=
  ⟨a.val * k + u.val, by
    have ha : (a.val + 1) * k ≤ n :=
      (Nat.mul_le_mul_right k a.isLt).trans (Nat.div_mul_le_self n k)
    linarith [u.isLt]⟩

/-- Column embedding of the `(b, c)`-th stride-`k` `k`-column strip inside `Fin n`. -/
private def stridedCol (n k : ℕ) (b : Fin (n / (k * k))) (c v : Fin k) : Fin n :=
  ⟨b.val * (k * k) + c.val + v.val * k, by
    have hb : (b.val + 1) * (k * k) ≤ n :=
      (Nat.mul_le_mul_right (k * k) b.isLt).trans (Nat.div_mul_le_self n (k * k))
    have hv : (v.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k v.isLt
    linarith [c.isLt]⟩

/-- Number of pairwise cell-disjoint strided `k × k` blocks (`k = 2 * (Nat.sqrt n / 2)`). -/
@[expose] def stridedBlockCount (n : ℕ) : ℕ :=
  let k := 2 * (Nat.sqrt n / 2)
  (n / k) * (n / (k * k)) * k

private theorem fin_mul_add_eq {k a₁ a₂ : ℕ} {u₁ u₂ : Fin k}
    (h : a₁ * k + u₁.val = a₂ * k + u₂.val) : a₁ = a₂ ∧ u₁ = u₂ := by
  have hk : 0 < k := Nat.zero_lt_of_lt u₁.isLt
  have hdiv : (u₁.val + k * a₁) / k = (u₂.val + k * a₂) / k := congrArg (· / k) (by linarith)
  rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk,
    Nat.div_eq_of_lt u₁.isLt, Nat.div_eq_of_lt u₂.isLt, zero_add, zero_add] at hdiv
  exact ⟨hdiv, Fin.ext (by subst hdiv; omega)⟩

private abbrev StridedTriple (n k : ℕ) : Type :=
  (Fin (n / k) × Fin (n / (k * k))) × Fin k

private theorem strided_cell_eq_iff {n k : ℕ} (s₁ s₂ : StridedTriple n k) (p₁ p₂ : Fin k × Fin k)
    (h : (stridedRow n k s₁.1.1 p₁.1, stridedCol n k s₁.1.2 s₁.2 p₁.2) =
      (stridedRow n k s₂.1.1 p₂.1, stridedCol n k s₂.1.2 s₂.2 p₂.2)) :
    s₁ = s₂ ∧ p₁ = p₂ := by
  rcases s₁ with ⟨⟨a₁, b₁⟩, c₁⟩
  rcases s₂ with ⟨⟨a₂, b₂⟩, c₂⟩
  have hrow := congrArg (fun q => q.1.val) h
  have hcol := congrArg (fun q => q.2.val) h
  dsimp only [stridedRow, stridedCol] at hrow hcol
  obtain ⟨ha, hu⟩ := fin_mul_add_eq hrow
  have hlt₁ : p₁.2.val * k + c₁.val < k * k := by
    have hv := Nat.mul_le_mul_right k p₁.2.isLt
    linarith [c₁.isLt]
  have hlt₂ : p₂.2.val * k + c₂.val < k * k := by
    have hv := Nat.mul_le_mul_right k p₂.2.isLt
    linarith [c₂.isLt]
  obtain ⟨hb, hvc⟩ := fin_mul_add_eq (a₁ := b₁.val) (a₂ := b₂.val)
    (u₁ := ⟨p₁.2.val * k + c₁.val, hlt₁⟩) (u₂ := ⟨p₂.2.val * k + c₂.val, hlt₂⟩)
    (by dsimp only; linarith)
  obtain ⟨hv, hc⟩ := fin_mul_add_eq (a₁ := p₁.2.val) (a₂ := p₂.2.val) (congrArg Fin.val hvc)
  exact ⟨Prod.ext (Prod.ext (Fin.ext ha) (Fin.ext hb)) hc, Prod.ext hu (Fin.ext hv)⟩

private def stridedDiag {n k : ℕ} (s : StridedTriple n k) (p : Fin k × Fin k) :
    Fin (n + n - 1) :=
  ⟨(stridedRow n k s.1.1 p.1 : ℕ) + (n - 1 - (stridedCol n k s.1.2 s.2 p.2 : ℕ)), by
    have := (stridedRow n k s.1.1 p.1).isLt
    omega⟩

private theorem stridedDiag_injective {n k : ℕ} (s : StridedTriple n k) :
    Function.Injective (stridedDiag s) := by
  intro p₁ p₂ h
  have hv := congrArg Fin.val h
  dsimp only [stridedDiag, stridedRow, stridedCol] at hv
  have hc₁ := (stridedCol n k s.1.2 s.2 p₁.2).isLt
  have hc₂ := (stridedCol n k s.1.2 s.2 p₂.2).isLt
  dsimp only [stridedCol] at hc₁ hc₂
  obtain ⟨hcol, hrow⟩ := fin_mul_add_eq (u₁ := p₁.1) (u₂ := p₂.1)
    (a₁ := p₂.2.val) (a₂ := p₁.2.val) (by omega)
  exact Prod.ext hrow (Fin.ext hcol.symm)

/-- Restricting `t : Fin N → K` along an injective `k × k` diagonal map preserves exact matrix
fractions. -/
private theorem card_filter_diagSubmatrix_eq {N k : ℕ} {K : Type*} [Fintype K]
    (diag : Fin k × Fin k → Fin N) (hinj : Function.Injective diag)
    (P : Matrix (Fin k) (Fin k) K → Prop) [DecidablePred P] :
    #{t : Fin N → K | P (of fun u v => t (diag (u, v)))} *
        Fintype.card (Matrix (Fin k) (Fin k) K) =
      #{A : Matrix (Fin k) (Fin k) K | P A} * Fintype.card (Fin N → K) := by
  classical
  let D : Set (Fin N) := Set.range diag
  let Rest := {i : Fin N // i ∉ D} → K
  let eSub : Fin k × Fin k ≃ D := Equiv.ofInjective diag hinj
  let eMat : (D → K) ≃ Matrix (Fin k) (Fin k) K :=
    (Equiv.piCongrLeft' (fun _ => K) eSub.symm).trans
      ((Equiv.curry (Fin k) (Fin k) K).trans of)
  let E : (Fin N → K) ≃ Matrix (Fin k) (Fin k) K × Rest :=
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ D) (fun _ => K)).trans
      (Equiv.prodCongr eMat (Equiv.refl Rest))
  have hE1 (t : Fin N → K) : (E t).1 = of fun u v => t (diag (u, v)) := by
    ext u v
    dsimp only [E, eMat, Equiv.trans_apply, Equiv.prodCongr_apply]
    simp only [of_apply]
    have hsub : ((eSub.symm.symm (u, v)) : Fin N) = diag (u, v) := by
      rw [Equiv.symm_symm]
      rfl
    exact congrArg t hsub
  have hcard_tot : Fintype.card (Fin N → K) =
      Fintype.card (Matrix (Fin k) (Fin k) K) * Fintype.card Rest := by
    rw [Fintype.card_congr E, Fintype.card_prod]
  have hcard_fil : #{t : Fin N → K | P (of fun u v => t (diag (u, v)))} =
      #{A : Matrix (Fin k) (Fin k) K | P A} * Fintype.card Rest := by
    have hbij : #{t : Fin N → K | P (of fun u v => t (diag (u, v)))} =
        #{q : Matrix (Fin k) (Fin k) K × Rest | P q.1} := by
      refine card_bij (fun t _ => E t) (fun t ht => ?_)
        (fun _ _ _ _ h => E.injective h) (fun q hq => ⟨E.symm q, ?_, E.apply_symm_apply q⟩)
      · rw [mem_filter] at ht ⊢
        exact ⟨mem_univ _, hE1 t ▸ ht.2⟩
      · rw [mem_filter] at hq ⊢
        refine ⟨mem_univ _, ?_⟩
        have := hE1 (E.symm q)
        rw [Equiv.apply_symm_apply] at this
        exact this ▸ hq.2
    rw [hbij]
    have hprod : (univ.filter fun q : Matrix (Fin k) (Fin k) K × Rest => P q.1) =
        (univ.filter P) ×ˢ (univ : Finset Rest) :=
      Finset.ext fun ⟨_, _⟩ => by simp only [mem_filter, mem_product, mem_univ, true_and, and_true]
    rw [hprod, card_product, card_univ]
  rw [hcard_tot, hcard_fil]
  ring

/-- **Simultaneous `O(n)`-bit Toeplitz rigidity density up to `r ≤ ⌊√n⌋ / 2`.**
Over any finite field `K` and `1 ≤ n`, strictly more than a
`1 - n ^ 2 * |K| ^ -((⌊√n⌋ / 2) ^ 2 / 2)` fraction of all `t : Fin (n + n - 1) → K` have
`stridedBlockCount n * ((⌊√n⌋ / 2) ^ 2 / (4 * ⌊log_{|K|} (2 * (⌊√n⌋ / 2))⌋ + 6)) ≤
  (toeplitz t).rigidity r` simultaneously for every `r ≤ Nat.sqrt n / 2`. -/
theorem one_sub_card_sq_mul_inv_pow_lt_card_toeplitz_rigidity
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 1 ≤ n) :
    1 - (n : ℝ) ^ 2 * ((Fintype.card K : ℝ)⁻¹) ^ ((Nat.sqrt n / 2) ^ 2 / 2) <
      (#{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
          stridedBlockCount n *
            ((Nat.sqrt n / 2) ^ 2 /
              (4 * Nat.log (Fintype.card K) (2 * (Nat.sqrt n / 2)) + 6)) ≤
            (toeplitz t).rigidity r} : ℝ) /
        Fintype.card (Fin (n + n - 1) → K) := by
  classical
  set Good : Finset (Fin (n + n - 1) → K) :=
    {t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
      stridedBlockCount n *
        ((Nat.sqrt n / 2) ^ 2 /
          (4 * Nat.log (Fintype.card K) (2 * (Nat.sqrt n / 2)) + 6)) ≤
        (toeplitz t).rigidity r}
  let r₀ := Nat.sqrt n / 2
  let k := 2 * r₀
  let q := Fintype.card K
  let perBlock := r₀ ^ 2 / (4 * Nat.log q k + 6)
  let Ω := Fin (n + n - 1) → K
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases Nat.eq_zero_or_pos r₀ with hr0 | hr0
  · have hper0 : perBlock = 0 := by
      dsimp only [perBlock]
      rw [hr0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.zero_div]
    have huniv : Good = univ := Finset.ext fun t => by
      simp only [Good, mem_filter, mem_univ, true_and]
      have : (Nat.sqrt n / 2) ^ 2 /
          (4 * Nat.log (Fintype.card K) (2 * (Nat.sqrt n / 2)) + 6) = 0 := hper0
      rw [this, mul_zero]
      exact iff_of_true (fun _ _ => Nat.zero_le _) trivial
    rw [huniv, card_univ, div_self hΩ_pos.ne']
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hexp0 : (Nat.sqrt n / 2) ^ 2 / 2 = 0 := by
      change r₀ ^ 2 / 2 = 0
      rw [hr0]
      norm_num
    rw [hexp0, pow_zero, mul_one]
    linarith
  have hk_pos : 0 < k := by dsimp only [k]; omega
  have hkk_pos : 0 < k * k := Nat.mul_pos hk_pos hk_pos
  have hk_sq : k * k ≤ n := by
    have h2r : 2 * r₀ ≤ Nat.sqrt n := Nat.mul_div_le (Nat.sqrt n) 2
    exact (Nat.mul_le_mul h2r h2r).trans (Nat.sqrt_le n)
  have hM_pos : 1 ≤ stridedBlockCount n := by
    have hk1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).2 (by nlinarith)
    have hk2 : 1 ≤ n / (k * k) := (Nat.le_div_iff_mul_le hkk_pos).2 (by linarith)
    dsimp only [stridedBlockCount]
    change 1 ≤ (n / k) * (n / (k * k)) * k
    exact Nat.mul_pos (Nat.mul_pos hk1 hk2) hk_pos
  have hM_le : stridedBlockCount n ≤ n ^ 2 := by
    dsimp only [stridedBlockCount]
    change (n / k) * (n / (k * k)) * k ≤ n ^ 2
    have h1 : (n / k) * k ≤ n := Nat.div_mul_le_self n k
    have h2 : n / (k * k) ≤ n := Nat.div_le_self n (k * k)
    calc (n / k) * (n / (k * k)) * k = ((n / k) * k) * (n / (k * k)) := by ring
      _ ≤ n * n := Nat.mul_le_mul h1 h2
      _ = n ^ 2 := (sq n).symm
  let blkMat (s : StridedTriple n k) (t : Ω) : Matrix (Fin k) (Fin k) K :=
    (toeplitz t).submatrix (stridedRow n k s.1.1) (stridedCol n k s.1.2 s.2)
  have hblk_diag (s : StridedTriple n k) (t : Ω) :
      blkMat s t = of fun u v => t (stridedDiag s (u, v)) := rfl
  let BadBlk (s : StridedTriple n k) : Finset Ω :=
    univ.filter fun t : Ω => (blkMat s t).rigidity r₀ < perBlock
  have hper_blk (s : StridedTriple n k) :
      (#(BadBlk s) : ℝ) <
        (Fintype.card Ω : ℝ) * ((q : ℝ)⁻¹) ^ (r₀ ^ 2 / 2) := by
    have hrand := one_sub_inv_pow_lt_card_sq_div_log_le_rigidity (n := Fin k) (K := K) r₀
    have hk_sub : Fintype.card (Fin k) - r₀ = r₀ := by
      rw [Fintype.card_fin]
      dsimp only [k]
      omega
    rw [hk_sub, Fintype.card_fin] at hrand
    change 1 - ((q : ℝ)⁻¹) ^ (r₀ ^ 2 / 2) <
      (#{A : Matrix (Fin k) (Fin k) K | perBlock ≤ A.rigidity r₀} : ℝ) /
        (Fintype.card (Matrix (Fin k) (Fin k) K) : ℝ) at hrand
    have hMcard_pos : (0 : ℝ) < (Fintype.card (Matrix (Fin k) (Fin k) K) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcompl_nat : #{A : Matrix (Fin k) (Fin k) K | perBlock ≤ A.rigidity r₀} +
        #{A : Matrix (Fin k) (Fin k) K | A.rigidity r₀ < perBlock} =
        Fintype.card (Matrix (Fin k) (Fin k) K) := by
      simpa only [not_le, card_univ] using
        card_filter_add_card_filter_not
          (s := (univ : Finset (Matrix (Fin k) (Fin k) K)))
          (fun A => perBlock ≤ A.rigidity r₀)
    have hcompl_mat : (#{A : Matrix (Fin k) (Fin k) K | perBlock ≤ A.rigidity r₀} : ℝ) +
        (#{A : Matrix (Fin k) (Fin k) K | A.rigidity r₀ < perBlock} : ℝ) =
        (Fintype.card (Matrix (Fin k) (Fin k) K) : ℝ) := by exact_mod_cast hcompl_nat
    have hbad_mat : (#{A : Matrix (Fin k) (Fin k) K | A.rigidity r₀ < perBlock} : ℝ) <
        (Fintype.card (Matrix (Fin k) (Fin k) K) : ℝ) * ((q : ℝ)⁻¹) ^ (r₀ ^ 2 / 2) := by
      have hmul := (lt_div_iff₀ hMcard_pos).1 hrand
      linarith
    have hfib : (#(BadBlk s) : ℝ) *
        (Fintype.card (Matrix (Fin k) (Fin k) K) : ℝ) =
        (#{A : Matrix (Fin k) (Fin k) K | A.rigidity r₀ < perBlock} : ℝ) *
          (Fintype.card Ω : ℝ) := by
      dsimp only [BadBlk]
      simp_rw [hblk_diag s]
      exact_mod_cast card_filter_diagSubmatrix_eq (stridedDiag s) (stridedDiag_injective s)
        (fun A => A.rigidity r₀ < perBlock)
    nlinarith
  let Bad : Finset Ω := univ \ Good
  have hcard_triple : Fintype.card (StridedTriple n k) = stridedBlockCount n := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    rfl
  have hcov : Bad ⊆ univ.biUnion BadBlk := by
    intro t ht
    rw [mem_sdiff] at ht
    by_contra hall
    apply ht.2
    rw [mem_biUnion] at hall
    push Not at hall
    refine mem_filter.2 ⟨mem_univ t, fun r hr => ?_⟩
    have hsum : stridedBlockCount n * perBlock ≤ (toeplitz t).rigidity r₀ := by
      calc stridedBlockCount n * perBlock
          = ∑ _s : StridedTriple n k, perBlock := by
              rw [sum_const, card_univ, hcard_triple, smul_eq_mul]
        _ ≤ ∑ s : StridedTriple n k, (blkMat s t).rigidity r₀ :=
            sum_le_sum fun s _ => not_lt.1 fun hlt => hall s (mem_univ s) (mem_filter.2
              ⟨mem_univ t, hlt⟩)
        _ ≤ (toeplitz t).rigidity r₀ :=
            sum_submatrix_rigidity_le (κ := StridedTriple n k) (toeplitz t)
              (fun s => stridedRow n k s.1.1) (fun s => stridedCol n k s.1.2 s.2)
              (fun s p₁ p₂ hp => (strided_cell_eq_iff s s p₁ p₂ hp).2)
              (fun s₁ s₂ hne p₁ p₂ hp => hne (strided_cell_eq_iff s₁ s₂ p₁ p₂ hp).1) r₀
    exact hsum.trans ((toeplitz t).rigidity_antitone hr)
  have hbad_lt : (#Bad : ℝ) <
      (n : ℝ) ^ 2 * (Fintype.card Ω : ℝ) * ((q : ℝ)⁻¹) ^ (r₀ ^ 2 / 2) := by
    have h1 : (#Bad : ℝ) ≤ ∑ s : StridedTriple n k, (#(BadBlk s) : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    have hne_idx : (univ : Finset (StridedTriple n k)).Nonempty :=
      card_pos.1 (by rw [card_univ, hcard_triple]; omega)
    have h2 : ∑ s : StridedTriple n k, (#(BadBlk s) : ℝ) <
        ∑ _s : StridedTriple n k,
          (Fintype.card Ω : ℝ) * ((q : ℝ)⁻¹) ^ (r₀ ^ 2 / 2) :=
      sum_lt_sum_of_nonempty hne_idx fun s _ => hper_blk s
    rw [sum_const, card_univ, hcard_triple, nsmul_eq_mul] at h2
    have hM_cast : (stridedBlockCount n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hM_le
    have hnn : 0 ≤ (Fintype.card Ω : ℝ) * ((q : ℝ)⁻¹) ^ (r₀ ^ 2 / 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hM_cast hnn
    linarith
  have hgood_add : (#Good : ℝ) + (#Bad : ℝ) = (Fintype.card Ω : ℝ) := by
    have := card_sdiff_add_card_eq_card (subset_univ Good)
    exact_mod_cast card_univ (α := Ω) ▸ add_comm (#Bad) (#Good) ▸ this
  rw [lt_div_iff₀ hΩ_pos]
  change (1 - (n : ℝ) ^ 2 * ((q : ℝ)⁻¹) ^ (r₀ ^ 2 / 2)) * (Fintype.card Ω : ℝ) < (#Good : ℝ)
  linarith

private theorem card_add_card_sdiff_univ_real {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Good : Finset Ω) : (#Good : ℝ) + (#(univ \ Good) : ℝ) = (Fintype.card Ω : ℝ) := by
  have h := card_sdiff_add_card_eq_card (subset_univ Good)
  rw [card_univ] at h
  exact_mod_cast add_comm (#(univ \ Good)) (#Good) ▸ h

/-- Induction bounds at `u = Nat.sqrt n / 2 ≥ 6` (`144 ≤ n`):
`(2 * u + 2) ^ 2 < 2 ^ ((u ^ 2 - 6) / 4 + 1)` and `2 * (2 * u + 2) ^ 4 < 2 ^ (u ^ 2 / 2)`. -/
private theorem sqrt_half_exp_bounds {u : ℕ} (hu : 6 ≤ u) :
    (2 * u + 2) ^ 2 < 2 ^ ((u ^ 2 - 6) / 4 + 1) ∧
      2 * (2 * u + 2) ^ 4 < 2 ^ (u ^ 2 / 2) := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    refine ⟨?_, ?_⟩
    · have hexp : (m ^ 2 - 6) / 4 + 3 ≤ ((m + 1) ^ 2 - 6) / 4 := by
        have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        have hm36 : 36 ≤ m ^ 2 := by nlinarith
        omega
      have hpow : 8 * 2 ^ ((m ^ 2 - 6) / 4 + 1) ≤ 2 ^ (((m + 1) ^ 2 - 6) / 4 + 1) := by
        calc 8 * 2 ^ ((m ^ 2 - 6) / 4 + 1)
            = 2 ^ ((m ^ 2 - 6) / 4 + 4) := by ring
          _ ≤ 2 ^ (((m + 1) ^ 2 - 6) / 4 + 1) :=
              Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hpoly : (2 * (m + 1) + 2) ^ 2 ≤ 2 * (2 * m + 2) ^ 2 := by nlinarith
      linarith [ih.1]
    · have hexp : m ^ 2 / 2 + 6 ≤ (m + 1) ^ 2 / 2 := by
        have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        omega
      have hpow : 64 * 2 ^ (m ^ 2 / 2) ≤ 2 ^ ((m + 1) ^ 2 / 2) := by
        calc 64 * 2 ^ (m ^ 2 / 2) = 2 ^ (m ^ 2 / 2 + 6) := by ring
          _ ≤ 2 ^ ((m + 1) ^ 2 / 2) := Nat.pow_le_pow_right Nat.zero_lt_two hexp
      have hstep : 2 * (m + 1) + 2 ≤ 2 * (2 * m + 2) := by omega
      calc 2 * (2 * (m + 1) + 2) ^ 4
          ≤ 2 * (2 * (2 * m + 2)) ^ 4 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hstep 4)
        _ = 16 * (2 * (2 * m + 2) ^ 4) := by ring
        _ < 16 * 2 ^ (m ^ 2 / 2) := Nat.mul_lt_mul_of_pos_left ih.2 (by omega)
        _ ≤ 64 * 2 ^ (m ^ 2 / 2) := by omega
        _ ≤ 2 ^ ((m + 1) ^ 2 / 2) := hpow

/-- Closed-form deterministic arithmetic for `144 ≤ n`: the strided-block floor dominates
`n ^ 2 / (32 * (4 * Nat.log |K| n + 6))` and the failure term is strictly less than `1 / 2`. -/
private theorem strided_closed_form_bounds {q n : ℕ} (hq : 2 ≤ q) (hn : 144 ≤ n) :
    n ^ 2 / (32 * (4 * Nat.log q n + 6)) ≤
        stridedBlockCount n * ((Nat.sqrt n / 2) ^ 2 / (4 * Nat.log q (2 * (Nat.sqrt n / 2)) + 6)) ∧
      2 * n ^ 2 < q ^ ((Nat.sqrt n / 2) ^ 2 / 2) ∧
      4 * Nat.log q n + 6 ≤ (Nat.sqrt n / 2) ^ 2 := by
  let m := Nat.sqrt n
  let r₀ := m / 2
  let k := 2 * r₀
  let L := 4 * Nat.log q n + 6
  have hm12 : 12 ≤ m := Nat.le_sqrt.2 (by omega : 12 * 12 ≤ n)
  have hr6 : 6 ≤ r₀ := by dsimp only [r₀]; omega
  have hk_pos : 0 < k := by dsimp only [k]; omega
  have hkk_pos : 0 < k * k := Nat.mul_pos hk_pos hk_pos
  obtain ⟨hb1, hb2⟩ := sqrt_half_exp_bounds hr6
  have hn_lt_succ : n < (m + 1) ^ 2 := by
    simpa only [sq] using Nat.lt_succ_sqrt n
  have hm_le : m + 1 ≤ 2 * r₀ + 2 := by dsimp only [r₀]; omega
  have hn_lt_poly : n < (2 * r₀ + 2) ^ 2 :=
    hn_lt_succ.trans_le (Nat.pow_le_pow_left hm_le 2)
  have hlog2_lt : Nat.log 2 n < (r₀ ^ 2 - 6) / 4 + 1 :=
    (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).2 (hn_lt_poly.trans hb1)
  have hr36 : 36 ≤ r₀ ^ 2 := by nlinarith
  have hL_le : L ≤ r₀ ^ 2 := by
    have h1 : Nat.log q n ≤ Nat.log 2 n := Nat.log_anti_left one_lt_two hq
    dsimp only [L]
    omega
  have hfail : 2 * n ^ 2 < q ^ (r₀ ^ 2 / 2) := by
    have hn4 : 2 * n ^ 2 ≤ 2 * (2 * r₀ + 2) ^ 4 := by
      have : n ^ 2 ≤ ((2 * r₀ + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left hn_lt_poly.le 2
      calc 2 * n ^ 2 ≤ 2 * ((2 * r₀ + 2) ^ 2) ^ 2 := Nat.mul_le_mul_left 2 this
        _ = 2 * (2 * r₀ + 2) ^ 4 := by ring
    exact (hn4.trans_lt hb2).trans_le (Nat.pow_le_pow_left hq _)
  have hk_sq : k * k ≤ n := by
    have h2r : 2 * r₀ ≤ m := Nat.mul_div_le m 2
    exact (Nat.mul_le_mul h2r h2r).trans (Nat.sqrt_le n)
  have hk_le_n : k ≤ n := by nlinarith
  have hper_ge : r₀ ^ 2 / L ≤ r₀ ^ 2 / (4 * Nat.log q k + 6) :=
    Nat.div_le_div_left
      (by have := @Nat.log_mono_right q k n hk_le_n; dsimp only [L]; omega) (by omega)
  have hr_floor : r₀ ^ 2 ≤ 2 * L * (r₀ ^ 2 / L) := by
    have hq1 : 1 ≤ r₀ ^ 2 / L := (Nat.le_div_iff_mul_le (by dsimp only [L]; omega)).2 (by omega)
    have hdm := Nat.div_add_mod (r₀ ^ 2) L
    have hlt := Nat.mod_lt (r₀ ^ 2) (by dsimp only [L]; omega : 0 < L)
    nlinarith
  have hM16 : n ^ 2 ≤ 16 * stridedBlockCount n * r₀ ^ 2 := by
    have hdiv1 : n ≤ 2 * ((n / k) * k) := by
      have hq1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).2 (by linarith)
      have hdm := Nat.div_add_mod n k
      have hlt := Nat.mod_lt n hk_pos
      nlinarith
    have hdiv2 : n ≤ 2 * ((n / (k * k)) * (k * k)) := by
      have hq1 : 1 ≤ n / (k * k) := (Nat.le_div_iff_mul_le hkk_pos).2 (by linarith)
      have hdm := Nat.div_add_mod n (k * k)
      have hlt := Nat.mod_lt n hkk_pos
      nlinarith
    calc n ^ 2 = n * n := sq n
      _ ≤ (2 * ((n / k) * k)) * (2 * ((n / (k * k)) * (k * k))) := Nat.mul_le_mul hdiv1 hdiv2
      _ = 16 * ((n / k) * (n / (k * k)) * k) * r₀ ^ 2 := by dsimp only [k]; ring
      _ = 16 * stridedBlockCount n * r₀ ^ 2 := rfl
  have hmain : n ^ 2 / (32 * L) ≤
      stridedBlockCount n * (r₀ ^ 2 / (4 * Nat.log q k + 6)) := by
    refine Nat.div_le_of_le_mul ?_
    calc n ^ 2 ≤ 16 * stridedBlockCount n * r₀ ^ 2 := hM16
      _ ≤ 16 * stridedBlockCount n * (2 * L * (r₀ ^ 2 / L)) :=
          Nat.mul_le_mul_left _ hr_floor
      _ = (32 * L) * (stridedBlockCount n * (r₀ ^ 2 / L)) := by ring
      _ ≤ (32 * L) * (stridedBlockCount n * (r₀ ^ 2 / (4 * Nat.log q k + 6))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hper_ge)
  exact ⟨hmain, hfail, hL_le⟩

/-- **`> 1 / 2` density simultaneous Toeplitz rigidity up to `r ≤ ⌊√n⌋ / 2`.**
Over any finite field `K` and `144 ≤ n`, strictly more than `1 / 2` of all `t : Fin (n + n - 1) → K`
satisfy `n ^ 2 / (32 * (4 * Nat.log |K| n + 6)) ≤ (toeplitz t).rigidity r` simultaneously for all
`r ≤ Nat.sqrt n / 2`. -/
theorem half_lt_card_toeplitz_rigidity
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 144 ≤ n) :
    (1 / 2 : ℝ) <
      (#{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
          n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤
            (toeplitz t).rigidity r} : ℝ) /
        Fintype.card (Fin (n + n - 1) → K) := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨hfloor, hfail, -⟩ := strided_closed_form_bounds hq hn
  have hprob := one_sub_card_sq_mul_inv_pow_lt_card_toeplitz_rigidity (K := K) (by omega : 1 ≤ n)
  have hhalf : (1 / 2 : ℝ) ≤
      1 - (n : ℝ) ^ 2 * ((Fintype.card K : ℝ)⁻¹) ^ ((Nat.sqrt n / 2) ^ 2 / 2) := by
    have hpow_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ ((Nat.sqrt n / 2) ^ 2 / 2) := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_sub_comm, div_le_iff₀ hpow_pos]
    have hcast : (2 : ℝ) * (n : ℝ) ^ 2 ≤
        (Fintype.card K : ℝ) ^ ((Nat.sqrt n / 2) ^ 2 / 2) := by exact_mod_cast hfail.le
    linarith
  have hle_card : #{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
        stridedBlockCount n *
          ((Nat.sqrt n / 2) ^ 2 / (4 * Nat.log (Fintype.card K) (2 * (Nat.sqrt n / 2)) + 6)) ≤
          (toeplitz t).rigidity r} ≤
      #{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
        n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤ (toeplitz t).rigidity r} :=
    card_le_card fun t ht => by
      rw [mem_filter] at ht ⊢
      exact ⟨ht.1, fun r hr => hfloor.trans (ht.2 r hr)⟩
  have hle_div : (#{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
        stridedBlockCount n *
          ((Nat.sqrt n / 2) ^ 2 / (4 * Nat.log (Fintype.card K) (2 * (Nat.sqrt n / 2)) + 6)) ≤
          (toeplitz t).rigidity r} : ℝ) / Fintype.card (Fin (n + n - 1) → K) ≤
      (#{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
        n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤ (toeplitz t).rigidity r} : ℝ) /
        Fintype.card (Fin (n + n - 1) → K) := by
    gcongr
  exact (hhalf.trans_lt hprob).trans_le hle_div

/-- **`> 1 / 2` density simultaneous Hankel rigidity up to `r ≤ ⌊√n⌋ / 2`.** -/
theorem half_lt_card_hankel_rigidity
    {K : Type*} [Field K] [Fintype K] {n : ℕ} (hn : 144 ≤ n) :
    (1 / 2 : ℝ) <
      (#{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
          n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤
            (hankel t).rigidity r} : ℝ) /
        Fintype.card (Fin (n + n - 1) → K) := by
  simp_rw [hankel_rigidity_eq_toeplitz]
  exact half_lt_card_toeplitz_rigidity hn

/-- Existence of an `O(n)`-bit simultaneously rigid Toeplitz (and Hankel) seed for `144 ≤ n`. -/
theorem exists_toeplitz_hankel_simultaneous_rigidity
    (K : Type*) [Field K] [Fintype K] {n : ℕ} (hn : 144 ≤ n) :
    ∃ t : Fin (n + n - 1) → K, ∀ r ≤ Nat.sqrt n / 2,
      n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤ (toeplitz t).rigidity r ∧
        n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤ (hankel t).rigidity r := by
  classical
  have h := half_lt_card_toeplitz_rigidity (K := K) hn
  have hpos : 0 < #{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
      n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤ (toeplitz t).rigidity r} := by
    by_contra h0
    have hc0 : #{t : Fin (n + n - 1) → K | ∀ r ≤ Nat.sqrt n / 2,
        n ^ 2 / (32 * (4 * Nat.log (Fintype.card K) n + 6)) ≤ (toeplitz t).rigidity r} = 0 :=
      by omega
    rw [hc0, Nat.cast_zero, zero_div] at h
    linarith
  obtain ⟨t, ht⟩ := card_pos.1 hpos
  have ht' := (mem_filter.1 ht).2
  exact ⟨t, fun r hr => ⟨ht' r hr, (hankel_rigidity_eq_toeplitz t r).symm ▸ ht' r hr⟩⟩

/-! ### Section 3: High-rank (`r ≤ n / 8`) random Toeplitz and Hankel rigidity -/

/-- Transpose of an `n × n` Toeplitz matrix reverses its diagonal vector. -/
theorem toeplitz_transpose {n : ℕ} {α : Type*} (t : Fin (n + n - 1) → α) :
    (toeplitz t)ᵀ = toeplitz (t ∘ Fin.rev) := by
  ext i j
  simp only [transpose_apply, toeplitz_apply, Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

/-- Over a finite field `K`, for `1 ≤ n` and any nonzero `d : Fin n → K`, every target vector
`v : Fin n → K` has exact fiber cardinality `|K| ^ (n - 1)` under `t ↦ d ᵥ* toeplitz t`. -/
theorem card_filter_vecMul_toeplitz_eq {n : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hn : 1 ≤ n) {d : Fin n → K} (hd : d ≠ 0) (v : Fin n → K) :
    #{t : Fin (n + n - 1) → K | d ᵥ* toeplitz t = v} = Fintype.card K ^ (n - 1) := by
  let L : (Fin (n + n - 1) → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun t => d ᵥ* toeplitz t
      map_add' := fun a b => by rw [toeplitz_add, vecMul_add]
      map_smul' := fun c a => by
        simp only [toeplitz_smul, vecMul_smul, RingHom.id_apply] }
  have hsurj : Function.Surjective L := by
    intro w
    obtain ⟨a, ha⟩ := toeplitz_mulVec_surjective (m := n) hd w
    refine ⟨a ∘ Fin.rev, ?_⟩
    have hcomp : (a ∘ Fin.rev) ∘ Fin.rev = a := by
      funext k
      simp only [Function.comp_apply, Fin.rev_rev]
    calc L (a ∘ Fin.rev)
        = (toeplitz (a ∘ Fin.rev))ᵀ *ᵥ d := (mulVec_transpose (toeplitz _) d).symm
      _ = toeplitz ((a ∘ Fin.rev) ∘ Fin.rev) *ᵥ d := by rw [toeplitz_transpose]
      _ = w := by rw [hcomp]; exact ha
  obtain ⟨t₀, ht₀⟩ := hsurj v
  have hker_dim : Module.finrank K (LinearMap.ker L) = n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  have _ : Fintype (LinearMap.ker L) := Fintype.ofFinite _
  have hker_card : Fintype.card (LinearMap.ker L) = Fintype.card K ^ (n - 1) := by
    rw [@Module.card_eq_pow_finrank K (LinearMap.ker L), hker_dim]
  rw [← hker_card, ← card_univ]
  refine card_bij (fun t ht => ⟨t - t₀, LinearMap.mem_ker.2 ?_⟩)
    (fun _ _ => mem_univ _)
    (fun t₁ _ t₂ _ h => sub_left_inj.1 (congrArg Subtype.val h))
    (fun u _ => ⟨u.val + t₀, mem_filter.2 ⟨mem_univ _, ?_⟩, Subtype.ext (add_sub_cancel_right _ _)⟩)
  · have ht_eq : L t = v := (mem_filter.1 ht).2
    rw [map_sub, ht_eq, ht₀, sub_self]
  · change L (u.val + t₀) = v
    rw [map_add, LinearMap.mem_ker.1 u.property, zero_add, ht₀]

private theorem card_hammingNorm_le_pow {n : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    #{v : Fin n → K | hammingNorm v ≤ n / (4 * (Nat.log (Fintype.card K) n + 2))} ≤
      Fintype.card K ^ (n / 4) := by
  let q := Fintype.card K
  let L := Nat.log q n + 2
  let e_max := n / (4 * L)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hbase : n * (q - 1) + 1 ≤ q ^ L := by
    have hlt : n < q ^ (Nat.log q n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hpos : 1 ≤ q ^ (Nat.log q n + 1) := Nat.one_le_pow _ _ (by omega)
    calc n * (q - 1) + 1
        ≤ (q ^ (Nat.log q n + 1) - 1) * (q - 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hlt)) 1
      _ ≤ q ^ (Nat.log q n + 1) * q := by
          have hsub : (q ^ (Nat.log q n + 1) - 1) * (q - 1) + 1 ≤
              q ^ (Nat.log q n + 1) * (q - 1) + q ^ (Nat.log q n + 1) := by
            have := Nat.sub_mul (q ^ (Nat.log q n + 1)) 1 (q - 1)
            omega
          calc (q ^ (Nat.log q n + 1) - 1) * (q - 1) + 1
              ≤ q ^ (Nat.log q n + 1) * (q - 1) + q ^ (Nat.log q n + 1) := hsub
            _ = q ^ (Nat.log q n + 1) * (q - 1 + 1) := by ring
            _ = q ^ (Nat.log q n + 1) * q := by rw [Nat.sub_add_cancel (by omega)]
      _ = q ^ L := by rw [← pow_succ]
  have hdist_eq : #{v : Fin n → K | hammingNorm v ≤ e_max} =
      #{v : Fin n → K | hammingDist (0 : Fin n → K) v ≤ e_max} :=
    congrArg card (Finset.ext fun v => by
      simp only [mem_filter, mem_univ, true_and, hammingDist_zero_left])
  change #{v : Fin n → K | hammingNorm v ≤ e_max} ≤ q ^ (n / 4)
  rw [hdist_eq]
  have h0 := Cslib.Code.card_filter_hammingDist_le_le_pow (fun _ => rfl) (0 : Fin n → K) e_max
  rw [Fintype.card_fin] at h0
  have hexp : L * e_max ≤ n / 4 := by
    have : e_max = (n / 4) / L := by
      dsimp only [e_max]
      rw [Nat.div_div_eq_div_mul, mul_comm 4 L]
    rw [this]
    exact Nat.mul_div_le (n / 4) L
  calc #{v : Fin n → K | hammingDist (0 : Fin n → K) v ≤ e_max}
      ≤ (n * (q - 1) + 1) ^ e_max := h0
    _ ≤ (q ^ L) ^ e_max := Nat.pow_le_pow_left hbase e_max
    _ = q ^ (L * e_max) := (pow_mul q L e_max).symm
    _ ≤ q ^ (n / 4) := Nat.pow_le_pow_right (by omega) hexp

/-- **High-rank (`r ≤ n / 8`) random Toeplitz rigidity density.**
Over any finite field `K`, for `16 ≤ n` and `r ≤ n / 8`, strictly more than a
`1 - n * |K| ^ -(n - (r + 1) - n / 4)` fraction of all `t : Fin (n + n - 1) → K` satisfy
`(n / (r + 1)) * (n / (4 * (Nat.log |K| n + 2)) + 1) ≤ (toeplitz t).rigidity r`. -/
theorem one_sub_card_mul_inv_pow_lt_card_toeplitz_highRank_rigidity
    {K : Type*} [Field K] [Fintype K] {n r : ℕ}
    (hn : 16 ≤ n) (hr : r ≤ n / 8) :
    1 - (n : ℝ) * ((Fintype.card K : ℝ)⁻¹) ^ (n - (r + 1) - n / 4) <
      (#{t : Fin (n + n - 1) → K |
          (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
            (toeplitz t).rigidity r} : ℝ) /
        Fintype.card (Fin (n + n - 1) → K) := by
  classical
  set Good : Finset (Fin (n + n - 1) → K) :=
    {t : Fin (n + n - 1) → K |
      (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
        (toeplitz t).rigidity r}
  let q := Fintype.card K
  let e_max := n / (4 * (Nat.log q n + 2))
  let m_blk := n / (r + 1)
  let Ω := Fin (n + n - 1) → K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm_pos : 1 ≤ m_blk := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hm_le : m_blk ≤ n := Nat.div_le_self n (r + 1)
  let emb : Fin m_blk → Fin (r + 1) → Fin n := fun b u =>
    ⟨b.val * (r + 1) + u.val, by
      have hb : (b.val + 1) * (r + 1) ≤ n :=
        (Nat.mul_le_mul_right (r + 1) b.isLt).trans (Nat.div_mul_le_self n (r + 1))
      linarith [u.isLt]⟩
  have hinj (b : Fin m_blk) : Function.Injective (emb b) := fun u₁ u₂ h =>
    (fin_mul_add_eq (congrArg Fin.val h)).2
  have hdisj : ∀ b₁ b₂ : Fin m_blk, b₁ ≠ b₂ → ∀ u₁ u₂ : Fin (r + 1), emb b₁ u₁ ≠ emb b₂ u₂ := by
    intro b₁ b₂ hne u₁ u₂ heq
    exact hne (Fin.ext (fin_mul_add_eq (congrArg Fin.val heq)).1)
  let NonzeroC : Finset (Fin (r + 1) → K) := univ.erase 0
  have hcard_c : #NonzeroC = q ^ (r + 1) - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fun, Fintype.card_fin]
  let Ball : Finset (Fin n → K) := univ.filter fun v => hammingNorm v ≤ e_max
  have hball_le : #Ball ≤ q ^ (n / 4) := card_hammingNorm_le_pow
  let BadPair (b : Fin m_blk) (c : Fin (r + 1) → K) : Finset Ω :=
    univ.filter fun t => hammingNorm (c ᵥ* (toeplitz t).submatrix (emb b) id) ≤ e_max
  have hpair_card (b : Fin m_blk) (c : Fin (r + 1) → K) (hc : c ∈ NonzeroC) :
      #(BadPair b c) ≤ q ^ (n / 4) * q ^ (n - 1) := by
    have hc0 : c ≠ 0 := ne_of_mem_erase hc
    obtain ⟨d, hd0, hd_eq⟩ := exists_vecMul_eq_submatrix_of_injective (n := Fin n) (hinj b) hc0
    have hcov_pair : BadPair b c ⊆ Ball.biUnion fun v => {t : Ω | d ᵥ* toeplitz t = v} := by
      intro t ht
      have hle := (mem_filter.1 ht).2
      rw [← hd_eq (toeplitz t)] at hle
      exact mem_biUnion.2 ⟨d ᵥ* toeplitz t, mem_filter.2 ⟨mem_univ _, hle⟩,
        mem_filter.2 ⟨mem_univ t, rfl⟩⟩
    calc #(BadPair b c)
        ≤ ∑ v ∈ Ball, #{t : Ω | d ᵥ* toeplitz t = v} :=
          (card_le_card hcov_pair).trans card_biUnion_le
      _ = ∑ _v ∈ Ball, q ^ (n - 1) :=
          sum_congr rfl fun v _ => card_filter_vecMul_toeplitz_eq (by omega) hd0 v
      _ = #Ball * q ^ (n - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ q ^ (n / 4) * q ^ (n - 1) := Nat.mul_le_mul_right _ hball_le
  let Bad : Finset Ω := univ \ Good
  have hcov_all : Bad ⊆ univ.biUnion fun b : Fin m_blk => NonzeroC.biUnion (BadPair b) := by
    intro t ht
    rw [mem_sdiff] at ht
    by_contra hall
    apply ht.2
    refine mem_filter.2 ⟨mem_univ t, ?_⟩
    have hblk_rig (b : Fin m_blk) : e_max + 1 ≤ ((toeplitz t).submatrix (emb b) id).rigidity r := by
      have hdist : ∀ c : Fin (r + 1) → K, c ≠ 0 →
          e_max + 1 ≤ hammingNorm (c ᵥ* (toeplitz t).submatrix (emb b) id) := by
        intro c hc0
        by_contra hlt
        apply hall
        exact mem_biUnion.2 ⟨b, mem_univ b, mem_biUnion.2
          ⟨c, mem_erase.2 ⟨hc0, mem_univ c⟩, mem_filter.2 ⟨mem_univ t, by omega⟩⟩⟩
      have hcode := linearCode_rigidity_ge_div_mul_dist
        ((toeplitz t).submatrix (emb b) id) (e_max + 1) hdist r
      simpa only [Nat.div_self (Nat.succ_pos r), one_mul] using hcode
    calc m_blk * (e_max + 1)
        = ∑ _b : Fin m_blk, (e_max + 1) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ b : Fin m_blk, ((toeplitz t).submatrix (emb b) id).rigidity r :=
          sum_le_sum fun b _ => hblk_rig b
      _ ≤ (toeplitz t).rigidity r :=
          sum_submatrix_rigidity_rows_le (toeplitz t) emb hinj hdisj r
  have hbad_scale : #Bad * q ^ (n - (r + 1) - n / 4) < n * Fintype.card Ω := by
    have h1 : #Bad ≤ m_blk * ((q ^ (r + 1) - 1) * (q ^ (n / 4) * q ^ (n - 1))) := by
      calc #Bad
          ≤ ∑ b : Fin m_blk, #(NonzeroC.biUnion (BadPair b)) :=
            (card_le_card hcov_all).trans card_biUnion_le
        _ ≤ ∑ b : Fin m_blk, ∑ c ∈ NonzeroC, #(BadPair b c) :=
            sum_le_sum fun b _ => card_biUnion_le
        _ ≤ ∑ _b : Fin m_blk, ∑ _c ∈ NonzeroC, (q ^ (n / 4) * q ^ (n - 1)) :=
            sum_le_sum fun b _ => sum_le_sum fun c hc => hpair_card b c hc
        _ = m_blk * (#NonzeroC * (q ^ (n / 4) * q ^ (n - 1))) := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ = m_blk * ((q ^ (r + 1) - 1) * (q ^ (n / 4) * q ^ (n - 1))) := by rw [hcard_c]
    have hq_pos : 1 ≤ q ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    have hprod_pos : 0 < q ^ (n / 4) * q ^ (n - 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hstrict : m_blk * ((q ^ (r + 1) - 1) * (q ^ (n / 4) * q ^ (n - 1))) <
        n * (q ^ (r + 1) * (q ^ (n / 4) * q ^ (n - 1))) := by
      have hlt_c : (q ^ (r + 1) - 1) * (q ^ (n / 4) * q ^ (n - 1)) <
          q ^ (r + 1) * (q ^ (n / 4) * q ^ (n - 1)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hprod_pos
      exact (Nat.mul_lt_mul_of_pos_left hlt_c hm_pos).trans_le (Nat.mul_le_mul_right _ hm_le)
    have hexp_sum : (r + 1) + n / 4 + (n - 1) + (n - (r + 1) - n / 4) = n + n - 1 := by omega
    have hΩ_card : Fintype.card Ω = q ^ (n + n - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [hΩ_card]
    calc #Bad * q ^ (n - (r + 1) - n / 4)
        ≤ m_blk * ((q ^ (r + 1) - 1) * (q ^ (n / 4) * q ^ (n - 1))) *
            q ^ (n - (r + 1) - n / 4) := Nat.mul_le_mul_right _ h1
      _ < n * (q ^ (r + 1) * (q ^ (n / 4) * q ^ (n - 1))) * q ^ (n - (r + 1) - n / 4) :=
          Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos (by omega))
      _ = n * (q ^ (r + 1) * q ^ (n / 4) * q ^ (n - 1) * q ^ (n - (r + 1) - n / 4)) := by ring
      _ = n * q ^ ((r + 1) + n / 4 + (n - 1) + (n - (r + 1) - n / 4)) := by
          simp only [← pow_add]
      _ = n * q ^ (n + n - 1) := by rw [hexp_sum]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (n - (r + 1) - n / 4) := by positivity
  have hgood_add : (#Good : ℝ) + (#Bad : ℝ) = (Fintype.card Ω : ℝ) :=
    card_add_card_sdiff_univ_real Good
  have hcast : (#Bad : ℝ) * (q : ℝ) ^ (n - (r + 1) - n / 4) <
      (n : ℝ) * (Fintype.card Ω : ℝ) := by exact_mod_cast hbad_scale
  have hbad_div : (#Bad : ℝ) <
      (n : ℝ) * ((q : ℝ)⁻¹) ^ (n - (r + 1) - n / 4) * (Fintype.card Ω : ℝ) := by
    rw [inv_pow]
    have hmul : (#Bad : ℝ) <
        ((n : ℝ) * (Fintype.card Ω : ℝ)) / (q : ℝ) ^ (n - (r + 1) - n / 4) :=
      (lt_div_iff₀ hpow_pos).2 hcast
    calc (#Bad : ℝ)
        < ((n : ℝ) * (Fintype.card Ω : ℝ)) / (q : ℝ) ^ (n - (r + 1) - n / 4) := hmul
      _ = (n : ℝ) * ((q : ℝ) ^ (n - (r + 1) - n / 4))⁻¹ * (Fintype.card Ω : ℝ) := by ring
  rw [lt_div_iff₀ hΩ_pos]
  change (1 - (n : ℝ) * ((q : ℝ)⁻¹) ^ (n - (r + 1) - n / 4)) * (Fintype.card Ω : ℝ) < (#Good : ℝ)
  linarith

/-- **`> 1 / 2` density high-rank (`r ≤ n / 8`) Toeplitz rigidity.** -/
theorem half_lt_card_toeplitz_highRank_rigidity
    {K : Type*} [Field K] [Fintype K] {n r : ℕ}
    (hn : 16 ≤ n) (hr : r ≤ n / 8) :
    (1 / 2 : ℝ) <
      (#{t : Fin (n + n - 1) → K |
          (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
            (toeplitz t).rigidity r} : ℝ) /
        Fintype.card (Fin (n + n - 1) → K) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hprob := one_sub_card_mul_inv_pow_lt_card_toeplitz_highRank_rigidity (K := K) hn hr
  have h2n : 2 * n ≤ Fintype.card K ^ (n - (r + 1) - n / 4) := by
    have hk8 : 8 ≤ n / 2 := by omega
    have hind : ∀ u ≥ 8, 4 * u + 2 ≤ 2 ^ u := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ]; omega
    have hlin : 2 * n ≤ 4 * (n / 2) + 2 := by omega
    have hexp : n / 2 ≤ n - (r + 1) - n / 4 := by omega
    calc 2 * n ≤ 4 * (n / 2) + 2 := hlin
      _ ≤ 2 ^ (n / 2) := hind (n / 2) hk8
      _ ≤ 2 ^ (n - (r + 1) - n / 4) := Nat.pow_le_pow_right Nat.zero_lt_two hexp
      _ ≤ Fintype.card K ^ (n - (r + 1) - n / 4) := Nat.pow_le_pow_left hq _
  have hhalf : (1 / 2 : ℝ) ≤
      1 - (n : ℝ) * ((Fintype.card K : ℝ)⁻¹) ^ (n - (r + 1) - n / 4) := by
    have hpow_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ (n - (r + 1) - n / 4) := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_sub_comm, div_le_iff₀ hpow_pos]
    have hcast : (2 : ℝ) * (n : ℝ) ≤
        (Fintype.card K : ℝ) ^ (n - (r + 1) - n / 4) := by exact_mod_cast h2n
    linarith
  exact hhalf.trans_lt hprob

/-- **`> 1 / 2` density high-rank (`r ≤ n / 8`) Hankel rigidity.** -/
theorem half_lt_card_hankel_highRank_rigidity
    {K : Type*} [Field K] [Fintype K] {n r : ℕ}
    (hn : 16 ≤ n) (hr : r ≤ n / 8) :
    (1 / 2 : ℝ) <
      (#{t : Fin (n + n - 1) → K |
          (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
            (hankel t).rigidity r} : ℝ) /
        Fintype.card (Fin (n + n - 1) → K) := by
  simp_rw [hankel_rigidity_eq_toeplitz]
  exact half_lt_card_toeplitz_highRank_rigidity hn hr

/-- Existence of an `O(n)`-bit high-rank rigid Toeplitz (and Hankel) seed for `16 ≤ n`,
`r ≤ n / 8`. -/
theorem exists_toeplitz_hankel_highRank_rigidity
    (K : Type*) [Field K] [Fintype K] {n r : ℕ}
    (hn : 16 ≤ n) (hr : r ≤ n / 8) :
    ∃ t : Fin (n + n - 1) → K,
      (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
          (toeplitz t).rigidity r ∧
        (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
          (hankel t).rigidity r := by
  classical
  have h := half_lt_card_toeplitz_highRank_rigidity (K := K) hn hr
  have hpos : 0 < #{t : Fin (n + n - 1) → K |
      (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
        (toeplitz t).rigidity r} := by
    by_contra h0
    have hc0 : #{t : Fin (n + n - 1) → K |
        (n / (r + 1)) * (n / (4 * (Nat.log (Fintype.card K) n + 2)) + 1) ≤
          (toeplitz t).rigidity r} = 0 := by omega
    rw [hc0, Nat.cast_zero, zero_div] at h
    linarith
  obtain ⟨t, ht⟩ := card_pos.1 hpos
  have ht' := (mem_filter.1 ht).2
  exact ⟨t, ht', (hankel_rigidity_eq_toeplitz t r).symm ▸ ht'⟩

end Matrix
