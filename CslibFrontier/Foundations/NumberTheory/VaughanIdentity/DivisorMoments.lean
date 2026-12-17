/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.VaughanIdentity.Convolution

import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution Summation, Dirichlet's Hyperbola Method, and Divisor Moments

Elementary summation identities and second-moment bounds supporting Vaughan's identity and
bilinear prime sums ([Davenport2000]; [IwaniecKowalski2004]; [MontgomeryVaughan2007];
[Vaughan1997]):

## Main results

* `Cslib.NumberTheory.VaughanIdentity.sum_Ioc_antidiagonal_eq` and `sum_Ioc_mul_smul_eq`:
  rearrangement of Dirichlet-convolution sums over `Finset.Ioc 0 N`.
* `Cslib.NumberTheory.VaughanIdentity.sum_Ioc_mul_eq_hyperbola` and
  `sum_Ioc_divisor_card_eq_hyperbola`: Dirichlet's hyperbola identity for general convolutions
  and for the divisor function `d(n)`.
* `Cslib.NumberTheory.VaughanIdentity.divisors_card_mul_le`, `sum_Ioc_divisor_card_le`,
  `sum_Ioc_divisor_card_div_le`, and `sum_Ioc_divisor_card_sq_le`: submultiplicativity of `d(n)`
  and elementary upper bounds on `∑_{n ≤ N} d(n)`, `∑_{n ≤ N} d(n) / n`, and
  `∑_{n ≤ N} d(n) ^ 2 ≤ N (log N + 1) ^ 3`.
* `Cslib.NumberTheory.VaughanIdentity.sum_Ioc_vonMangoldt_sq_le`,
  `sum_Ioc_vaughanVonMangoldtTypeICoeff_sq_le`, and `sum_Ioc_vaughanTypeIICoeff_sq_le`:
  `ℓ²` coefficient bounds for `Λ`, Type I, and Type II weights.

## References

* [H. Davenport, *Multiplicative Number Theory*][Davenport2000]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [R. C. Vaughan, *The Hardy–Littlewood Method*][Vaughan1997]
-/

public section

namespace Cslib.NumberTheory.VaughanIdentity

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius BigOperators
open ArithmeticFunction Finset

/-! ### Convolution summation over `Ioc 0 N` -/

/-- Rearranges a double sum over `n ∈ Ioc 0 N` and `(a, b) ∈ n.divisorsAntidiagonal` into
`a ∈ Ioc 0 N` and `b ∈ Ioc 0 (N / a)`. -/
theorem sum_Ioc_antidiagonal_eq {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2 =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b := by
  have hL : ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 x.2 =
      ∑ p ∈ (Ioc 0 N).sigma (fun n => n.divisorsAntidiagonal), f p.2.1 p.2.2 :=
    Finset.sum_sigma' (Ioc 0 N) (fun n => n.divisorsAntidiagonal) (fun _ x => f x.1 x.2)
  have hR : ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b =
      ∑ q ∈ (Ioc 0 N).sigma (fun a => Ioc 0 (N / a)), f q.1 q.2 :=
    Finset.sum_sigma' (Ioc 0 N) (fun a => Ioc 0 (N / a)) (fun a b => f a b)
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨n, a, b⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp
    have ha : 0 < a := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp (hp.2.1 ▸ hp.1.1.ne')).1
    have hb : 0 < b := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp (hp.2.1 ▸ hp.1.1.ne')).2
    have haN : a ≤ N := (Nat.le_mul_of_pos_right a hb).trans (hp.2.1.symm ▸ hp.1.2)
    have hbN : b ≤ N / a :=
      (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm, hp.2.1]; exact hp.1.2)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨ha, haN⟩, Finset.mem_Ioc.mpr ⟨hb, hbN⟩⟩
  · intro ⟨n₁, ⟨a₁, b₁⟩⟩ hp₁ ⟨n₂, ⟨a₂, b₂⟩⟩ hp₂ h
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    have ha : a₁ = a₂ := congrArg Sigma.fst h
    have hb : b₁ = b₂ := congrArg Sigma.snd h
    have hn₁ : a₁ * b₁ = n₁ := hp₁.2.1
    have hn₂ : a₂ * b₂ = n₂ := hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hn₁, ← hn₂, ha, hb]
    subst hn; subst ha; subst hb; rfl
  · intro ⟨a, b⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hq
    have habN : a * b ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
    have hpos : 0 < a * b := Nat.mul_pos hq.1.1 hq.2.1
    refine ⟨⟨a * b, (a, b)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hpos, habN⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, rfl⟩

/-- Expands `∑ n ∈ Ioc 0 N, (f * g) n • φ n` as a nested sum over `a ∈ Ioc 0 N` and
`b ∈ Ioc 0 (N / a)`. -/
theorem sum_Ioc_mul_smul_eq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (N : ℕ) (f g : ArithmeticFunction R) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, (f * g) n • φ n =
      ∑ a ∈ Ioc 0 N, f a • ∑ b ∈ Ioc 0 (N / a), g b • φ (a * b) := by
  have h1 : ∀ n ∈ Ioc 0 N, (f * g) n • φ n =
      ∑ x ∈ n.divisorsAntidiagonal, f x.1 • (g x.2 • φ (x.1 * x.2)) := fun n _ => by
    rw [ArithmeticFunction.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [smul_smul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
  rw [Finset.sum_congr rfl h1,
    sum_Ioc_antidiagonal_eq N (fun a b => f a • (g b • φ (a * b)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]

/-- Commuted nested expansion of `∑ n ∈ Ioc 0 N, (f * g) n • φ n` over `b ∈ Ioc 0 N` and
`a ∈ Ioc 0 (N / b)`. -/
theorem sum_Ioc_mul_smul_eq_swap {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : ℕ) (f g : ArithmeticFunction R) (φ : ℕ → M) :
    ∑ n ∈ Ioc 0 N, (f * g) n • φ n =
      ∑ b ∈ Ioc 0 N, g b • ∑ a ∈ Ioc 0 (N / b), f a • φ (a * b) := by
  rw [mul_comm, sum_Ioc_mul_smul_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]

/-! ### Dirichlet's hyperbola identity -/

private theorem sum_Ioc_split_at {M : Type*} [AddCommMonoid M] {A B : ℕ} (hAB : A ≤ B)
    (h : ℕ → M) : ∑ x ∈ Ioc 0 B, h x = ∑ x ∈ Ioc 0 A, h x + ∑ x ∈ Ioc A B, h x := by
  have hunion : Ioc 0 A ∪ Ioc A B = Ioc 0 B := Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le A) hAB
  have hdisj : Disjoint (Ioc 0 A) (Ioc A B) := Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
    simp only [Finset.mem_Ioc] at hx₁ hx₂
    omega
  rw [← hunion, Finset.sum_union hdisj]

private theorem sum_Ioc_swap_Ioc_div {M : Type*} [AddCommMonoid M]
    {U V N : ℕ} (hUV_gt : N < (U + 1) * (V + 1)) (f : ℕ → ℕ → M) :
    ∑ a ∈ Ioc U N, ∑ b ∈ Ioc 0 (N / a), f a b =
      ∑ b ∈ Ioc 0 V, ∑ a ∈ Ioc U (N / b), f a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl) ?_ (fun _ _ => rfl)
  · intro ⟨a, b⟩ hp
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hp
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le U) hp.1.1
    have hab : a * b ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha_pos).mp hp.2.2
    have hbV : b ≤ V := by
      by_contra! hb
      exact absurd hab (not_le.mpr (lt_of_lt_of_le hUV_gt (Nat.mul_le_mul hp.1.1 hb)))
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.2.1, hbV⟩,
      Finset.mem_Ioc.mpr ⟨hp.1.1, (Nat.le_div_iff_mul_le hp.2.1).mpr hab⟩⟩
  · intro ⟨b, a⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hq
    have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le U) hq.2.1
    have hab : a * b ≤ N := (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
    exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hq.2.1,
      (Nat.le_mul_of_pos_right a hq.1.1).trans hab⟩, Finset.mem_Ioc.mpr ⟨hq.1.1,
      (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hab)⟩⟩, rfl⟩

private theorem sum_Ioc_antidiagonal_split {M : Type*} [AddCommGroup M]
    {U V N : ℕ} (hUV_le : U * V ≤ N) (hUV_gt : N < (U + 1) * (V + 1)) (f : ℕ → ℕ → M) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b =
      ∑ a ∈ Ioc 0 U, ∑ b ∈ Ioc 0 (N / a), f a b +
        ∑ b ∈ Ioc 0 V, ∑ a ∈ Ioc 0 (N / b), f a b -
        ∑ a ∈ Ioc 0 U, ∑ b ∈ Ioc 0 V, f a b := by
  by_cases hV0 : V = 0
  · subst hV0
    have hNU : N ≤ U := by simpa using hUV_gt
    have hsplit : ∑ a ∈ Ioc 0 U, ∑ b ∈ Ioc 0 (N / a), f a b =
        ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b := by
      rw [sum_Ioc_split_at hNU (fun a => ∑ b ∈ Ioc 0 (N / a), f a b)]
      have hzero : ∑ a ∈ Ioc N U, ∑ b ∈ Ioc 0 (N / a), f a b = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rw [Nat.div_eq_of_lt (Finset.mem_Ioc.mp ha).1]; simp
      rw [hzero, add_zero]
    simp [hsplit]
  · have hUN : U ≤ N := le_trans (Nat.le_mul_of_pos_right U (Nat.pos_of_ne_zero hV0)) hUV_le
    have hsplit_a := sum_Ioc_split_at hUN (fun a => ∑ b ∈ Ioc 0 (N / a), f a b)
    have hsplit_b : ∀ b ∈ Ioc 0 V, ∑ a ∈ Ioc 0 (N / b), f a b =
        ∑ a ∈ Ioc 0 U, f a b + ∑ a ∈ Ioc U (N / b), f a b := fun b hb => by
      have hUb : U ≤ N / b := (Nat.le_div_iff_mul_le (Finset.mem_Ioc.mp hb).1).mpr
        ((Nat.mul_le_mul_left U (Finset.mem_Ioc.mp hb).2).trans hUV_le)
      exact sum_Ioc_split_at hUb (fun a => f a b)
    rw [hsplit_a, sum_Ioc_swap_Ioc_div hUV_gt f,
      Finset.sum_congr rfl (fun b hb => hsplit_b b hb), Finset.sum_add_distrib,
      Finset.sum_comm (s := Ioc 0 V) (t := Ioc 0 U)]
    abel

/-- Dirichlet's hyperbola identity for a convolution `f * g` over `Ioc 0 N` when
`U * V ≤ N < (U + 1) * (V + 1)` (after [Davenport2000]; [IwaniecKowalski2004]). -/
theorem sum_Ioc_mul_eq_hyperbola {R : Type*} [CommRing R] (f g : ArithmeticFunction R)
    {U V N : ℕ} (hUV_le : U * V ≤ N) (hUV_gt : N < (U + 1) * (V + 1)) :
    ∑ n ∈ Ioc 0 N, (f * g) n =
      ∑ a ∈ Ioc 0 U, f a * (∑ b ∈ Ioc 0 (N / a), g b) +
        ∑ b ∈ Ioc 0 V, g b * (∑ a ∈ Ioc 0 (N / b), f a) -
        (∑ a ∈ Ioc 0 U, f a) * (∑ b ∈ Ioc 0 V, g b) := by
  have hconv : ∑ n ∈ Ioc 0 N, (f * g) n =
      ∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 :=
    Finset.sum_congr rfl fun n _ => ArithmeticFunction.mul_apply
  rw [hconv, sum_Ioc_antidiagonal_eq N (fun a b => f a * g b),
    sum_Ioc_antidiagonal_split hUV_le hUV_gt (fun a b => f a * g b)]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Dirichlet's hyperbola divisor-sum identity:
`∑ n ∈ Ioc 0 N, n.divisors.card = 2 * ∑ a ∈ Ioc 0 (Nat.sqrt N), (N / a) - (Nat.sqrt N) ^ 2`. -/
theorem sum_Ioc_divisor_card_eq_hyperbola (N : ℕ) :
    ∑ n ∈ Ioc 0 N, n.divisors.card =
      2 * ∑ a ∈ Ioc 0 (Nat.sqrt N), (N / a) - (Nat.sqrt N) ^ 2 := by
  set U := Nat.sqrt N
  have hle : U * U ≤ N := Nat.sqrt_le N
  have hgt : N < (U + 1) * (U + 1) := Nat.lt_succ_sqrt N
  have hZ : ∑ n ∈ Ioc 0 N, (n.divisors.card : ℤ) =
      2 * ∑ a ∈ Ioc 0 U, ((N / a : ℕ) : ℤ) - ((U ^ 2 : ℕ) : ℤ) := by
    have hhyp := sum_Ioc_mul_eq_hyperbola (R := ℤ) (ζ : ArithmeticFunction ℤ)
      (ζ : ArithmeticFunction ℤ) hle hgt
    have hdiv : ∀ n ∈ Ioc 0 N, ((ζ * ζ : ArithmeticFunction ℤ) n) = (n.divisors.card : ℤ) := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
      have h1 : ∀ d ∈ n.divisors, (ζ : ArithmeticFunction ℤ) d *
          (ζ : ArithmeticFunction ℤ) (n / d) = (1 : ℤ) := by
        intro d hd
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        have hnd0 : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd (Nat.dvd_of_mem_divisors hd)).mpr
          ⟨hn0, hd0⟩
        simp [zeta_apply_ne hd0, zeta_apply_ne hnd0]
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d q =>
        (ζ : ArithmeticFunction ℤ) d * (ζ : ArithmeticFunction ℤ) q),
        Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hconst : ∀ M : ℕ, ∑ a ∈ Ioc 0 M, (ζ : ArithmeticFunction ℤ) a = (M : ℤ) := fun M => by
      have h1 : ∀ a ∈ Ioc 0 M, (ζ : ArithmeticFunction ℤ) a = (1 : ℤ) := fun a ha => by
        simp [zeta_apply_ne (Finset.mem_Ioc.mp ha).1.ne']
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hdiv] at hhyp
    rw [hhyp]
    simp_rw [hconst]
    have hmul_sum : ∀ a ∈ Ioc 0 U, (ζ : ArithmeticFunction ℤ) a * ((N / a : ℕ) : ℤ) =
        ((N / a : ℕ) : ℤ) := fun a ha => by
      rw [natCoe_apply, zeta_apply_ne (Finset.mem_Ioc.mp ha).1.ne', Nat.cast_one, one_mul]
    rw [Finset.sum_congr rfl hmul_sum]
    push_cast
    ring
  have hle_nat : U ^ 2 ≤ 2 * ∑ a ∈ Ioc 0 U, (N / a) := by
    have hterm : ∀ a ∈ Ioc 0 U, U ≤ N / a := fun a ha =>
      (Nat.le_div_iff_mul_le (Finset.mem_Ioc.mp ha).1).mpr
        ((Nat.mul_le_mul_left U (Finset.mem_Ioc.mp ha).2).trans hle)
    calc U ^ 2 = ∑ _a ∈ Ioc 0 U, U := by
          rw [Finset.sum_const, Nat.card_Ioc, tsub_zero, smul_eq_mul, sq]
      _ ≤ ∑ a ∈ Ioc 0 U, (N / a) := Finset.sum_le_sum hterm
      _ ≤ 2 * ∑ a ∈ Ioc 0 U, (N / a) := Nat.le_mul_of_pos_left _ (by omega)
  have hZ' : ((∑ n ∈ Ioc 0 N, n.divisors.card : ℕ) : ℤ) =
      ((2 * ∑ a ∈ Ioc 0 U, (N / a) - U ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    push_cast at hZ ⊢
    exact hZ
  exact Int.ofNat.inj hZ'

/-! ### Divisor moments and `ℓ²` coefficient bounds -/

/-- Submultiplicativity of the divisor count `d(a * b) ≤ d(a) * d(b)` for nonzero `a, b`. -/
theorem divisors_card_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_surjOn (fun p => p.1 * p.2) ?_
  intro d hd
  obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
  set u := d.gcd a
  have hu_dvd_d : u ∣ d := Nat.gcd_dvd_left d a
  have hu_dvd_a : u ∣ a := Nat.gcd_dvd_right d a
  have hd_ne : d ≠ 0 := fun hd0 => mul_ne_zero ha hb (Nat.eq_zero_of_zero_dvd (hd0 ▸ hd_dvd))
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd_ne)
  set v := d / u
  have huv : u * v = d := Nat.mul_div_cancel' hu_dvd_d
  have hv_dvd_b : v ∣ b := by
    have hcop : Nat.Coprime (a / u) v := (Nat.coprime_div_gcd_div_gcd hu_pos).symm
    have hdvd : v ∣ (a / u) * b := by
      have h1 : u * v ∣ u * ((a / u) * b) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hu_dvd_a, huv]
        exact hd_dvd
      exact (Nat.mul_dvd_mul_iff_left hu_pos).mp h1
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  exact ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu_dvd_a, ha⟩,
    Nat.mem_divisors.mpr ⟨hv_dvd_b, hb⟩⟩, huv⟩

private theorem sum_Ioc_inv_le_log_add_one (N : ℕ) :
    ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ ≤ Real.log N + 1 := by
  have hcast : ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hIoc : Icc 1 N = Ioc 0 N := by ext x; simp; omega
      rw [hIoc]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Rat.cast_inv, Rat.cast_natCast]
  rw [hcast]
  linarith [harmonic_le_one_add_log N]

/-- Elementary upper bound `∑ n ∈ Ioc 0 N, d(n) ≤ N * (log N + 1)`. -/
theorem sum_Ioc_divisor_card_le (N : ℕ) :
    ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ≤ (N : ℝ) * (Real.log N + 1) := by
  have h1 : ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) =
      ∑ a ∈ Ioc 0 N, ∑ _b ∈ Ioc 0 (N / a), (1 : ℝ) := by
    have hlhs : ∀ k ∈ Ioc 0 N, (k.divisors.card : ℝ) =
        ∑ _x ∈ k.divisorsAntidiagonal, (1 : ℝ) := fun k _ => by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [Finset.sum_congr rfl hlhs, sum_Ioc_antidiagonal_eq N (fun _ _ => (1 : ℝ))]
  rw [h1]
  calc ∑ a ∈ Ioc 0 N, ∑ _b ∈ Ioc 0 (N / a), (1 : ℝ)
      = ∑ a ∈ Ioc 0 N, ((N / a : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ Ioc 0 N, (N : ℝ) * (a : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Ioc.mp ha).1
        rw [← div_eq_mul_inv, le_div_iff₀ ha_pos]
        exact_mod_cast Nat.div_mul_le_self N a
    _ = (N : ℝ) * ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (Real.log N + 1) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_le_log_add_one N) (Nat.cast_nonneg N)

/-- Weighted divisor sum bound `∑ k ∈ Ioc 0 N, d(k) / k ≤ (log N + 1) ^ 2`. -/
theorem sum_Ioc_divisor_card_div_le (N : ℕ) :
    ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) / k ≤ (Real.log N + 1) ^ 2 := by
  have h1 : ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) / k =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), ((a : ℝ)⁻¹ * (b : ℝ)⁻¹) := by
    have hlhs : ∀ k ∈ Ioc 0 N, (k.divisors.card : ℝ) / k =
        ∑ x ∈ k.divisorsAntidiagonal, ((x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) := fun k _ => by
      have hterm : ∀ d ∈ k.divisors, (d : ℝ)⁻¹ * ((k / d : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ := by
        intro d hd
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
        rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0, inv_div]
        field_simp [hd0]
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (a : ℝ)⁻¹ * (b : ℝ)⁻¹),
        Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hlhs,
      sum_Ioc_antidiagonal_eq N (fun a b => (a : ℝ)⁻¹ * (b : ℝ)⁻¹)]
  rw [h1]
  calc ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), ((a : ℝ)⁻¹ * (b : ℝ)⁻¹)
      = ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ * ∑ b ∈ Ioc 0 (N / a), (b : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ * ∑ b ∈ Ioc 0 N, (b : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ioc_subset_Ioc_right (Nat.div_le_self N a)) (fun _ _ _ => by positivity)
    _ = (∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹) ^ 2 := by rw [← Finset.sum_mul, sq]
    _ ≤ (Real.log N + 1) ^ 2 := by
        have hnonneg : 0 ≤ ∑ a ∈ Ioc 0 N, (a : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
        exact pow_le_pow_left₀ hnonneg (sum_Ioc_inv_le_log_add_one N) 2

/-- Classical second-moment bound for the divisor function:
`∑ k ∈ Ioc 0 N, d(k) ^ 2 ≤ N * (log N + 1) ^ 3`. -/
theorem sum_Ioc_divisor_card_sq_le (N : ℕ) :
    ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ^ 2 ≤ (N : ℝ) * (Real.log N + 1) ^ 3 := by
  have hsq : ∀ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ^ 2 ≤
      ∑ x ∈ k.divisorsAntidiagonal, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_Ioc.mp hk).1.ne'
    have hle : ∀ d ∈ k.divisors, (k.divisors.card : ℝ) ≤
        (d.divisors.card : ℝ) * ((k / d).divisors.card : ℝ) := fun d hd => by
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hnd0 : k / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd (Nat.dvd_of_mem_divisors hd)).mpr
        ⟨hk0, hd0⟩
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)) ▸
        divisors_card_mul_le hd0 hnd0
    calc (k.divisors.card : ℝ) ^ 2
        = ∑ _d ∈ k.divisors, (k.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, sq]
      _ ≤ ∑ d ∈ k.divisors, (d.divisors.card : ℝ) * ((k / d).divisors.card : ℝ) :=
          Finset.sum_le_sum hle
      _ = ∑ x ∈ k.divisorsAntidiagonal, (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) :=
          (Nat.sum_divisorsAntidiagonal
            (fun a b => (a.divisors.card : ℝ) * (b.divisors.card : ℝ))).symm
  calc ∑ k ∈ Ioc 0 N, (k.divisors.card : ℝ) ^ 2
      ≤ ∑ k ∈ Ioc 0 N, ∑ x ∈ k.divisorsAntidiagonal,
          (x.1.divisors.card : ℝ) * (x.2.divisors.card : ℝ) := Finset.sum_le_sum hsq
    _ = ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) * ∑ b ∈ Ioc 0 (N / a), (b.divisors.card : ℝ) := by
        rw [sum_Ioc_antidiagonal_eq N (fun a b => (a.divisors.card : ℝ) * (b.divisors.card : ℝ))]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) *
          (((N / a : ℕ) : ℝ) * (Real.log (N / a : ℕ) + 1)) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (sum_Ioc_divisor_card_le (N / a)) (Nat.cast_nonneg _)
    _ ≤ ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) * (((N : ℝ) / a) * (Real.log N + 1)) := by
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Ioc.mp ha).1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self N a
        have hlog : Real.log (N / a : ℕ) + 1 ≤ Real.log N + 1 := by
          have hpos : 0 < N / a := Nat.div_pos (Finset.mem_Ioc.mp ha).2 (Finset.mem_Ioc.mp ha).1
          linarith [Real.log_le_log (Nat.cast_pos.mpr hpos)
            (Nat.cast_le.mpr (Nat.div_le_self N a))]
        have hpos : 0 < N / a := Nat.div_pos (Finset.mem_Ioc.mp ha).2 (Finset.mem_Ioc.mp ha).1
        have hlog_nn : 0 ≤ Real.log (N / a : ℕ) + 1 := by
          linarith [Real.log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ (N / a : ℕ))]
        exact mul_le_mul hdiv hlog hlog_nn (by positivity)
    _ = (N : ℝ) * (Real.log N + 1) * ∑ a ∈ Ioc 0 N, (a.divisors.card : ℝ) / a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (N : ℝ) * (Real.log N + 1) * (Real.log N + 1) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (sum_Ioc_divisor_card_div_le N) (by positivity)
    _ = (N : ℝ) * (Real.log N + 1) ^ 3 := by ring

/-- Second-moment bound for the von Mangoldt function:
`∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ (Real.log 4 + 4) * N * Real.log N` for `1 ≤ N`. -/
theorem sum_Ioc_vonMangoldt_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ (Real.log 4 + 4) * (N : ℝ) * Real.log N := by
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hsq : ∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ Real.log N * ∑ n ∈ Ioc 0 N, Λ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_pos : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hn_le : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have hlog_n : Real.log n ≤ Real.log N := Real.log_le_log (Nat.cast_pos.mpr hn_pos) hn_le
    rw [sq, mul_comm (Real.log N)]
    exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans hlog_n) vonMangoldt_nonneg
  have hsum : ∑ n ∈ Ioc 0 N, Λ n ≤ (Real.log 4 + 4) * N := by
    have hpsi : ∑ n ∈ Ioc 0 N, Λ n = Chebyshev.psi N := by
      rw [Chebyshev.psi, Nat.floor_natCast]
    rw [hpsi]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  calc ∑ n ∈ Ioc 0 N, Λ n ^ 2
      ≤ Real.log N * ∑ n ∈ Ioc 0 N, Λ n := hsq
    _ ≤ Real.log N * ((Real.log 4 + 4) * N) := mul_le_mul_of_nonneg_left hsum hlog_nonneg
    _ = (Real.log 4 + 4) * (N : ℝ) * Real.log N := by ring

/-- Second-moment bound for `Λ` valid for every `N : ℕ`. -/
theorem sum_Ioc_vonMangoldt_sq_le_all (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n ^ 2 ≤ (Real.log 4 + 4) * (N : ℝ) * (Real.log N + 1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · refine (sum_Ioc_vonMangoldt_sq_le (Nat.one_le_iff_ne_zero.mpr hN)).trans ?_
    gcongr
    linarith

/-- Second-moment bound for Vaughan Type I coefficients:
`∑ m ∈ Ioc 0 M, vaughanVonMangoldtTypeICoeff U V m ^ 2 ≤ M * (log M + 1) ^ 2`. -/
theorem sum_Ioc_vaughanVonMangoldtTypeICoeff_sq_le (U V M : ℕ) :
    ∑ m ∈ Ioc 0 M, vaughanVonMangoldtTypeICoeff U V m ^ 2 ≤
      (M : ℝ) * (Real.log M + 1) ^ 2 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have hlog_nonneg : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM1)
    calc ∑ m ∈ Ioc 0 M, vaughanVonMangoldtTypeICoeff U V m ^ 2
        ≤ ∑ _m ∈ Ioc 0 M, (Real.log M) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [← sq_abs]
          have hm_pos : 0 < m := (Finset.mem_Ioc.mp hm).1
          have hm_le : (m : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Ioc.mp hm).2
          have hlog : Real.log m ≤ Real.log M := Real.log_le_log (Nat.cast_pos.mpr hm_pos) hm_le
          have habs : |vaughanVonMangoldtTypeICoeff U V m| ≤ Real.log M :=
            (abs_vaughanVonMangoldtTypeICoeff_le_log U V m).trans hlog
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (M : ℝ) * (Real.log M) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (Real.log M + 1) ^ 2 := by
          gcongr
          linarith

/-- Second-moment bound for Vaughan Type II coefficients:
`∑ k ∈ Ioc 0 K, vaughanTypeIICoeff V k ^ 2 ≤ K * (log K + 1) ^ 3`. -/
theorem sum_Ioc_vaughanTypeIICoeff_sq_le (V K : ℕ) :
    ∑ k ∈ Ioc 0 K, (vaughanTypeIICoeff (R := ℝ) V k) ^ 2 ≤
      (K : ℝ) * (Real.log K + 1) ^ 3 := by
  calc ∑ k ∈ Ioc 0 K, (vaughanTypeIICoeff (R := ℝ) V k) ^ 2
      ≤ ∑ k ∈ Ioc 0 K, (k.divisors.card : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanTypeIICoeff_le_card_divisors V k) 2
    _ ≤ (K : ℝ) * (Real.log K + 1) ^ 3 := sum_Ioc_divisor_card_sq_le K

private example : ∑ n ∈ Ioc 0 6, n.divisors.card =
    2 * ∑ a ∈ Ioc 0 (Nat.sqrt 6), 6 / a - (Nat.sqrt 6) ^ 2 :=
  sum_Ioc_divisor_card_eq_hyperbola 6

private example : ∑ n ∈ Ioc 0 0, n.divisors.card =
    2 * ∑ a ∈ Ioc 0 (Nat.sqrt 0), 0 / a - (Nat.sqrt 0) ^ 2 :=
  sum_Ioc_divisor_card_eq_hyperbola 0

private example : ∑ n ∈ Ioc 0 0, Λ n ^ 2 ≤
    (Real.log 4 + 4) * ((0 : ℕ) : ℝ) * (Real.log ((0 : ℕ) : ℝ) + 1) :=
  sum_Ioc_vonMangoldt_sq_le_all 0

end Cslib.NumberTheory.VaughanIdentity
