/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.Automata
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Multiplication
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeUnaryPrimitives
import Mathlib.Tactic.Ring

/-!
# Digits of a product as a procedure

The digits of the product of two streams are computed band by band, as in
`Cslib.SignedDigitStream.mulApprox`. A pair of places of band `k` is given by its smaller place `m`,
by the distance `e` of its sum to the last diagonal, and by a side. So all that a saved frame holds
is short compared to the distance of the larger place to the place of the result.
-/

public section

namespace Cslib.StreamArithmetic

open Cslib.SignedDigitStream Finset

/-! ### The pairs of a band -/

/-- The larger place of a pair with the smaller place `m`. -/
@[expose] def otherPlace (s k m e : ℕ) : ℕ := s + bandMargin k - e - m

/-- The data of a pair of places. -/
@[expose] def ValidPair (s k m e : ℕ) (side : Bool) : Prop :=
  e + m ≤ s + bandMargin k ∧ if side then m < otherPlace s k m e else m ≤ otherPlace s k m e

instance (s k m e : ℕ) (side : Bool) : Decidable (ValidPair s k m e side) := by
  unfold ValidPair; infer_instance

/-- The pair of places. -/
@[expose] def placePair (s k m e : ℕ) (side : Bool) : ℕ × ℕ :=
  if side then (otherPlace s k m e, m) else (m, otherPlace s k m e)

/-- The terms of a band. -/
@[expose] def pairTerm (x y : ℕ → ℤ) (s k m e : ℕ) (side : Bool) : ℤ :=
  if ValidPair s k m e side then
    x (placePair s k m e side).1 * y (placePair s k m e side).2 * 2 ^ e else 0

theorem sum_pairTerm (x y : ℕ → ℤ) (s k : ℕ) :
    ∑ m ∈ Ico (bandStart k) (bandEnd k), ∑ e ∈ range (bandMargin k + 4), ∑ side : Bool,
      pairTerm x y s k m e side = bandWindowSum x y s 4 k := by
  let S : Finset ((ℕ × ℕ) × Bool) := ((Ico (bandStart k) (bandEnd k) ×ˢ range (bandMargin k + 4)) ×ˢ
    univ).filter fun q => ValidPair s k q.1.1 q.1.2 q.2
  have hmem (m e : ℕ) (side : Bool) : ((m, e), side) ∈ S ↔ (bandStart k ≤ m ∧ m < bandEnd k) ∧
      e < bandMargin k + 4 ∧ ValidPair s k m e side := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range,
      Finset.mem_univ, and_true, and_assoc]
  have hmem' (i j : ℕ) : (i, j) ∈ bandWindowPairs s 4 k ↔
      (bandStart k ≤ min i j ∧ min i j < bandEnd k ∧ i + j ≤ s + bandMargin k) ∧ s < i + j + 4 := by
    simp only [bandWindowPairs, bandPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hS : ∑ m ∈ Ico (bandStart k) (bandEnd k), ∑ e ∈ range (bandMargin k + 4), ∑ side : Bool,
      pairTerm x y s k m e side = ∑ q ∈ S, x (placePair s k q.1.1 q.1.2 q.2).1 *
        y (placePair s k q.1.1 q.1.2 q.2).2 * 2 ^ q.1.2 := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    rfl
  rw [hS, bandWindowSum]
  refine Finset.sum_bij' (fun q _ => placePair s k q.1.1 q.1.2 q.2)
    (fun p _ => ((min p.1 p.2, s + bandMargin k - (p.1 + p.2)), decide (p.2 < p.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, e⟩, side⟩ h
    rw [hmem] at h
    cases side <;>
      simp only [ValidPair, otherPlace, placePair, Bool.false_eq_true, ↓reduceIte, hmem'] at h ⊢ <;>
      omega
  · rintro ⟨i, j⟩ h
    rw [hmem'] at h
    rw [hmem]
    by_cases hij : j < i
    · simp only [hij, decide_true, ValidPair, otherPlace, ↓reduceIte]; omega
    · simp only [hij, decide_false, ValidPair, otherPlace, Bool.false_eq_true, ↓reduceIte]; omega
  · rintro ⟨⟨m, e⟩, side⟩ h
    rw [hmem] at h
    cases side <;>
      simp only [ValidPair, otherPlace, placePair, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
        decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢ <;> omega
  · rintro ⟨i, j⟩ h
    rw [hmem'] at h
    by_cases hij : j < i
    · simp only [hij, decide_true, placePair, otherPlace, ↓reduceIte, Prod.mk.injEq]; omega
    · simp only [hij, decide_false, placePair, otherPlace, Bool.false_eq_true, ↓reduceIte,
        Prod.mk.injEq]; omega
  · rintro ⟨⟨m, e⟩, side⟩ h
    rw [hmem] at h
    congr 2
    cases side <;>
      simp only [ValidPair, otherPlace, placePair, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

/-! ### The space of the band functions -/

section Budget

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}

/-- The band of a round: the index of the loop, bounded for all parameters. -/
@[expose] def roundBand (s q : ℕ) : ℕ := min q (maxBand s)

theorem bandEnd_eq (k : ℕ) : bandEnd k = 2 ^ k := by cases k <;> rfl

theorem roundBand_le (s q : ℕ) : roundBand s q ≤ s + 18 := by
  have : Nat.log 2 (s + mulBaseMargin) ≤ s + mulBaseMargin := Nat.log_le_self _ _
  simp only [roundBand, maxBand, mulBaseMargin] at *
  omega

theorem two_pow_roundBand_le (s q : ℕ) : 2 ^ roundBand s q ≤ 4 * (s + 16) := by
  have h : 2 ^ Nat.log 2 (s + mulBaseMargin) ≤ s + mulBaseMargin :=
    Nat.pow_log_le_self 2 (by simp [mulBaseMargin])
  have h' : 2 ^ roundBand s q ≤ 2 ^ (Nat.log 2 (s + mulBaseMargin) + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by simp only [roundBand, maxBand]; omega)
  rw [pow_add] at h'
  simp only [mulBaseMargin] at *
  omega

theorem bandMargin_roundBand_le (s q : ℕ) : bandMargin (roundBand s q) ≤ 4 * (s + 16) + 16 := by
  have h := two_pow_roundBand_le s q
  have hlt := bandStart_lt_bandEnd (roundBand s q)
  rw [bandEnd_eq] at hlt
  simp only [bandMargin, mulBaseMargin]
  omega

theorem budget_roundBand {s q : α → ℕ} (hs : ComputableInSpace s enc encNat S)
    (hq : ComputableInSpace q enc encNat S) :
    ComputableInSpace (fun x => roundBand (s x) (q x)) enc encNat S := by
  have hsize := budget_comp_linear natSize (budget_natAdd hs (budget_const 16))
  refine (budget_natMin hq (budget_natAdd hsize (budget_const 1))).of_enc_eq
    fun x => congrArg encNat ?_
  have h : (s x + 16).size = Nat.log 2 (s x + 16) + 1 := by
    refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) _)) ?_
    exact Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))
  simp only [roundBand, maxBand, mulBaseMargin, h]

theorem budget_bandEnd {s q : α → ℕ} (hs : ComputableInSpace s enc encNat S) (hb : s ≼ S)
    (hq : ComputableInSpace q enc encNat S) :
    ComputableInSpace (fun x => bandEnd (roundBand (s x) (q x))) enc encNat S := by
  refine (budget_twoPow (budget_roundBand hs hq) (BigOLe.trans
    (.of_le_linear 1 18 fun x => ?_) hb)).of_enc_eq fun x => by rw [bandEnd_eq]
  have := roundBand_le (s x) (q x)
  omega

theorem budget_bandStart {s q : α → ℕ} (hs : ComputableInSpace s enc encNat S) (hb : s ≼ S)
    (hq : ComputableInSpace q enc encNat S) :
    ComputableInSpace (fun x => bandStart (roundBand (s x) (q x))) enc encNat S := by
  have hk := budget_roundBand hs hq
  refine (budget_ite (budget_natIsZero hk) (budget_const 0)
    (budget_natDiv (budget_bandEnd hs hb hq) (budget_const 2))).of_enc_eq fun x => ?_
  congr 1
  generalize roundBand (s x) (q x) = k
  rcases k with _ | k
  · simp [bandStart]
  · simp [bandStart, bandEnd, pow_succ]

theorem budget_bandMargin {s q : α → ℕ} (hs : ComputableInSpace s enc encNat S) (hb : s ≼ S)
    (hq : ComputableInSpace q enc encNat S) :
    ComputableInSpace (fun x => bandMargin (roundBand (s x) (q x))) enc encNat S :=
  budget_natAdd (budget_const 16) (budget_natDiv (budget_bandStart hs hb hq) (budget_const 4))

end Budget

/-! ### The procedure -/

section Proc

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The parameters of the loops: the place, and an accumulator and an index for each loop. -/
abbrev Par1 : Type := ℕ × ℕ × ℕ
/-- The parameters of the second loop. -/
abbrev Par2 : Type := Par1 × ℕ × ℕ
/-- The parameters of the third loop. -/
abbrev Par3 : Type := Par2 × ℕ × ℕ
/-- The parameters of a round. -/
abbrev Par4 : Type := Par3 × ℕ × ℕ

abbrev encPar1 : Par1 ↪ List Bool := encPair encUnary (encPair encNat encNat)
abbrev encPar2 : Par2 ↪ List Bool := encPair encPar1 (encPair encNat encNat)
abbrev encPar3 : Par3 ↪ List Bool := encPair encPar2 (encPair encNat encNat)
abbrev encPar4 : Par4 ↪ List Bool := encPair encPar3 (encPair encNat encNat)

namespace Par4

variable (c : Par4)

/-- The place. -/
@[expose] def s : ℕ := c.1.1.1.1
/-- The round of the first loop. -/
@[expose] def q : ℕ := c.1.1.1.2.2
/-- The smaller place. -/
@[expose] def m : ℕ := c.1.1.2.2
/-- The distance to the last diagonal. -/
@[expose] def e : ℕ := c.1.2.2
/-- The side. -/
@[expose] def side : Bool := decide (c.2.2 = 1)
/-- The accumulator. -/
@[expose] def acc : ℕ := c.2.1
/-- The band. -/
@[expose] def k : ℕ := roundBand c.s c.q

/-- Whether the parameters are those of a pair. -/
@[expose] def valid : Bool := decide (ValidPair c.s c.k c.m c.e c.side)

/-- The first request. -/
@[expose] def askX : Option (Fin 2 × ℕ) :=
  if c.valid then some (0, (placePair c.s c.k c.m c.e c.side).1) else none

/-- The second request. -/
@[expose] def askY : Option (Fin 2 × ℕ) :=
  if c.valid then some (1, (placePair c.s c.k c.m c.e c.side).2) else none

/-- The accumulator after a term. -/
@[expose] def add (d d' : Dig) : ℕ :=
  if c.valid then ((c.acc + d.val * d'.val * 2 ^ min c.e (bandMargin c.k + 4)) %
    2 ^ (4 + bandMargin c.k) : ℤ).toNat else c.acc

end Par4

section Budget

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {c : α → Par4}

/-- The parameters of a round, and what is computed from them. -/
theorem budget_par4 (hc : ComputableInSpace c enc encPar4 S) :
    ComputableInSpace (fun x => (c x).s) enc encNat S ∧ (fun x => (c x).s) ≼ S ∧
    ComputableInSpace (fun x => (c x).q) enc encNat S ∧
    ComputableInSpace (fun x => (c x).m) enc encNat S ∧
    ComputableInSpace (fun x => (c x).e) enc encNat S ∧
    ComputableInSpace (fun x => (c x).acc) enc encNat S ∧
    ComputableInSpace (fun x => (c x).side) enc encBool S := by
  have hs := hc.fst'.fst'.fst'.fst'
  have hb := hs.length_le
  refine ⟨budget_unaryToNat hs, ?_, hc.fst'.fst'.fst'.snd'.snd', hc.fst'.fst'.snd'.snd',
    hc.fst'.snd'.snd', hc.snd'.fst', budget_natEq hc.snd'.snd' (budget_const 1)⟩
  simpa [Par4.s, BigOLe] using hb

theorem budget_valid (hc : ComputableInSpace c enc encPar4 S) :
    ComputableInSpace (fun x => (c x).valid) enc encBool S ∧
    ComputableInSpace (fun x => otherPlace (c x).s (c x).k (c x).m (c x).e) enc encNat S ∧
    ComputableInSpace (fun x => bandMargin (c x).k) enc encNat S ∧
    (fun x => bandMargin (c x).k) ≼ S := by
  obtain ⟨hs, hb, hq, hm, he, -, hside⟩ := budget_par4 hc
  have hμ := budget_bandMargin hs hb hq
  have hsum := budget_natAdd hs hμ
  have ho := budget_natSub (budget_natSub hsum he) hm
  have h₁ := budget_natLe (budget_natAdd he hm) hsum
  have h₂ := budget_ite hside (budget_natLt hm ho) (budget_natLe hm ho)
  refine ⟨(budget_boolAnd h₁ h₂).of_enc_eq fun x => ?_, ho, hμ,
    BigOLe.trans (.of_le_linear 4 80 fun x => ?_) hb⟩
  · simp only [Par4.valid, ValidPair, otherPlace, Par4.k]
    cases (c x).side <;> simp
  · have := bandMargin_roundBand_le (c x).s (c x).q
    simp only [Par4.k]
    omega

/-- Addition of a term modulo a power of two, in natural numbers. -/
theorem add_emod_toNat (a e w : ℕ) (d d' : ℤ) : ((a + d * d' * 2 ^ e) % 2 ^ w : ℤ).toNat =
    if d * d' < 0 then (a + (2 ^ w - (d * d').natAbs * 2 ^ e % 2 ^ w)) % 2 ^ w
    else (a + (d * d').natAbs * 2 ^ e) % 2 ^ w := by
  have hw : (0 : ℤ) < 2 ^ w := by positivity
  apply Int.ofNat.inj
  change (((a + d * d' * 2 ^ e) % 2 ^ w : ℤ).toNat : ℤ) = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hw.ne')]
  split_ifs with h
  · change _ = (((a + (2 ^ w - (d * d').natAbs * 2 ^ e % 2 ^ w)) % 2 ^ w : ℕ) : ℤ)
    have hlt : (d * d').natAbs * 2 ^ e % 2 ^ w ≤ 2 ^ w := (Nat.mod_lt _ (by positivity)).le
    have habs : |d * d'| = -(d * d') := abs_of_neg h
    push_cast [Nat.cast_sub hlt]
    rw [habs, show (a : ℤ) + (2 ^ w - -(d * d') * 2 ^ e % 2 ^ w) =
      (a - (-(d * d') * 2 ^ e) % 2 ^ w) + 2 ^ w by ring, Int.add_emod_right, Int.sub_emod,
      Int.emod_emod, ← Int.sub_emod]
    congr 1
    ring
  · change _ = (((a + (d * d').natAbs * 2 ^ e) % 2 ^ w : ℕ) : ℤ)
    have habs : |d * d'| = d * d' := abs_of_nonneg (not_lt.1 h)
    push_cast
    rw [habs]

variable {encB : Dig ↪ List Bool}

theorem budget_add {d d' : α → Dig} (hc : ComputableInSpace c enc encPar4 S)
    (hd : ComputableInSpace d enc encB S) (hd' : ComputableInSpace d' enc encB S) :
    ComputableInSpace (fun x => (c x).add (d x) (d' x)) enc encNat S := by
  obtain ⟨-, -, -, -, he, ha, -⟩ := budget_par4 hc
  obtain ⟨hv, -, hμ, hb⟩ := budget_valid hc
  have hw := budget_natAdd (budget_const 4) hμ
  have hdd := budget_prod hd hd'
  have hneg := budget_finite (encC := encBool)
    (fun q : Dig × Dig => decide (q.1.val * q.2.val < 0)) hdd
  have habs := budget_finite (encC := encNat)
    (fun q : Dig × Dig => (q.1.val * q.2.val).natAbs) hdd
  have hb' : (fun x => bandMargin (c x).k + 4) ≼ S :=
    BigOLe.trans (.of_le_linear 1 4 fun x => by omega) hb
  have hpow := budget_twoPow (budget_natMin he (budget_natAdd hμ (budget_const 4)))
    (BigOLe.trans (.of_le fun x => min_le_right _ _) hb')
  have hwpow := budget_twoPow hw (BigOLe.trans (.of_le fun x => by omega) hb')
  have hmul := budget_natMul habs hpow
  refine (budget_ite hv (budget_ite hneg
    (budget_natMod (budget_natAdd ha (budget_natSub hwpow (budget_natMod hmul hwpow))) hwpow)
    (budget_natMod (budget_natAdd ha hmul) hwpow)) ha).of_enc_eq fun x => ?_
  simp only [Par4.add, add_emod_toNat, decide_eq_true_eq]

variable {encQ : Option (Fin 2 × ℕ) ↪ List Bool}

theorem budget_ask (hQ : ComputableInSpace (fun q : Fin 2 × ℕ => some q)
      (encPair (encFinite (Fin 2)) encNat) encQ
        fun q => (encPair (encFinite (Fin 2)) encNat q).length)
    (hc : ComputableInSpace c enc encPar4 S) :
    ComputableInSpace (fun x => (c x).askX) enc encQ S ∧
      ComputableInSpace (fun x => (c x).askY) enc encQ S := by
  obtain ⟨-, -, -, hm, -, -, hside⟩ := budget_par4 hc
  obtain ⟨hv, ho, -, -⟩ := budget_valid hc
  constructor
  · refine (budget_ite hv (budget_comp_linear hQ (budget_prod
      (budget_const (encB := encFinite (Fin 2)) 0) (budget_ite hside ho hm)))
      (budget_const none)).of_enc_eq fun x => ?_
    simp only [Par4.askX, placePair]
    cases (c x).side <;> rfl
  · refine (budget_ite hv (budget_comp_linear hQ (budget_prod
      (budget_const (encB := encFinite (Fin 2)) 1) (budget_ite hside hm ho)))
      (budget_const none)).of_enc_eq fun x => ?_
    simp only [Par4.askY, placePair]
    cases (c x).side <;> rfl

end Budget

variable {encQ : Option (Fin 2 × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : Fin 2 × ℕ => some q) (encPair (encFinite (Fin 2)) encNat) encQ
    fun q => (encPair (encFinite (Fin 2)) encNat q).length)

/-- A round: read two digits and add their term. -/
noncomputable def mulRound : Proc encPar4 encQ encB encNat :=
  (Proc.ask (encR := encB) (fun c => c.askX) (fun x => x.2)
    (budget_ask hQ (budget_id (.refl _))).1 (snd _ _)).seq
    (Proc.ask (fun x => x.1.askY) (fun x => x.1.1.add x.1.2 x.2)
      (budget_ask hQ (fst _ _)).2
      (budget_add (fst _ _).fst' (fst _ _).snd' (snd _ _))) none

/-- The modulus of a band. -/
@[expose] def bandMod (c : Par1) : ℕ := 2 ^ (4 + bandMargin (roundBand c.1 c.2.2))

omit hQ in
theorem add_lt (c : Par4) (d d' : Dig) (h : c.acc < bandMod c.1.1.1) :
    c.add d d' < bandMod c.1.1.1 := by
  rw [Par4.add]
  split_ifs
  · have hw : (0 : ℤ) < 2 ^ (4 + bandMargin c.k) := by positivity
    refine (Int.toNat_lt (Int.emod_nonneg _ hw.ne')).2 ?_
    have := Int.emod_lt_of_pos ((c.acc : ℤ) + d.val * d'.val * 2 ^ min c.e (bandMargin c.k + 4)) hw
    simpa [bandMod, Par4.k, Par4.s, Par4.q] using this
  · exact h

/-- The loop over the sides. -/
noncomputable def mulSide : Proc encPar3 encQ encB encNat :=
  (mulRound encB hQ).forRange none (fun c => c.2.1) (fun _ => 0) (fun _ => 2) (snd _ _).fst'
    (budget_const 0) (budget_const 2) (fun c _ r => c.2.1 < bandMod c.1.1 → r < bandMod c.1.1)
    (fun _ h => h) (fun c r i r' _ _ hr hr' h => by
      obtain ⟨d, -, d', rfl⟩ := hr'
      exact add_lt (c, r, i) d d' (hr h))

/-- The loop over the distances to the last diagonal. -/
noncomputable def mulDiag : Proc encPar2 encQ encB encNat :=
  (mulSide encB hQ).forRange none (fun c => c.2.1) (fun _ => 0)
    (fun c => bandMargin (roundBand c.1.1 c.1.2.2) + 4) (snd _ _).fst' (budget_const 0) (by
      have hs := (fst encPar1 (encPair encNat encNat)).fst'
      exact budget_natAdd (budget_bandMargin (budget_unaryToNat hs)
        (by simpa [BigOLe] using hs.length_le) (fst _ _).snd'.snd') (budget_const 4))
    (fun c _ r => c.2.1 < bandMod c.1 → r < bandMod c.1) (fun _ h => h)
    (fun _ _ _ _ _ _ hr hr' h => hr' (hr h))

/-- The accumulator at the start of a band. -/
@[expose] def bandInit (c : Par1) : ℕ :=
  let k := roundBand c.1 c.2.2
  (c.2.1 / 2 ^ (bandMargin (k + 1) - bandMargin k)) % 2 ^ (4 + bandMargin k)

theorem bandInit_space : ComputableInSpace bandInit encPar1 encNat fun c => (encPar1 c).length := by
  have hs' := fst encUnary (encPair encNat encNat)
  have hs := budget_unaryToNat hs'
  have hb : (fun c : Par1 => c.1) ≼ fun c => (encPar1 c).length := by
    simpa [BigOLe] using hs'.length_le
  have ha := (snd encUnary (encPair encNat encNat)).fst'
  have hq := (snd encUnary (encPair encNat encNat)).snd'
  have hμ := budget_bandMargin hs hb hq
  have hnext := budget_natAdd (budget_const 16) (budget_natDiv (budget_bandEnd hs hb hq)
    (budget_const 4))
  have hshift := budget_natSub hnext hμ
  have hpow := budget_twoPow hshift (BigOLe.trans (.of_le_linear 4 100 fun c => by
    have h := two_pow_roundBand_le c.1 c.2.2
    rw [← bandEnd_eq] at h
    omega) hb)
  refine (budget_natModTwoPow (budget_natDiv ha hpow)
    (budget_natAdd (budget_const 4) hμ)).of_enc_eq fun c => ?_
  simp only [bandInit, bandMargin, mulBaseMargin, bandEnd_eq]
  rfl

/-- The loop over the smaller places of a band. -/
noncomputable def mulBand : Proc encPar1 encQ encB encNat :=
  (mulDiag encB hQ).forRange none bandInit (fun c => bandStart (roundBand c.1 c.2.2))
    (fun c => bandEnd (roundBand c.1 c.2.2)) bandInit_space
    (by
      have hs := fst encUnary (encPair encNat encNat)
      exact budget_bandStart (budget_unaryToNat hs) (by simpa [BigOLe] using hs.length_le)
        (snd _ _).snd')
    (by
      have hs := fst encUnary (encPair encNat encNat)
      exact budget_bandEnd (budget_unaryToNat hs) (by simpa [BigOLe] using hs.length_le)
        (snd _ _).snd')
    (fun c _ r => r < bandMod c) (fun c => Nat.mod_lt _ (by positivity))
    (fun _ _ _ _ _ _ hr hr' => hr' hr)

/-- The loop over the bands, the largest first. -/
noncomputable def mulBands : Proc encUnary encQ encB encNat :=
  (mulBand encB hQ).forDown none (fun _ => 0) maxBand (budget_const 0) (by
      have hs := budget_unaryToNat (budget_id (α := ℕ) (enc := encUnary) (.refl _))
      have hsize := budget_comp_linear natSize (budget_natAdd hs (budget_const 16))
      refine (budget_natAdd hsize (budget_const 1)).of_enc_eq fun s => congrArg encNat ?_
      have h : (s + 16).size = Nat.log 2 (s + 16) + 1 := by
        refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) _)) ?_
        exact Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))
      simp only [maxBand, mulBaseMargin, h])
    (fun _ n r => r < 2 ^ (4 + bandMargin n)) (fun _ => by positivity)
    (fun s r i r' hi _ hr' => by
      have hk : roundBand s i = i := min_eq_left hi.le
      have h : r' < bandMod (s, r, i) := hr'
      rwa [bandMod, hk] at h)

/-- The residue from the result of the bands. -/
def divBase (x : ℕ × ℕ) : ℕ := x.2 / 2 ^ mulBaseMargin

theorem divBase_eq (x : ℕ × ℕ) : divBase x = x.2 / 2 ^ mulBaseMargin := by rfl

theorem divBase_space : ComputableInSpace divBase (encPair encUnary encNat) encNat
    fun q => (encPair encUnary encNat q).length :=
  (budget_natDiv (snd encUnary encNat) (budget_const (2 ^ mulBaseMargin))).of_enc_eq fun x => by
    rw [divBase_eq]

/-- The residue of the approximation of a product at a place. -/
noncomputable def mulRes : Proc encUnary encQ encB encNat :=
  (mulBands encB hQ).map divBase divBase_space

/-- **The procedure of a digit of a product.** -/
noncomputable def mulProc : Proc encUnary encQ encB encB :=
  (mulRes encB hQ).seq (((mulRes encB hQ).comap (encP' := encPair encUnary encNat)
    (fun x => x.1 - 1)
    (budget_comp_linear (of_inO ComputableInDegree.unary_pred.inO_one) (fst _ _))).map
    (fun x => toDig (decodeDiffResidue 4 (x.1.2 % 16 : ℕ) (x.2 % 16 : ℕ) x.1.1)) (by
      have ht := budget_unaryToNat (fst (encPair encUnary encNat) encNat).fst'
      have hr := budget_prod
        (budget_finMod (w := 16) (by norm_num) (fst (encPair encUnary encNat) encNat).snd')
        (budget_finMod (w := 16) (by norm_num) (snd (encPair encUnary encNat) encNat))
      refine (budget_ite (budget_natIsZero ht)
        (budget_finite (encC := encB) (fun q : Fin 16 × Fin 16 =>
          toDig (decodeDiffResidue 4 (q.1.val : ℕ) (q.2.val : ℕ) 0)) hr)
        (budget_finite (encC := encB) (fun q : Fin 16 × Fin 16 =>
          toDig (decodeDiffResidue 4 (q.1.val : ℕ) (q.2.val : ℕ) 1)) hr)).of_enc_eq fun x => ?_
      obtain ⟨⟨t, r⟩, r'⟩ := x
      rcases t with _ | t <;> simp [decodeDiffResidue])) none

/-! ### Correctness -/

section Run

variable (x y : ℕ → Dig)

/-- The result of a round. -/
@[expose] def resRound (c : Par4) : ℕ :=
  c.add (x (placePair c.s c.k c.m c.e c.side).1) (y (placePair c.s c.k c.m c.e c.side).2)

/-- The result of the loop over the sides. -/
@[expose] def resSide (c : Par3) : ℕ :=
  (List.range' 0 (2 - 0)).foldl (fun r i => resRound x y (c, r, i)) c.2.1

/-- The result of the loop over the diagonals. -/
@[expose] def resDiag (c : Par2) : ℕ :=
  (List.range' 0 (bandMargin (roundBand c.1.1 c.1.2.2) + 4 - 0)).foldl
    (fun r i => resSide x y (c, r, i)) c.2.1

/-- The result of a band. -/
@[expose] def resBand (c : Par1) : ℕ :=
  (List.range' (bandStart (roundBand c.1 c.2.2)) (bandEnd (roundBand c.1 c.2.2) -
    bandStart (roundBand c.1 c.2.2))).foldl (fun r i => resDiag x y (c, r, i)) (bandInit c)

/-- The result of all bands. -/
@[expose] def resAll (s : ℕ) : ℕ :=
  (List.range (maxBand s)).reverse.foldl (fun r i => resBand x y (s, r, i)) 0

variable {x y} {σ : Type} {oracle : Option (Fin 2 × ℕ) → σ → Dig × σ} {s : σ}
  (hx : ∀ j, oracle (some (0, j)) s = (x j, s)) (hy : ∀ j, oracle (some (1, j)) s = (y j, s))
  (hn : (oracle none s).2 = s)
include hx hy hn

theorem run_mulRound (c : Par4) :
    ((mulRound encB hQ).script c).run oracle s = (resRound x y c, s) := by
  have hstate : (oracle none s) = ((oracle none s).1, s) := Prod.ext rfl hn
  rw [mulRound]
  by_cases hv : c.valid = true
  · rw [show ((Proc.ask (encR := encB) (fun c : Par4 => c.askX) (fun x => x.2)
      (budget_ask hQ (budget_id (.refl _))).1 (snd _ _)).seq _ none).script c =
      Proc.seqScript none _ _ from rfl, Proc.run_seqScript (r := x (placePair c.s c.k c.m c.e
        c.side).1) (s' := s) _ _ (by
        simp only [Proc.ask, Script.run_ask, Script.run_ret, Par4.askX, hv, ↓reduceIte, hx]) hn]
    simp only [Proc.ask, Script.run_ask, Script.run_ret, Par4.askY, hv, ↓reduceIte, hy, resRound]
  · rw [show ((Proc.ask (encR := encB) (fun c : Par4 => c.askX) (fun x => x.2)
      (budget_ask hQ (budget_id (.refl _))).1 (snd _ _)).seq _ none).script c =
      Proc.seqScript none _ _ from rfl, Proc.run_seqScript (r := (oracle none s).1) (s' := s) _ _
      (by
        simp only [Proc.ask, Script.run_ask,
          Script.run_ret, Par4.askX, hv, Bool.false_eq_true, ↓reduceIte]
        exact hstate) hn]
    simp only [Proc.ask, Script.run_ask,
      Script.run_ret, Par4.askY, hv, Bool.false_eq_true, ↓reduceIte, resRound,
      Par4.add, hn]

theorem run_mulBand (c : Par1) :
    ((mulBand encB hQ).script c).run oracle s = (resBand x y c, s) :=
  Proc.run_forRange hn c fun r i _ _ => Proc.run_forRange hn (c, r, i) fun r' i' _ _ =>
    Proc.run_forRange hn ((c, r, i), r', i') fun r'' i'' _ _ =>
      run_mulRound encB hQ hx hy hn (((c, r, i), r', i'), r'', i'')

theorem run_mulRes (t : ℕ) : ((mulRes encB hQ).script t).run oracle s =
    (resAll x y t / 2 ^ mulBaseMargin, s) := by
  have h : ((mulBands encB hQ).script t).run oracle s = (resAll x y t, s) := by
    rw [mulBands, resAll]
    exact Proc.run_forDown (hi := maxBand) (g := fun r i => resBand x y (t, r, i)) hn t
      fun r i _ => run_mulBand encB hQ hx hy hn (t, r, i)
  rw [mulRes, Proc.script_map, Script.run_bind, Script.run_ret, h, divBase_eq]

omit hx hy hn in
/-- A fold of steps that add a term modulo `W`. -/
theorem fold_add_mod {ι : Type} {W : ℕ} {g : ℕ → ι → ℕ} {f : ι → ℤ} (L : List ι)
    (hg : ∀ r < W, ∀ i ∈ L, g r i < W ∧ (g r i : ℤ) ≡ r + f i [ZMOD W]) (r : ℕ) (hr : r < W) :
    L.foldl g r < W ∧ ((L.foldl g r : ℕ) : ℤ) ≡ r + (L.map f).sum [ZMOD W] := by
  induction L generalizing r with
  | nil => exact ⟨hr, by simp⟩
  | cons i L ih =>
    obtain ⟨h₁, h₂⟩ := hg r hr i List.mem_cons_self
    obtain ⟨h₃, h₄⟩ := ih (fun r hr i hi => hg r hr i (List.mem_cons_of_mem _ hi)) _ h₁
    refine ⟨h₃, h₄.trans ?_⟩
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact Int.ModEq.add_right _ h₂

omit hx hy hn in
theorem sum_map_range' (f : ℕ → ℤ) (lo n : ℕ) :
    ((List.range' lo n).map f).sum = ∑ i ∈ Ico lo (lo + n), f i := by
  induction n generalizing lo with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, show lo + (n + 1) = lo + 1 + n by omega,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : lo < lo + 1 + n)]

omit hx hy hn in
theorem resRound_spec (c : Par4) (he : c.e < bandMargin c.k + 4)
    (ha : c.acc < 2 ^ (4 + bandMargin c.k)) :
    resRound x y c < 2 ^ (4 + bandMargin c.k) ∧ (resRound x y c : ℤ) ≡ c.acc +
      pairTerm (fun j => (x j).val) (fun j => (y j).val) c.s c.k c.m c.e c.side
        [ZMOD (2 ^ (4 + bandMargin c.k) : ℕ)] := by
  have hw : (0 : ℤ) < 2 ^ (4 + bandMargin c.k) := by positivity
  rw [resRound, Par4.add, min_eq_left (by omega), pairTerm]
  by_cases hv : ValidPair c.s c.k c.m c.e c.side
  · have hv' : c.valid = true := decide_eq_true hv
    rw [ite_eq_left hv', ite_eq_left hv]
    have hnn := Int.emod_nonneg ((c.acc : ℤ) + (x (placePair c.s c.k c.m c.e c.side).1).val *
      (y (placePair c.s c.k c.m c.e c.side).2).val * 2 ^ c.e) hw.ne'
    have hlt := Int.emod_lt_of_pos ((c.acc : ℤ) + (x (placePair c.s c.k c.m c.e c.side).1).val *
      (y (placePair c.s c.k c.m c.e c.side).2).val * 2 ^ c.e) hw
    refine ⟨?_, ?_⟩
    · refine (Int.toNat_lt hnn).2 ?_
      push_cast
      exact hlt
    · rw [Int.toNat_of_nonneg hnn]
      push_cast
      exact Int.mod_modEq _ _
  · have hv' : ¬c.valid = true := by simpa [Par4.valid] using hv
    rw [ite_eq_right hv', ite_eq_right hv, add_zero]
    exact ⟨ha, rfl⟩

omit hx hy hn in
theorem resSide_spec (c : Par3) (he : c.2.2 < bandMargin (roundBand c.1.1.1 c.1.1.2.2) + 4)
    (ha : c.2.1 < 2 ^ (4 + bandMargin (roundBand c.1.1.1 c.1.1.2.2))) :
    resSide x y c < 2 ^ (4 + bandMargin (roundBand c.1.1.1 c.1.1.2.2)) ∧
    (resSide x y c : ℤ) ≡ c.2.1 + ∑ side : Bool, pairTerm (fun j => (x j).val)
      (fun j => (y j).val) c.1.1.1 (roundBand c.1.1.1 c.1.1.2.2) c.1.2.2 c.2.2 side
        [ZMOD (2 ^ (4 + bandMargin (roundBand c.1.1.1 c.1.1.2.2)) : ℕ)] := by
  have h := fold_add_mod (W := 2 ^ (4 + bandMargin (roundBand c.1.1.1 c.1.1.2.2)))
    (g := fun r i => resRound x y (c, r, i))
    (f := fun i => pairTerm (fun j => (x j).val) (fun j => (y j).val) c.1.1.1
      (roundBand c.1.1.1 c.1.1.2.2) c.1.2.2 c.2.2 (decide (i = 1))) (List.range' 0 (2 - 0))
    (fun r hr i _ => resRound_spec (x := x) (y := y) (c, r, i) he hr) c.2.1 ha
  refine ⟨h.1, h.2.trans ?_⟩
  simp [List.range', add_comm]

omit hx hy hn in
theorem resDiag_spec (c : Par2)
    (ha : c.2.1 < 2 ^ (4 + bandMargin (roundBand c.1.1 c.1.2.2))) :
    resDiag x y c < 2 ^ (4 + bandMargin (roundBand c.1.1 c.1.2.2)) ∧
    (resDiag x y c : ℤ) ≡ c.2.1 + ∑ e ∈ range (bandMargin (roundBand c.1.1 c.1.2.2) + 4),
      ∑ side : Bool, pairTerm (fun j => (x j).val) (fun j => (y j).val) c.1.1
        (roundBand c.1.1 c.1.2.2) c.2.2 e side
          [ZMOD (2 ^ (4 + bandMargin (roundBand c.1.1 c.1.2.2)) : ℕ)] := by
  have h := fold_add_mod (W := 2 ^ (4 + bandMargin (roundBand c.1.1 c.1.2.2)))
    (g := fun r i => resSide x y (c, r, i))
    (f := fun e => ∑ side : Bool, pairTerm (fun j => (x j).val) (fun j => (y j).val) c.1.1
      (roundBand c.1.1 c.1.2.2) c.2.2 e side)
    (List.range' 0 (bandMargin (roundBand c.1.1 c.1.2.2) + 4 - 0))
    (fun r hr i hi => resSide_spec (x := x) (y := y) (c, r, i)
      (by rw [List.mem_range'_1] at hi; dsimp only; omega) hr) c.2.1 ha
  rw [sum_map_range', Nat.sub_zero, Nat.zero_add, ← Finset.range_eq_Ico] at h
  exact h

omit hx hy hn in
theorem bandInit_lt (c : Par1) : bandInit c < 2 ^ (4 + bandMargin (roundBand c.1 c.2.2)) :=
  Nat.mod_lt _ (by positivity)

omit hx hy hn in
theorem resBand_spec (c : Par1) : (resBand x y c : ℤ) =
    (bandWindowSum (fun j => (x j).val) (fun j => (y j).val) c.1 4 (roundBand c.1 c.2.2) +
      (c.2.1 : ℤ) / 2 ^ (bandMargin (roundBand c.1 c.2.2 + 1) - bandMargin (roundBand c.1 c.2.2))) %
      2 ^ (4 + bandMargin (roundBand c.1 c.2.2)) := by
  have h := fold_add_mod (W := 2 ^ (4 + bandMargin (roundBand c.1 c.2.2)))
    (g := fun r i => resDiag x y (c, r, i))
    (f := fun m => ∑ e ∈ range (bandMargin (roundBand c.1 c.2.2) + 4), ∑ side : Bool,
      pairTerm (fun j => (x j).val) (fun j => (y j).val) c.1 (roundBand c.1 c.2.2) m e side)
    (List.range' (bandStart (roundBand c.1 c.2.2)) (bandEnd (roundBand c.1 c.2.2) -
      bandStart (roundBand c.1 c.2.2)))
    (fun r hr i _ => resDiag_spec (x := x) (y := y) (c, r, i) hr) (bandInit c) (bandInit_lt c)
  rw [sum_map_range', Nat.add_sub_cancel' (bandStart_lt_bandEnd _).le, sum_pairTerm] at h
  have hb : resBand x y c = (List.range' (bandStart (roundBand c.1 c.2.2))
    (bandEnd (roundBand c.1 c.2.2) - bandStart (roundBand c.1 c.2.2))).foldl
      (fun r i => resDiag x y (c, r, i)) (bandInit c) := rfl
  rw [← hb] at h
  have hlt : ((resBand x y c : ℕ) : ℤ) < (2 ^ (4 + bandMargin (roundBand c.1 c.2.2)) : ℕ) := by
    exact_mod_cast h.1
  rw [← Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt, h.2]
  push_cast
  rw [bandInit]
  push_cast
  rw [add_comm, Int.add_emod, Int.emod_emod, ← Int.add_emod]

omit hx hy hn in
theorem resAll_eq (t : ℕ) : (resAll x y t : ℤ) =
    bandFoldMod (fun j => (x j).val) (fun j => (y j).val) t 4 (maxBand t) := by
  have h (n : ℕ) (hn : n ≤ maxBand t) :
      ((((List.range (maxBand t)).reverse.take n).foldl (fun r i => resBand x y (t, r, i)) 0 : ℕ) :
        ℤ) = bandFoldMod (fun j => (x j).val) (fun j => (y j).val) t 4 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.take_add_one, List.foldl_append, List.getElem?_reverse (by simpa using hn),
        List.length_range, List.getElem?_range (by omega), Option.toList_some, List.foldl_cons,
        List.foldl_nil, resBand_spec, bandFoldMod]
      dsimp only
      rw [ih (by omega), show maxBand t - 1 - n = maxBand t - (n + 1) by omega,
        show roundBand t (maxBand t - (n + 1)) = maxBand t - (n + 1) from min_eq_left (by omega)]
  have h' := h (maxBand t) le_rfl
  rwa [List.take_of_length_le (by simp)] at h'

omit hx hy hn in
/-- The result is the residue of the approximation of the product. -/
theorem resAll_div (t : ℕ) : ((resAll x y t / 2 ^ mulBaseMargin : ℕ) : ℤ) =
    mulApprox (fun j => (x j).val) (fun j => (y j).val) t % 16 := by
  have h := mulResidue_eq_mulApprox_emod (fun j => (x j).val) (fun j => (y j).val) t 4
  rw [Int.natCast_ediv, resAll_eq]
  push_cast
  exact h

/-- **The procedure of a product**: its digits are those of the approximation. -/
theorem run_mulProc (t : ℕ)
    (hv : |(streamVal fun j => (x j).val) * streamVal fun j => (y j).val| ≤ 1) :
    ((mulProc encB hQ).script t).run oracle s =
      (toDig (diffDigit (mulApprox (fun j => (x j).val) (fun j => (y j).val)) t), s) := by
  have hN := mulApprox_isScaledApprox (isSignedStream_val x) (isSignedStream_val y)
  rw [mulProc, Proc.script_seq, Proc.run_seqScript _ _ (run_mulRes encB hQ hx hy hn t) hn,
    Proc.script_map, Script.run_bind,
      Script.run_ret, Proc.script_comap, run_mulRes encB hQ hx hy hn]
  refine Prod.ext (congrArg toDig ?_) rfl
  rw [← decodeDiffResidue_eq_diffDigit (q := 4) le_rfl hv hN t]
  push_cast
  rw [show ((resAll x y t : ℤ) / 2 ^ mulBaseMargin) =
      mulApprox (fun j => (x j).val) (fun j => (y j).val) t % 16 by
    rw [← resAll_div]; push_cast; rfl,
    show ((resAll x y (t - 1) : ℤ) / 2 ^ mulBaseMargin) =
      mulApprox (fun j => (x j).val) (fun j => (y j).val) (t - 1) % 16 by
    rw [← resAll_div]; push_cast; rfl]
  simp

end Run

/-! ### The saved frames -/

section Saves

theorem length_encNat_le_of_lt {r n : ℕ} (h : r < 2 ^ n) : (encNat r).length ≤ n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le.2 h

/-- A frame that a round saves at a request of a digit, and the place. -/
theorem saves_mulRound {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : Par4}
    {z : (mulRound encB hQ).Z} {i : Fin 2} {j : ℕ}
    (h : (mulRound encB hQ).Saves c z (some (i, j))) :
    ((mulRound encB hQ).enc z).length ≤ 2 * b + 3 ∧ c.e + c.m ≤ c.s + bandMargin c.k ∧
      j ≤ otherPlace c.s c.k c.m c.e := by
  have hX {j : ℕ} (h : some (i, j) = c.askX) : c.e + c.m ≤ c.s + bandMargin c.k ∧
      j ≤ otherPlace c.s c.k c.m c.e := by
    rw [Par4.askX] at h
    split_ifs at h with hv
    have hv' : ValidPair c.s c.k c.m c.e c.side := of_decide_eq_true hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨hv'.1, ?_⟩
    have h₂ := hv'.2
    rw [placePair]
    split_ifs at h₂ ⊢
    · exact le_rfl
    · exact h₂
  have hY {j : ℕ} (h : some (i, j) = c.askY) : c.e + c.m ≤ c.s + bandMargin c.k ∧
      j ≤ otherPlace c.s c.k c.m c.e := by
    rw [Par4.askY] at h
    split_ifs at h with hv
    have hv' : ValidPair c.s c.k c.m c.e c.side := of_decide_eq_true hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨hv'.1, ?_⟩
    have h₂ := hv'.2
    rw [placePair]
    split_ifs at h₂ ⊢
    · exact h₂.le
    · exact le_rfl
  have henc₁ : ∀ z : Unit, (encSum encUnit (encPair encB (encOption encUnit))
      (Sum.inl z : Unit ⊕ Dig × Option Unit)).length ≤ 2 * b + 3 := by
    intro z
    rw [encSum_inl, List.length_cons]
    have : (encUnit z).length = 0 := rfl
    omega
  have henc₂ : ∀ (d : Dig) (z : Unit), (encSum encUnit (encPair encB (encOption encUnit))
      (Sum.inr (d, some z) : Unit ⊕ Dig × Option Unit)).length ≤ 2 * b + 3 := by
    intro d z
    rw [encSum_inr, List.length_cons, length_encPair]
    have := hB d
    have : (encOption encUnit (some z)).length = 1 := rfl
    dsimp only
    omega
  rcases z with z | ⟨d, o⟩
  · exact ⟨henc₁ z, hX h⟩
  · obtain ⟨-, ⟨-, h⟩ | ⟨z', hz', h⟩⟩ := h
    · exact absurd h (by simp)
    · obtain rfl : o = some z' := hz'
      exact ⟨henc₂ d z', hY h⟩

/-- **The length of the frames that a product saves** at a request of a digit is linear in the
distance of its place to that of the result. -/
theorem length_mulBands_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {t : ℕ}
    {z : (mulBands encB hQ).Z} {i : Fin 2} {j : ℕ}
    (h : (mulBands encB hQ).Saves t z (some (i, j))) :
    ((mulBands encB hQ).enc z).length ≤ 20 * (t + 16 - j) + 2 * b + 400 := by
  obtain ⟨r₀, k, z₁, hk, hr₀, h, hz⟩ := Proc.saves_forDown h (by simp)
  obtain ⟨r₁, m, z₂, hm, -, hr₁, h, hz₁⟩ := Proc.saves_forRange h (by simp)
  obtain ⟨r₂, e, z₃, -, -, hr₂, h, hz₂⟩ := Proc.saves_forRange h (by simp)
  obtain ⟨r₃, c, z₄, -, hc, hr₃, h, hz₃⟩ := Proc.saves_forRange h (by simp)
  obtain ⟨hz₄, hsum, hj⟩ := saves_mulRound encB hQ hB h
  have hkb : roundBand t k = k := min_eq_left hk.le
  have hr₁' : r₁ < 2 ^ (4 + bandMargin k) := by rw [← hkb]; exact hr₁
  have hr₂' : r₂ < 2 ^ (4 + bandMargin k) := by rw [← hkb]; exact hr₂ hr₁
  have hr₃' : r₃ < 2 ^ (4 + bandMargin k) := by rw [← hkb]; exact hr₃ (hr₂ hr₁)
  have h₀ := length_encNat_le_of_lt hr₀
  have h₁ := length_encNat_le_of_lt hr₁'
  have h₂ := length_encNat_le_of_lt hr₂'
  have h₃ := length_encNat_le_of_lt hr₃'
  have hke := length_encNat_le_self k
  have hme := length_encNat_le_self m
  have hee := length_encNat_le_self e
  have hce := length_encNat_le_self c
  have hm' : bandStart k ≤ m := by rw [← hkb]; exact hm
  have hpow : 2 ^ k ≤ 2 * bandStart k + 1 := by
    rcases k with _ | k
    · simp [bandStart]
    · simp [bandStart, pow_succ]; omega
  have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
  have hμ : bandMargin k = 16 + bandStart k / 4 := rfl
  have hμ' : bandMargin (k + 1) = 16 + 2 ^ k / 4 := rfl
  have hs : Par4.k (((((t, r₀, k), r₁, m), r₂, e), r₃, c) : Par4) = k := hkb
  rw [hs] at hsum hj
  simp only [Par4.e, Par4.m, Par4.s, otherPlace] at hsum hj
  have hc' : c < 2 := hc
  clear hr₀ hr₁ hr₂ hr₃ hr₁' hr₂' hr₃' hc h hm hs hkb hk
  rw [hμ] at h₁ h₂ h₃ hsum hj
  rw [hμ'] at h₀
  have hT : e + m ≤ (t + 16 - j) + bandStart k / 4 := by omega
  generalize t + 16 - j = T at *
  generalize bandStart k = B at *
  generalize 2 ^ k = X at *
  have e₀ : ((mulBands encB hQ).enc z).length = 4 * (encNat r₀).length + 2 * (encNat k).length +
    ((mulBand encB hQ).enc z₁).length + 5 := hz
  have e₁ : ((mulBand encB hQ).enc z₁).length = 4 * (encNat r₁).length + 2 * (encNat m).length +
    ((mulDiag encB hQ).enc z₂).length + 5 := hz₁
  have e₂ : ((mulDiag encB hQ).enc z₂).length = 4 * (encNat r₂).length + 2 * (encNat e).length +
    ((mulSide encB hQ).enc z₃).length + 5 := hz₂
  have e₃ : ((mulSide encB hQ).enc z₃).length = 4 * (encNat r₃).length + 2 * (encNat c).length +
    ((mulRound encB hQ).enc z₄).length + 5 := hz₃
  clear hz hz₁ hz₂ hz₃
  omega

/-- **The length of the frames that the procedure of a product saves** at a request of a digit. -/
theorem length_mulProc_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {t : ℕ}
    {z : (mulProc encB hQ).Z} {i : Fin 2} {j : ℕ}
    (h : (mulProc encB hQ).Saves t z (some (i, j))) :
    ((mulProc encB hQ).enc z).length ≤ 20 * (t + 16 - j) + 2 * b + 500 := by
  have henc₁ : ∀ z : (mulRes encB hQ).Z, ((mulProc encB hQ).enc (Sum.inl z)).length =
      ((mulBands encB hQ).enc z).length + 1 := fun z => by
    change (encSum _ _ (Sum.inl z)).length = _
    rw [encSum_inl, List.length_cons]
    rfl
  have henc₂ : ∀ (r : ℕ) (z : (mulBands encB hQ).Z),
      ((mulProc encB hQ).enc (Sum.inr (r, some z))).length =
        2 * (encNat r).length + ((mulBands encB hQ).enc z).length + 3 := by
    have h : ∀ (r : ℕ) (z : (mulBands encB hQ).Z),
        (encSum (mulBands encB hQ).enc (encPair encNat (encOption (mulBands encB hQ).enc))
          (Sum.inr (r, some z))).length =
          2 * (encNat r).length + ((mulBands encB hQ).enc z).length + 3 := fun r z => by
      rw [encSum_inr, List.length_cons, length_encPair, encOption_some, List.length_cons]
      dsimp only
      omega
    exact h
  rcases z with z | ⟨r, o⟩
  · have hz := length_mulBands_le encB hQ hB (t := t) (z := z) (i := i) (j := j) h
    refine (henc₁ z).le.trans ?_
    omega
  · obtain ⟨⟨r', hr', hr⟩, ⟨-, h⟩ | ⟨z, hz, h⟩⟩ := h
    · exact absurd h (by simp)
    · obtain rfl : o = some z := hz
      have hz := length_mulBands_le encB hQ hB (t := t - 1) (z := z) (i := i) (j := j) h
      have hr₀ : r < 2 ^ 20 := by
        have h₁ : r' < 2 ^ (4 + bandMargin 0) := hr'
        have h₂ : r = r' / 2 ^ mulBaseMargin := hr
        rw [h₂]
        exact (Nat.div_le_self _ _).trans_lt h₁
      have hrl := length_encNat_le_of_lt hr₀
      refine (henc₂ r z).le.trans ?_
      omega

end Saves

end Proc

end Cslib.StreamArithmetic
