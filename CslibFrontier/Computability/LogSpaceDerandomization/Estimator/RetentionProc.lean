/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Floors
public import CslibFrontier.Computability.StreamArithmetic.RankProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcAnswer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import Mathlib.Tactic.Linarith

/-!
# Signed-digit comparisons for retaining row candidates

The retention comparison reads prefixes of the normalized entry size and the normalized
threshold shifted by half the floor. When the units of the streams grow at most exponentially
in the group slack, the required prefix length grows linearly in that slack.

## Main definitions

* `retentionPlace`: the last digit needed to make the comparison.
* `retentionProc`: guard a buffered prefix comparison by the representative test.

## Main results

* `retentionProc_tests`: the buffered comparison gives sound and complete retention tests.
* `retentionProc_saves`: the requests and saved frames of a retention test.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Last place read by the test. The stream unit is at most `2 ^ (a + v*d)`, and the sensitivity
scale is at least `1 / 2^e`. -/
@[expose] def retentionPlace (a v e d : ℕ) : ℕ :=
  a + e + 6 + (v + 10) * d

open Classical in
/-- Keep a representative when its size prefix strictly exceeds the buffered cutoff prefix. -/
@[expose] noncomputable def retentionDecision (place : ℕ) (representative : Bool)
    (size cutoff : ℕ → Dig) : Bool :=
  representative && decide (streamPrefix (fun j => (cutoff j).val) place <
    streamPrefix (fun j => (size j).val) place)

private theorem retention_tail_le {U η : ℝ} {a v e g j : ℕ}
    (hU : U ≤ 2 ^ (a + v * dyadicSlack g j)) (hη : 1 / 2 ^ e ≤ η) :
    U * (6 / 2 ^ retentionPlace a v e (dyadicSlack g j)) ≤ dyadicFloor η g j / 8 := by
  let d := dyadicSlack g j
  have h : retentionPlace a v e d = (a + v * d) + (e + 10 * d) + 6 := by
    unfold retentionPlace
    rw [Nat.add_mul]
    omega
  have h₁ : (2 : ℝ) ^ (a + v * d) * (6 / 2 ^ retentionPlace a v e d) =
      (6 / 64) * (1 / (2 : ℝ) ^ e * (1 / 1024) ^ d) := by
    rw [h, pow_add (2 : ℝ) _ 6, pow_add (2 : ℝ) (a + v * d) (e + 10 * d),
      pow_add (2 : ℝ) e (10 * d), pow_mul (2 : ℝ) 10 d]
    simp only [div_eq_mul_inv, one_mul, inv_pow]
    norm_num
    field_simp
    ring
  calc
    U * (6 / 2 ^ retentionPlace a v e d) ≤
      2 ^ (a + v * d) * (6 / 2 ^ retentionPlace a v e d) :=
        mul_le_mul_of_nonneg_right hU (by positivity)
    _ = (6 / 64) * (1 / 2 ^ e * (1 / 1024) ^ d) := h₁
    _ ≤ (1 / 8) * (η * (1 / 1024) ^ d) :=
      mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hη (by positivity))
        (by positivity) (by norm_num)
    _ = dyadicFloor η g j / 8 := by
      simp only [dyadicFloor, div_eq_mul_inv, one_mul]
      ac_rfl

section Comparison

variable {encQ : Option (ℕ × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
    fun q => (encPair encNat encNat q).length)

/-- Compare the normalized entry size (operand zero) to the normalized buffered threshold
(operand one). The input is the group slack, encoded in binary. -/
private noncomputable def retentionCmpProc (a v e : ℕ) : Proc encNat encQ encB encBool :=
  ((cmpProc encB hQ).comap (fun d => (retentionPlace a v e d, some 0, some 1))
    (budget_prod (budget_natAdd (budget_const (a + e + 6))
      (budget_natMul (budget_const (v + 10)) (budget_id (.refl _))))
      (budget_const (some 0, some 1)))).map
    (fun p => decide (0 < p.2.val))
    (budget_finite (encC := encBool) (fun c : Cmp => decide (0 < c.val))
      (snd encNat (encFinite Cmp)))

variable {S : Type} {oracle : Option (ℕ × ℕ) → S → Dig × S} {s : S}

open Classical in
/-- The comparison returns true exactly for a strictly greater size prefix. It preserves the
shared state when the digit requests and the no-op do. -/
private theorem run_retentionCmpProc (a v e d : ℕ) (size cutoff : ℕ → Dig)
    (hsize : ∀ j ≤ retentionPlace a v e d, oracle (some (0, j)) s = (size j, s))
    (hcutoff : ∀ j ≤ retentionPlace a v e d, oracle (some (1, j)) s = (cutoff j, s))
    (hn : (oracle none s).2 = s) :
    ((retentionCmpProc encB hQ a v e).script d).run oracle s =
      (decide (streamPrefix (fun j => (cutoff j).val) (retentionPlace a v e d) <
        streamPrefix (fun j => (size j).val) (retentionPlace a v e d)), s) := by
  classical
  let x (i : ℕ) := if i = 0 then size else cutoff
  have hc := run_cmpProc encB hQ (c := (retentionPlace a v e d, some 0, some 1))
    (x := x) (oracle := oracle) (s := s) (by
      intro i j hj hi
      simp only [Option.some.injEq] at hi
      rcases hi with rfl | rfl
      · simpa [x] using hsize j hj
      · simpa [x] using hcutoff j hj) hn
  rw [retentionCmpProc, Proc.script_map, Proc.script_comap, Script.run_bind, hc]
  simp [Script.run_ret, optStream, x,
    cmpPrefix_pos_iff (isSignedStream_val _) (isSignedStream_val _)]

/-- The comparator saves only the two operand indices and places at most the calculated
precision. For fixed calibration constants and digit encoding, its retained frame length
is linear in positive group slack. -/
private theorem retentionCmpProc_saves (a v e : ℕ) :
    ∃ C : ℕ, ∀ {d : ℕ} {z : (retentionCmpProc encB hQ a v e).Z} {q : Option (ℕ × ℕ)},
      0 < d → (retentionCmpProc encB hQ a v e).Saves d z q →
      ((retentionCmpProc encB hQ a v e).enc z).length ≤ C * d ∧
        (q = none ∨ ∃ i j, q = some (i, j) ∧ (i = 0 ∨ i = 1) ∧
          j ≤ retentionPlace a v e d) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ k : Dig, (encB k).length ≤ b := by
    classical
    let _ := Fintype.ofFinite Dig
    exact ⟨Finset.univ.sup (fun k : Dig => (encB k).length),
      fun k => Finset.le_sup (f := fun k : Dig => (encB k).length) (Finset.mem_univ k)⟩
  let A := a + e + 6
  let B := v + 10
  let C := 4 * Nat.card Cmp + 2 * b + 20
  refine ⟨2 * (A + B) + C, fun {d z q} hd h => ?_⟩
  have hframe := length_cmpProc_frame_le encB hQ hb
    (c := (retentionPlace a v e d, some 0, some 1)) h
  have hplace : retentionPlace a v e d ≤ (A + B) * d := by
    change A + B * d ≤ (A + B) * d
    rw [Nat.add_mul A B d]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hd) _
  have hbits := (length_encNat_le_self (retentionPlace a v e d)).trans hplace
  refine ⟨?_, ?_⟩
  · have hframe' : ((retentionCmpProc encB hQ a v e).enc z).length ≤
        2 * (encNat (retentionPlace a v e d)).length + C := by
      change ((retentionCmpProc encB hQ a v e).enc z).length ≤
        2 * (encNat (retentionPlace a v e d)).length + 4 * Nat.card Cmp + 2 * b + 20 at hframe
      dsimp only [C]
      omega
    calc
      _ ≤ _ := hframe'
      _ ≤ 2 * ((A + B) * d) + C * d :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hbits) (Nat.le_mul_of_pos_right _ hd)
      _ = _ := by rw [Nat.add_mul (2 * (A + B)) C d, Nat.mul_assoc 2 (A + B) d]
  · cases q with
    | none => exact .inl rfl
    | some q =>
      obtain ⟨i, j⟩ := q
      obtain ⟨-, hj, hi⟩ := length_cmpProc_le encB hQ hb
        (c := (retentionPlace a v e d, some 0, some 1)) h
      exact .inr ⟨i, j, rfl, by simpa [eq_comm] using hi, hj⟩

end Comparison

/-! ### The representative guard -/

/-- A tag for the representative test, or a right tag followed by a comparison request. -/
abbrev encRetentionRequest {encQ : Option (ℕ × ℕ) ↪ List Bool} :
    Unit ⊕ Option (ℕ × ℕ) ↪ List Bool := encSum encUnit encQ

/-- A tag followed by the representative bit or by a signed digit. -/
abbrev encRetentionAnswer (encB : Dig ↪ List Bool) :
    Bool ⊕ Dig ↪ List Bool := encSum encBool encB

section Guard

variable {encQ : Option (ℕ × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
    fun q => (encPair encNat encNat q).length)

private def representativeRequest :
    Proc encNat (encRetentionRequest (encQ := encQ)) (encRetentionAnswer encB) encBool :=
  Proc.ask (fun _ => .inl ()) (fun input => input.2.elim id fun _ => false)
    (budget_const _) (budget_comp_linear (sumElim (budget_id (.refl _)) (budget_const false))
      (snd encNat (encRetentionAnswer encB)))

private noncomputable def guardedRetentionCmp (a v e : ℕ) :
    Proc (encPair encNat encBool) (encRetentionRequest (encQ := encQ))
      (encRetentionAnswer encB) encBool :=
  let k : Proc encNat (encRetentionRequest (encQ := encQ)) encB encBool :=
    (retentionCmpProc encB hQ a v e).mapAsk (fun (_, req) => Sum.inr req)
      (budget_sumInr (snd encNat encQ))
  let p := k.mapAns (Sum.elim (fun _ => zeroDig) id)
    (sumElim (budget_const zeroDig) (budget_id (.refl _)))
  (p.comap Prod.fst (fst encNat encBool)).guard (enabled := Prod.snd) false (snd encNat encBool)

/-- Keep a candidate only if its representative test and its buffered comparison pass.
The candidate number is inherited by the subordinate requests. -/
noncomputable def retentionProc (a v e : ℕ) :
    Proc encNat (encRetentionRequest (encQ := encQ)) (encRetentionAnswer encB) encBool :=
  (representativeRequest encB).seq (guardedRetentionCmp encB hQ a v e) (.inr none)

variable {S : Type} {oracle : (Unit ⊕ Option (ℕ × ℕ)) → S → (Bool ⊕ Dig) × S} {s : S}

open Classical in
/-- The retention procedure preserves the state. If the representative test fails,
no digit answers are needed. -/
theorem run_retentionProc (a v e d : ℕ) (representative : Bool) (size cutoff : ℕ → Dig)
    (hr : oracle (.inl ()) s = (.inl representative, s))
    (hsize : representative → ∀ j ≤ retentionPlace a v e d,
      oracle (.inr (some (0, j))) s = (.inr (size j), s))
    (hcutoff : representative → ∀ j ≤ retentionPlace a v e d,
      oracle (.inr (some (1, j))) s = (.inr (cutoff j), s))
    (hn : (oracle (.inr none) s).2 = s) :
    ((retentionProc encB hQ a v e).script d).run oracle s =
      (retentionDecision (retentionPlace a v e d) representative size cutoff, s) := by
  unfold retentionDecision
  have hfirst : ((representativeRequest (encQ := encQ) encB).script d).run oracle s =
      (representative, s) := by
    rw [representativeRequest, Proc.run_ask, hr]
    rfl
  rw [retentionProc, Proc.script_seq, Proc.run_seqScript _ _ hfirst hn,
    guardedRetentionCmp, Proc.run_guard]
  by_cases h : representative
  · let read (q : Unit ⊕ Option (ℕ × ℕ)) (t : S) :=
      let r := oracle q t
      (r.1.elim (fun _ => zeroDig) id, r.2)
    let doRead (q : Option (ℕ × ℕ)) (t : S) := read (.inr q) t
    simp only [h, ↓reduceIte, Bool.true_and, Proc.script_comap]
    rw [Proc.run_mapAns _ _ (oracle := read) (fun _ _ => rfl)]
    change (((retentionCmpProc encB hQ a v e).script d).mapAsk Sum.inr).run read s = _
    rw [Proc.run_mapAsk Sum.inr _ (oracle := doRead) (oracle' := read) (fun _ _ => rfl) s]
    exact run_retentionCmpProc encB hQ a v e d size cutoff
      (fun j hj => by simp [doRead, read, hsize h j hj])
      (fun j hj => by simp [doRead, read, hcutoff h j hj]) hn
  · simp [h]

/-- The saved frames of a guarded retention test are linear in the slack. Its requests are the
representative test, the no-op, or one of the two operands at an allowed digit place. -/
theorem retentionProc_saves (a v e : ℕ) :
    ∃ C : ℕ, ∀ {d : ℕ} {z : (retentionProc encB hQ a v e).Z}
      {q : Unit ⊕ Option (ℕ × ℕ)}, 0 < d → (retentionProc encB hQ a v e).Saves d z q →
      ((retentionProc encB hQ a v e).enc z).length ≤ C * d ∧
        (q = .inl () ∨ q = .inr none ∨ ∃ i j, q = .inr (some (i, j)) ∧ (i = 0 ∨ i = 1) ∧
          j ≤ retentionPlace a v e d) := by
  obtain ⟨C, hC⟩ := retentionCmpProc_saves encB hQ a v e
  refine ⟨C + 5, fun {d z q} hd h => ?_⟩
  have hconst : 5 ≤ 5 * d := Nat.le_mul_of_pos_right _ hd
  rcases Proc.saves_seq h with ⟨z', hr, hlen⟩ | ⟨b, -, hb⟩
  · have hq : q = .inl () := hr
    have hlen' : ((retentionProc encB hQ a v e).enc z).length = 1 := hlen
    rw [Nat.add_mul C 5 d]
    exact ⟨by omega, .inl hq⟩
  · have hbit : (encBool b).length = 1 := by cases b <;> rfl
    rcases hb with ⟨hq, hlen⟩ | ⟨z', hg, hlen⟩
    · have hlen' : ((retentionProc encB hQ a v e).enc z).length = 4 := by
        change ((retentionProc encB hQ a v e).enc z).length = _ at hlen
        rw [hlen, hbit]
      rw [Nat.add_mul C 5 d]
      exact ⟨by omega, .inr (.inl hq)⟩
    · obtain ⟨req, hreq, rfl⟩ :
          ∃ req, (retentionCmpProc encB hQ a v e).Saves d z' req ∧ q = .inr req := by
        cases b with
        | false => exact False.elim hg
        | true => exact hg
      obtain ⟨hs, hq⟩ := hC hd hreq
      change ((retentionProc encB hQ a v e).enc z).length =
        2 * (encBool b).length + ((retentionCmpProc encB hQ a v e).enc z').length + 3 at hlen
      rw [Nat.add_mul C 5 d]
      refine ⟨by omega, .inr ?_⟩
      rcases hq with rfl | ⟨i, j, rfl, hi, hj⟩
      · exact .inl rfl
      · exact .inr ⟨i, j, rfl, hi, hj⟩

variable {ι : Type} {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
  {X : CandidateRow mask Δ} {n K : ℕ → ℕ} {R : ℕ → ℝ}

/-- The signed-digit comparison supplies the row's buffered retention tests. The streams
represent the entry size and the shifted threshold in the same unit `U`. The digit
answers are needed only for a representative and at places reached by the comparison. -/
theorem retentionProc_tests (a v e g j : ℕ) {U η : ℝ} (hU₀ : 0 < U)
    (hU : U ≤ 2 ^ (a + v * dyadicSlack g j)) (hη : 1 / 2 ^ e ≤ η)
    (size : ℕ → ℕ → Dig) (cutoff : ℕ → Dig) (s : S)
    (answer : ℕ → (Unit ⊕ Option (ℕ × ℕ)) → S → (Bool ⊕ Dig) × S)
    (hcutoffVal : U * streamVal (fun t => (cutoff t).val) =
      CandidateRow.thresholdAt mask n K (dyadicFloor η g) R Δ j + dyadicFloor η g j / 2)
    (hsizeVal : ∀ c < X.count n j, ∀ y, X.repPos n j c = some y →
      U * streamVal (fun t => (size c t).val) =
        entrySize (CandidateRow.input mask n K (dyadicFloor η g) R Δ j y))
    (hrep : ∀ c < X.count n j,
      answer c (.inl ()) s = (.inl (X.repPos n j c).isSome, s))
    (hsize : ∀ c < X.count n j, (X.repPos n j c).isSome →
      ∀ t ≤ retentionPlace a v e (dyadicSlack g j),
        answer c (.inr (some (0, t))) s = (.inr (size c t), s))
    (hcutoff : ∀ c < X.count n j, (X.repPos n j c).isSome →
      ∀ t ≤ retentionPlace a v e (dyadicSlack g j),
        answer c (.inr (some (1, t))) s = (.inr (cutoff t), s))
    (hnoop : ∀ c, (answer c (.inr none) s).2 = s)
    (hkeep : ∀ c < X.count n j, X.keep j c =
      (((retentionProc encB hQ a v e).script (dyadicSlack g j)).run (answer c) s).1) :
    X.Tests n K (dyadicFloor η g) R j := by
  let k := retentionPlace a v e (dyadicSlack g j)
  let ρ := dyadicFloor η g
  let pref (x : ℕ → Dig) := streamPrefix (fun t => (x t).val) k
  have hη₀ : 0 ≤ η := (by positivity : 0 ≤ (1 : ℝ) / 2 ^ e).trans hη
  have htail (x : ℕ → Dig) :
      |U * pref x - U * streamVal (fun t => (x t).val)| ≤ ρ j / 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos hU₀, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left
      (abs_streamVal_sub_streamPrefix_le (isSignedStream_val x) k) hU₀.le).trans
      (retention_tail_le hU hη)
  refine CandidateRow.tests_of_approx (X := X) (dyadicFloor_nonneg hη₀ g j)
    (U * pref cutoff - ρ j / 2) (fun c => U * pref (size c)) ?_ ?_ ?_
  · convert htail cutoff using 1
    rw [hcutoffVal]
    congr 1
    ring
  · intro c hc y hy
    simpa only [hsizeVal c hc y hy] using htail (size c)
  · intro c hc
    rw [hkeep c hc, run_retentionProc encB hQ a v e (dyadicSlack g j)
      (X.repPos n j c).isSome (size c) cutoff (hrep c hc)
      (hsize c hc) (hcutoff c hc) (hnoop c)]
    simp only [retentionDecision, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ => ?_
    change pref cutoff < pref (size c) ↔ U * pref cutoff - ρ j / 2 + ρ j / 2 < U * pref (size c)
    rw [sub_add_cancel, mul_lt_mul_iff_of_pos_left hU₀]

end Guard

end Matrix.HierarchyParams.H4RankEnvironment
