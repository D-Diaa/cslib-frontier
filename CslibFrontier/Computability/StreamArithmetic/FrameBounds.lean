/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.SumProc
public import CslibFrontier.Computability.StreamArithmetic.MulProc
-- The frames of the procedures (`DigitAutomaton.proc`, `mulProc`, `prefixProc`, `scanProc`,
-- `halfProc`, `recipProc`, `sumProc`) are visible in their unexposed bodies only.
import all CslibFrontier.Computability.StreamArithmetic.AutomatonProc
import all CslibFrontier.Computability.StreamArithmetic.MulProc
import all CslibFrontier.Computability.StreamArithmetic.PrefixProc
import all CslibFrontier.Computability.StreamArithmetic.RecipProc
import all CslibFrontier.Computability.StreamArithmetic.RecipDigit
import all CslibFrontier.Computability.StreamArithmetic.SumProc

/-!
# The length of all saved frames

The frames that the procedures of digits save at any request, also at the empty ones between two
parts. At the requests of digits there are better bounds, next to the procedures.

## Main results

* `Cslib.StreamArithmetic.DigitAutomaton.length_proc_le`,
  `Cslib.StreamArithmetic.length_mulProc_le_place`,
  `Cslib.StreamArithmetic.length_alphaProc_le_place`,
  `Cslib.StreamArithmetic.length_betaProc_le_place`: bounds that are linear in the place.
* `Cslib.StreamArithmetic.length_halfProc_le_const`,
  `Cslib.StreamArithmetic.length_recipProc_le_const`,
  `Cslib.StreamArithmetic.length_sumProc_le_width`: bounds that do not depend on the place.
* `Cslib.StreamArithmetic.DigitAutomaton.place_le_of_saves`,
  `Cslib.StreamArithmetic.place_le_of_saves_mulProc`,
  `Cslib.StreamArithmetic.place_le_of_saves_alphaProc`,
  `Cslib.StreamArithmetic.place_le_of_saves_betaProc`: the places of the requests.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

private theorem length_encNat_le {r n : ℕ} (h : r < 2 ^ n) : (encNat r).length ≤ n := by
  rw [length_encNat_eq_size]
  exact Nat.size_le.2 h

/-! ### Automata -/

namespace DigitAutomaton

variable {n : ℕ} {D X : Type} (A : DigitAutomaton n D X) [NeZero n] [Finite D] [Finite X]
  (encQ : Option (Fin n × ℕ) ↪ List Bool) (encB : D ↪ List Bool) (emit : ℤ → D) (d₀ : D)
  (hQ : ComputableInSpace (fun q : Fin n × ℕ => some q) (encPair (encFinite (Fin n)) encNat) encQ
    fun q => (encPair (encFinite (Fin n)) encNat q).length)

/-- The length of all frames that an automaton saves. -/
theorem length_proc_le {t : ℕ} {z : (A.proc encQ encB emit d₀ hQ).Z} {q : Option (Fin n × ℕ)}
    (h : (A.proc encQ encB emit d₀ hQ).Saves t z q) :
    ((A.proc encQ encB emit d₀ hQ).enc z).length ≤
      4 * t + 8 * Nat.card (Store n D X) + 2 * n + 40 := by
  obtain ⟨r, ⟨m, i⟩, o, rfl, hy, -, -⟩ := h
  have hm : m < t + 5 := by
    obtain ⟨m', hm', hq⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, _, hq⟩ := List.mem_map.1 hq
    simp only [Prod.mk.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    simpa using hm'
  have h₁ := length_encFinite_lt r
  have h₂ := length_encFinite_lt i
  rw [Nat.card_fin] at h₂
  have h₃ := length_encNat_le_self m
  have hu : (encOption encUnit o).length ≤ 1 := by
    rcases o with _ | z
    · exact Nat.zero_le _
    · exact le_of_eq rfl
  change (encOption (encPair (encPair (encFinite (Store n D X)) (encPair encNat
    (encFinite (Fin n)))) (encOption encUnit)) (some ((r, m, i), o))).length ≤ _
  rw [encOption_some, List.length_cons, length_encPair]
  simp only [length_encPair]
  omega

/-- The places that an automaton asks for. -/
theorem place_le_of_saves {t : ℕ} {z : (A.proc encQ encB emit d₀ hQ).Z} {i : Fin n} {j : ℕ}
    (h : (A.proc encQ encB emit d₀ hQ).Saves t z (some (i, j))) : j ≤ t + 4 := by
  obtain ⟨r, ⟨m, i'⟩, _, rfl, -, -, ⟨-, h⟩ | ⟨z, rfl, h⟩⟩ := h
  · exact absurd h (by simp)
  · have h' : some (i, j) = some (i', t + 4 - m) := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    omega

end DigitAutomaton

/-! ### Products -/

section Mul

variable {encQ : Option (Fin 2 × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : Fin 2 × ℕ => some q) (encPair (encFinite (Fin 2)) encNat) encQ
    fun q => (encPair (encFinite (Fin 2)) encNat q).length)

private theorem length_mulRound_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : Par4}
    {z : (mulRound encB hQ).Z} {q : Option (Fin 2 × ℕ)} (h : (mulRound encB hQ).Saves c z q) :
    ((mulRound encB hQ).enc z).length ≤ 2 * b + 3 := by
  have h₀ : ∀ z : Unit, (encUnit z).length = 0 := fun _ => rfl
  rcases Proc.saves_seq h with ⟨z', -, hz⟩ | ⟨r, -, ⟨-, hz⟩ | ⟨z', -, hz⟩⟩
  · have hz' := hz.trans (congrArg (· + 1) (h₀ z'))
    refine hz'.le.trans ?_
    omega
  · have := hB r
    refine hz.le.trans ?_
    omega
  · have := hB r
    have hz' := hz.trans (congrArg (2 * (encB r).length + · + 3) (h₀ z'))
    refine hz'.le.trans ?_
    omega

private theorem length_mulBands_le_place {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {t : ℕ}
    {z : (mulBands encB hQ).Z} {q : Option (Fin 2 × ℕ)} (h : (mulBands encB hQ).Saves t z q) :
    ((mulBands encB hQ).enc z).length ≤ 40 * t + 2 * b + 1200 := by
  have haux {r n : ℕ} (h : r < 2 ^ n) := length_encNat_le h
  obtain ⟨r₀, k, hk, hr₀, hz₀⟩ := Proc.saves_forDown_cases h
  have hkb : roundBand t k = k := min_eq_left hk.le
  have hP := two_pow_roundBand_le t k
  have hk' := roundBand_le t k
  rw [hkb] at hP hk'
  have hlt := bandStart_lt_bandEnd k
  have hend : bandEnd k = 2 ^ k := bandEnd_eq k
  have hstart : 2 * bandStart k ≤ 2 ^ k := by
    rcases k with _ | k
    · simp [bandStart]
    · simp [bandStart, pow_succ]; omega
  have hμ : bandMargin k = 16 + bandStart k / 4 := rfl
  have hμ' : bandMargin (k + 1) = 16 + 2 ^ k / 4 := rfl
  have h₀ := haux hr₀
  rw [hμ'] at h₀
  have hke := length_encNat_le_self k
  have hl (m : ℕ) (hm : m ≤ 4 * (t + 16)) : (encNat m).length ≤ m := length_encNat_le_self m
  rcases hz₀ with ⟨-, hz₀⟩ | ⟨z₁, h, hz₀⟩
  · refine hz₀.le.trans ?_
    omega
  obtain ⟨r₁, m, hm₁, hm₂, hr₁, hz₁⟩ := Proc.saves_forRange_cases h
  have hm₂' : m < 2 ^ k := by rw [← hend, ← hkb]; exact hm₂
  have hme := length_encNat_le hm₂'
  have hr₁' : r₁ < 2 ^ (4 + bandMargin k) := by rw [← hkb]; exact hr₁
  have h₁ := haux hr₁'
  rw [hμ] at h₁
  have e₀ : ((mulBands encB hQ).enc z).length = 4 * (encNat r₀).length + 2 * (encNat k).length +
    ((mulBand encB hQ).enc z₁).length + 5 := hz₀
  rcases hz₁ with ⟨-, hz₁⟩ | ⟨z₂, h, hz₁⟩
  · have e₁ : ((mulBand encB hQ).enc z₁).length =
      4 * (encNat r₁).length + 2 * (encNat m).length + 4 := hz₁
    clear hz₀ hz₁
    omega
  obtain ⟨r₂, e, -, he, hr₂, hz₂⟩ := Proc.saves_forRange_cases h
  have he' : e < bandMargin k + 4 := by rw [← hkb]; exact he
  have hr₂' : r₂ < 2 ^ (4 + bandMargin k) := by rw [← hkb]; exact hr₂ hr₁
  have h₂ := haux hr₂'
  have hee := length_encNat_le_self e
  rw [hμ] at h₂ he'
  have e₁ : ((mulBand encB hQ).enc z₁).length = 4 * (encNat r₁).length + 2 * (encNat m).length +
    ((mulDiag encB hQ).enc z₂).length + 5 := hz₁
  rcases hz₂ with ⟨-, hz₂⟩ | ⟨z₃, h, hz₂⟩
  · have e₂ : ((mulDiag encB hQ).enc z₂).length =
      4 * (encNat r₂).length + 2 * (encNat e).length + 4 := hz₂
    clear hz₀ hz₁ hz₂
    omega
  obtain ⟨r₃, c, -, hc, hr₃, hz₃⟩ := Proc.saves_forRange_cases h
  have hr₃' : r₃ < 2 ^ (4 + bandMargin k) := by rw [← hkb]; exact hr₃ (hr₂ hr₁)
  have h₃ := haux hr₃'
  have hc' : c < 2 := hc
  have hce := length_encNat_le_self c
  rw [hμ] at h₃
  have e₂ : ((mulDiag encB hQ).enc z₂).length = 4 * (encNat r₂).length + 2 * (encNat e).length +
    ((mulSide encB hQ).enc z₃).length + 5 := hz₂
  rcases hz₃ with ⟨-, hz₃⟩ | ⟨z₄, h, hz₃⟩
  · have e₃ : ((mulSide encB hQ).enc z₃).length =
      4 * (encNat r₃).length + 2 * (encNat c).length + 4 := hz₃
    clear hz₀ hz₁ hz₂ hz₃
    omega
  have hz₄ := length_mulRound_le encB hQ hB h
  have e₃ : ((mulSide encB hQ).enc z₃).length = 4 * (encNat r₃).length + 2 * (encNat c).length +
    ((mulRound encB hQ).enc z₄).length + 5 := hz₃
  clear hz₀ hz₁ hz₂ hz₃
  omega

/-- The length of all frames that the procedure of a product saves. -/
theorem length_mulProc_le_place {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {t : ℕ}
    {z : (mulProc encB hQ).Z} {q : Option (Fin 2 × ℕ)} (h : (mulProc encB hQ).Saves t z q) :
    ((mulProc encB hQ).enc z).length ≤ 40 * t + 2 * b + 1300 := by
  have hres {r : ℕ} (h : (mulRes encB hQ).Res t r) : (encNat r).length ≤ 20 := by
    obtain ⟨r', hr', rfl⟩ := h
    rw [divBase_eq]
    refine length_encNat_le ((Nat.div_le_self _ _).trans_lt ?_)
    exact hr'
  rcases Proc.saves_seq h with ⟨z', h, hz⟩ | ⟨r, hr, ⟨-, hz⟩ | ⟨z', h, hz⟩⟩
  · have hb := length_mulBands_le_place encB hQ hB (t := t) (z := z') h
    have hz' : _ = ((mulBands encB hQ).enc z').length + 1 := hz
    refine hz'.le.trans ?_
    omega
  · have := hres hr
    refine hz.le.trans ?_
    omega
  · have hr' := hres hr
    have hb := length_mulBands_le_place encB hQ hB (t := t - 1) (z := z') h
    have hz' : _ = 2 * (encNat r).length + ((mulBands encB hQ).enc z').length + 3 := hz
    refine hz'.le.trans ?_
    omega

/-- The places that the procedure of a product asks for. -/
theorem place_le_of_saves_mulProc {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {t : ℕ}
    {z : (mulProc encB hQ).Z} {i : Fin 2} {j : ℕ}
    (h : (mulProc encB hQ).Saves t z (some (i, j))) : j ≤ t + 16 := by
  have hbands {t : ℕ} {z : (mulBands encB hQ).Z}
      (h : (mulBands encB hQ).Saves t z (some (i, j))) : j ≤ t + 16 := by
    obtain ⟨r₀, k, z₁, hk, -, h, -⟩ := Proc.saves_forDown h (by simp)
    obtain ⟨r₁, m, z₂, hm, -, -, h, -⟩ := Proc.saves_forRange h (by simp)
    obtain ⟨r₂, e, z₃, -, -, -, h, -⟩ := Proc.saves_forRange h (by simp)
    obtain ⟨r₃, c, z₄, -, -, -, h, -⟩ := Proc.saves_forRange h (by simp)
    obtain ⟨-, hsum, hj⟩ := saves_mulRound encB hQ hB h
    have hkb : roundBand t k = k := min_eq_left hk.le
    have hm' : bandStart k ≤ m := by rw [← hkb]; exact hm
    have hμ : bandMargin k = 16 + bandStart k / 4 := rfl
    have hs : Par4.k (((((t, r₀, k), r₁, m), r₂, e), r₃, c) : Par4) = k := hkb
    rw [hs] at hj
    simp only [Par4.e, Par4.m, Par4.s, otherPlace] at hj
    omega
  rcases Proc.saves_seq h with ⟨z', h, -⟩ | ⟨r, -, ⟨h, -⟩ | ⟨z', h, -⟩⟩
  · exact hbands (z := z') h
  · exact absurd h (by simp)
  · have := hbands (t := t - 1) (z := z') h
    omega

end Mul

/-! ### Prefixes -/

section Prefix

variable {encQ : Option ℕ ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun j : ℕ => some j) encNat encQ fun j => (encNat j).length)

/-- The length of all frames that the procedure of a prefix saves. -/
private theorem length_prefixProc_le_place {K : ℕ} {z : (prefixProc encB hQ).Z} {q : Option ℕ}
    (h : (prefixProc encB hQ).Saves K z q) :
    ((prefixProc encB hQ).enc z).length ≤ 6 * K + 40 := by
  obtain ⟨r, i, -, hi, hr, hz⟩ := Proc.saves_forRange_cases h
  have hi' : i < K + 1 := hi
  have hr' : r < 2 ^ (i + 4) := by
    have h₁ : r + 12 ≤ 12 * 2 ^ i := hr
    rw [pow_add]
    omega
  have h₁ := length_encNat_le hr'
  have h₂ := length_encNat_le_self i
  rcases hz with ⟨-, hz⟩ | ⟨z', -, hz⟩
  · refine hz.le.trans ?_
    omega
  · have h₃ : ((prefixRound encB hQ).enc z').length = 0 := rfl
    refine hz.le.trans ?_
    omega

/-- The places that the procedure of a prefix asks for. -/
private theorem place_le_of_saves_prefixProc {K : ℕ} {z : (prefixProc encB hQ).Z} {j : ℕ}
    (h : (prefixProc encB hQ).Saves K z (some j)) : j ≤ K := by
  obtain ⟨r, i, z', -, hi, -, h, -⟩ := Proc.saves_forRange h (by simp)
  have h' : some j = some i := h
  have hi' : i < K + 1 := hi
  simp only [Option.some.injEq] at h'
  omega

theorem length_alphaProc_le_place {k t : ℕ} {z : (alphaProc encB hQ).Z} {q : Option ℕ}
    (h : (alphaProc encB hQ).Saves (k, t) z q) :
    ((alphaProc encB hQ).enc z).length ≤ 6 * recipCutoff k + 40 :=
  length_prefixProc_le_place encB hQ (K := recipCutoff k) h

theorem length_betaProc_le_place {k t : ℕ} {z : (betaProc encB hQ).Z} {q : Option ℕ}
    (h : (betaProc encB hQ).Saves (k, t) z q) :
    ((betaProc encB hQ).enc z).length ≤ 6 * recipCutoff k + 40 :=
  length_prefixProc_le_place encB hQ (K := recipCutoff k) h

theorem place_le_of_saves_alphaProc {k t : ℕ} {z : (alphaProc encB hQ).Z} {j : ℕ}
    (h : (alphaProc encB hQ).Saves (k, t) z (some j)) : j ≤ recipCutoff k :=
  place_le_of_saves_prefixProc encB hQ h

theorem place_le_of_saves_betaProc {k t : ℕ} {z : (betaProc encB hQ).Z} {j : ℕ}
    (h : (betaProc encB hQ).Saves (k, t) z (some j)) : j ≤ recipCutoff k :=
  place_le_of_saves_prefixProc encB hQ h

private theorem length_scanProc_le_const {K : ℕ} {z : (scanProc encB hQ).Z} {q : Option ℕ}
    (h : (scanProc encB hQ).Saves K z q) : ((scanProc encB hQ).enc z).length ≤ 80 := by
  obtain ⟨r, i, hi, hr, hz⟩ := Proc.saves_forDown_cases h
  have hr' : r < 2 ^ 11 := hr
  have h₁ := length_encNat_le hr'
  have h₂ := length_encNat_le_self i
  have hi' : i < min (K + 1) 11 := hi
  rcases hz with ⟨-, hz⟩ | ⟨z', -, hz⟩
  · refine hz.le.trans ?_
    omega
  · have h₃ : ((scanRound encB hQ).enc z').length = 0 := rfl
    refine hz.le.trans ?_
    omega

end Prefix

/-! ### Digits from two residues -/

section Diff

variable {Par Q : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool} {encB : Dig ↪ List Bool}

/-- The length of all frames that the procedure of a digit saves, from bounds for the residues. -/
private theorem length_diffProc_le {place : Par → ℕ} {pred : Par → Par}
    {hplace : ComputableInSpace place encP encNat fun x => (encP x).length}
    {hpred : ComputableInSpace pred encP encP fun x => (encP x).length}
    {p p' : Proc encP encQ encB encNat} {noop q : Q} {x : Par} {B : ℕ}
    (hp : ∀ z q, p.Saves x z q → (p.enc z).length ≤ B)
    (hp' : ∀ z q, p'.Saves (pred x) z q → (p'.enc z).length ≤ B)
    (hr : ∀ r, p.Res x r → (encNat r).length ≤ 4)
    {z : (diffProc place pred hplace hpred p p' noop).Z}
    (h : (diffProc place pred hplace hpred p p' noop).Saves x z q) :
    ((diffProc place pred hplace hpred p p' noop).enc z).length ≤ B + 11 := by
  rcases Proc.saves_seq h with ⟨z', h, hz⟩ | ⟨r, hres, ⟨-, hz⟩ | ⟨z', h, hz⟩⟩
  · have := hp z' q h
    refine hz.le.trans ?_
    omega
  · have := hr r hres
    refine hz.le.trans ?_
    omega
  · have := hr r hres
    have := hp' z' q h
    have hz' : _ = 2 * (encNat r).length + (p'.enc z').length + 3 := hz
    refine hz'.le.trans ?_
    omega

end Diff

/-! ### Reciprocals -/

section Half

variable {encQ : Option (Fin 2 × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : Fin 2 × ℕ => some q) (encPair (encFinite (Fin 2)) encNat) encQ
    fun q => (encPair (encFinite (Fin 2)) encNat q).length)

/-- The length of all frames that a windowed average saves. -/
theorem length_halfProc_le_const {t : ℕ} {z : (halfProc encB hQ).Z} {q : Option (Fin 2 × ℕ)}
    (h : (halfProc encB hQ).Saves t z q) : ((halfProc encB hQ).enc z).length ≤ 200 := by
  have hop {i : Fin 2} {t : ℕ} {z : (operandRes encB hQ i).Z} {q : Option (Fin 2 × ℕ)}
      (h : (operandRes encB hQ i).Saves t z q) : ((operandRes encB hQ i).enc z).length ≤ 80 := by
    obtain ⟨q', hq', -⟩ : ∃ q', (scanProc encB some_space).Saves (t + 4) z q' ∧
      q = q'.map fun j => (i, j) := h
    exact length_scanProc_le_const encB some_space hq'
  have hres {t : ℕ} (z : (halfRes encB hQ).Z) (q : Option (Fin 2 × ℕ))
      (h : (halfRes encB hQ).Saves t z q) : ((halfRes encB hQ).enc z).length ≤ 140 := by
    have hl {r : ℕ} (h : (operandRes encB hQ 0).Res t r) : (encNat r).length ≤ 11 :=
      length_encNat_le (res_scanProc encB some_space (K := t + 4) h)
    rcases Proc.saves_seq h with ⟨z', h, hz⟩ | ⟨r, hr, ⟨-, hz⟩ | ⟨z', h, hz⟩⟩
    · have := hop h
      refine hz.le.trans ?_
      omega
    · have := hl hr
      refine hz.le.trans ?_
      omega
    · have := hl hr
      have := hop (i := 1) (z := z') h
      have hz' : _ = 2 * (encNat r).length + ((operandRes encB hQ 1).enc z').length + 3 := hz
      refine hz'.le.trans ?_
      omega
  refine (length_diffProc_le (B := 140) hres hres (fun r hr => ?_) h).trans (by norm_num)
  obtain ⟨r₀, -, r₁, -, rfl⟩ := hr
  refine length_encNat_le ?_
  dsimp only
  omega

end Half

section Recip

variable {encQ : Option (Bool × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : Bool × ℕ => some q) (encPair encBool encNat) encQ
    fun q => (encPair encBool encNat q).length)

/-- The length of all frames that a reciprocal saves. -/
theorem length_recipProc_le_const {t : ℕ} {z : (recipProc encB hQ).Z} {q : Option (Bool × ℕ)}
    (h : (recipProc encB hQ).Saves t z q) : ((recipProc encB hQ).enc z).length ≤ 120 := by
  have hres {b : Bool} {t : ℕ} (z : (recipRes encB hQ b).Z) (q : Option (Bool × ℕ))
      (h : (recipRes encB hQ b).Saves t z q) : ((recipRes encB hQ b).enc z).length ≤ 80 := by
    obtain ⟨q', hq', -⟩ : ∃ q', (scanProc encB some_space).Saves (t + 8) z q' ∧
      q = q'.map fun j => (b, j) := h
    exact length_scanProc_le_const encB some_space hq'
  refine (length_diffProc_le (B := 80) hres hres (fun r hr => ?_) h).trans (by norm_num)
  obtain ⟨w, -, rfl⟩ := hr
  refine length_encNat_le ?_
  have : unshift (t + 8) w < 2048 := Nat.mod_lt _ (by norm_num)
  dsimp only
  omega

end Recip

/-! ### Sums -/

section Sum

variable {encQ : Option (ℕ × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
    fun q => (encPair encNat encNat q).length)

private theorem length_sumResProc_le_width {c : SumPar} {z : (sumResProc encB hQ).Z}
    {q : Option (ℕ × ℕ)} (h : (sumResProc encB hQ).Saves c z q) :
    ((sumResProc encB hQ).enc z).length ≤ 10 * c.2.1 + 2 * (encNat c.2.2).length + 100 := by
  obtain ⟨a, m, hm, ha, hz⟩ := Proc.saves_forDown_cases h
  have hlen {a : ℕ} (ha : a < sumMod c) : (encNat a).length ≤ c.2.1 + 8 := length_encNat_le ha
  have h₁ := hlen ha
  have hm' : m < min (c.1 + 1) (c.2.1 + 8) := hm
  have h₃ := length_encNat_le_self m
  rcases hz with ⟨-, hz⟩ | ⟨z', h, hz⟩
  · refine hz.le.trans ?_
    omega
  obtain ⟨a', i', -, hi, ha', hz'⟩ := Proc.saves_forRange_cases h
  have h₂ := hlen ha'
  have hi' : i' < c.2.2 := hi
  have h₄ := length_encNat_mono hi'.le
  rcases hz' with ⟨-, hz'⟩ | ⟨z'', -, hz'⟩
  · have hz₂ : ((placeProc encB hQ).enc z').length =
      4 * (encNat a').length + 2 * (encNat i').length + 4 := hz'
    refine hz.le.trans ?_
    omega
  · have h₅ : ((sumRound encB hQ).enc z'').length = 0 := rfl
    have hz₂ : ((placeProc encB hQ).enc z').length = 4 * (encNat a').length +
      2 * (encNat i').length + ((sumRound encB hQ).enc z'').length + 5 := hz'
    refine hz.le.trans ?_
    omega

/-- The length of all frames that the procedure of a scaled sum saves. -/
theorem length_sumProc_le_width {c : SumDigPar} {z : (sumProc encB hQ).Z} {q : Option (ℕ × ℕ)}
    (h : (sumProc encB hQ).Saves c z q) :
    ((sumProc encB hQ).enc z).length ≤ 10 * c.2.2.1 + 2 * (encNat c.2.2.2).length + 120 := by
  have hres {c : SumDigPar} (z : (sumDigRes encB hQ).Z) (q : Option (ℕ × ℕ))
      (h : (sumDigRes encB hQ).Saves c z q) := length_sumResProc_le_width encB hQ
        (c := (c.1 + c.2.1 + 4, c.2.2)) (z := z) h
  refine (length_diffProc_le (B := 10 * c.2.2.1 + 2 * (encNat c.2.2.2).length + 100) hres
    (hres (c := (c.1 - 1, c.2))) (fun r hr => ?_) h).trans (by omega)
  obtain ⟨r₀, hr₀, rfl⟩ := hr
  have hr₀' : r₀ < 2 ^ (c.2.2.1 + 8) := hr₀
  refine length_encNat_le (Nat.div_lt_of_lt_mul (hr₀'.trans_eq ?_))
  rw [← pow_add]

end Sum

end Cslib.StreamArithmetic
