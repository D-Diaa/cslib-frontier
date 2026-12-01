/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentData
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Tactic.EncLen

/-!
# Linear space for the environments of the estimator

The operations of `HierarchyRankEnvironmentData` are computable within work space linear in the
lengths of their arguments. Every bound is stated for arguments that are computed within a budget;
with the length of the input as the budget, this is linear space. The prime, the sides, the
identifiers, the roles and the words are all arguments.

## Main definitions

* `Matrix.HierarchyParams.H4RankEnvironment.encChannelData`,
  `Matrix.HierarchyParams.H4RankEnvironment.encEnvData`: the encodings of channels and environments.
* `Matrix.HierarchyParams.H4RankEnvironment.encWord`: the encoding of words.

## Main results

* `Matrix.HierarchyParams.H4RankEnvironment.length_encEnvData_ofEnv_le`: an environment has length
  linear in the length of `P`.
* `Matrix.HierarchyParams.H4RankEnvironment.budget_stepData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_stepFitsData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_wordData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_fitsData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_retainsData`: the operations on channels.
* `Matrix.HierarchyParams.H4RankEnvironment.budget_pairMoveData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_restFitsData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_channel`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_isEnvData`: the operations on environments.
* `Matrix.HierarchyParams.H4RankEnvironment.budget_sideData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_identifierData`,
  `Matrix.HierarchyParams.H4RankEnvironment.budget_symbol`: sides, identifiers and symbols.
* `Matrix.HierarchyParams.H4RankEnvironment.budget_wordOfNat`: the word of a number.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {J : ℕ}

/-! ### Encodings -/

/-- The encoding of vectors. -/
@[expose] noncomputable def encVecData : VecData ↪ List Bool := encPi encNat

/-- The encoding of channels. -/
@[expose] noncomputable def encChannelData : ChannelData ↪ List Bool :=
  encPair encVecData encVecData

variable (J) in
/-- The encoding of environments. -/
@[expose] noncomputable def encEnvData : EnvData J ↪ List Bool := encPi encChannelData

variable (J) in
/-- The encoding of roles. -/
@[expose] noncomputable def encRole : Fin J ↪ List Bool := encFinite (Fin J)

variable (J) in
/-- The encoding of letters. -/
@[expose] noncomputable def encLetter : Letter J ↪ List Bool := encFinite (Letter J)

variable (J) in
/-- The encoding of words. -/
noncomputable abbrev encWord : List (Letter J) ↪ List Bool := encList (encLetter J)

/-- The numbers of a channel have encodings of length at most `w`. -/
private def Short (w : ℕ) : ChannelData → Prop
  | (a, f) => (∀ i, (encNat (a i)).length ≤ w) ∧ ∀ i, (encNat (f i)).length ≤ w

private theorem Short.length_le {w : ℕ} {d : ChannelData} (h : Short w d) :
    (encChannelData d).length ≤ 24 * w + 13 := by
  obtain ⟨a, f⟩ := d
  have h₁ := length_encPi_le encNat a h.1
  have h₂ := length_encPi_le encNat f h.2
  simp only [Fintype.card_fin] at h₁ h₂
  simp only [encChannelData, encVecData, length_encPair] at *
  omega

private theorem short_self (d : ChannelData) : Short (encChannelData d).length d := by
  obtain ⟨a, f⟩ := d
  have h₁ := length_le_encPi encNat a
  have h₂ := length_le_encPi encNat f
  simp only [encChannelData, encVecData, length_encPair] at *
  exact ⟨fun i ↦ (h₁ i).trans (by omega), fun i ↦ (h₂ i).trans (by omega)⟩

private theorem Short.mono {w w' : ℕ} (hw : w ≤ w') {d : ChannelData} (h : Short w d) :
    Short w' d :=
  ⟨fun i ↦ (h.1 i).trans hw, fun i ↦ (h.2 i).trans hw⟩

/-- **An environment has length linear in the length of `P`.** -/
theorem length_encEnvData_ofEnv_le {P : ℕ} [NeZero P] (σ : Environment P J) :
    (encEnvData J (ofEnv σ)).length ≤ J * (48 * (encNat P).length + 27) := by
  have h := length_encPi_le encChannelData (ofEnv σ) (bound := 24 * (encNat P).length + 13)
    fun j ↦ Short.length_le (w := (encNat P).length)
      ⟨fun i ↦ length_encNat_mono (ZMod.val_lt _).le, fun i ↦ length_encNat_mono (ZMod.val_lt _).le⟩
  rw [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

/-! ### Arithmetic -/

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem budget_piApply {Index Value : Type} [Fintype Index] {enc : Value ↪ List Bool}
    {f : α → Index → Value} (hf : ComputableInSpace f encIn (encPi enc) Bs) (i : Index) :
    ComputableInSpace (fun x ↦ f x i) encIn enc Bs :=
  budget_comp_linear (of_inO (ComputableInO.pi_apply enc i)) hf

private theorem budget_forall {ι : Type} [Fintype ι] {p : ι → α → Bool}
    (hp : ∀ i, ComputableInSpace (p i) encIn encBool Bs) :
    ComputableInSpace (fun x ↦ decide (∀ i, p i x = true)) encIn encBool Bs :=
  (budget_listAll (univ : Finset ι).toList hp).of_enc_eq fun x ↦ by
    congr 1
    rw [Bool.eq_iff_iff]
    simp

private theorem budget_le {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x ↦ decide (a x ≤ b x)) encIn encBool Bs :=
  budget_natLe ha hb

/-- The remainder, within the budget. -/
theorem budget_modData {P a : α → ℕ} (hP : ComputableInSpace P encIn encNat Bs)
    (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x ↦ modData (P x) (a x)) encIn encNat Bs :=
  (budget_ite (budget_natIsZero hP) (budget_const 0) (budget_natMod ha hP)).of_enc_eq fun x ↦ by
    simp [modData]

private theorem budget_posPart (g : Fin 4 → ℤ) (c z : ℤ) {L : α → ℕ} {v : α → VecData}
    (hL : ComputableInSpace L encIn encNat Bs)
    (hv : ∀ i, ComputableInSpace (fun x ↦ v x i) encIn encNat Bs) :
    ComputableInSpace (fun x ↦ posPart (L x) g c z (v x)) encIn encNat Bs := by
  simp only [posPart, Fin.sum_univ_four]
  have h (i : Fin 4) := budget_natMul (budget_const (encB := encNat) (g i).toNat) (hv i)
  exact budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd (h 0) (h 1))
    (h 2)) (h 3)) (budget_const _)) (budget_natMul (budget_const _) hL)

private theorem budget_combData (g : Fin 4 → ℤ) (c z : ℤ) {P L : α → ℕ} {v : α → VecData}
    (hP : ComputableInSpace P encIn encNat Bs) (hL : ComputableInSpace L encIn encNat Bs)
    (hv : ∀ i, ComputableInSpace (fun x ↦ v x i) encIn encNat Bs) :
    ComputableInSpace (fun x ↦ combData (P x) (L x) g c z (v x)) encIn encNat Bs :=
  budget_modData hP (budget_natAdd (budget_posPart g c z hL hv)
    (budget_natSub hP (budget_modData hP (budget_posPart _ _ _ hL hv))))

private theorem budget_inBoxData (g : Fin 4 → ℤ) (c z : ℤ) {L : α → ℕ} {v : α → VecData}
    (hL : ComputableInSpace L encIn encNat Bs)
    (hv : ∀ i, ComputableInSpace (fun x ↦ v x i) encIn encNat Bs) :
    ComputableInSpace (fun x ↦ inBoxData (L x) g c z (v x)) encIn encBool Bs :=
  have hpos := budget_posPart g c z hL hv
  have hneg := budget_posPart (fun i ↦ -g i) (-c) (-z) hL hv
  budget_boolAnd (budget_le hneg hpos) (budget_natLt hpos (budget_natAdd hneg hL))

private theorem budget_evalData {P y : α → ℕ} {d : α → ChannelData}
    (hP : ComputableInSpace P encIn encNat Bs) (hy : ComputableInSpace y encIn encNat Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) (i : Fin 4) :
    ComputableInSpace (fun x ↦ evalData (P x) (y x) (d x) i) encIn encNat Bs :=
  budget_modData hP (budget_natAdd (budget_piApply hd.fst' i)
    (budget_natMul hy (budget_piApply hd.snd' i)))

/-- The test of an identifier, within the budget. -/
theorem budget_retainsData {P L y : α → ℕ} {d : α → ChannelData}
    (hP : ComputableInSpace P encIn encNat Bs) (hL : ComputableInSpace L encIn encNat Bs)
    (hy : ComputableInSpace y encIn encNat Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ retainsData (P x) (L x) (y x) (d x)) encIn encBool Bs :=
  (budget_forall fun i ↦ budget_natLt (budget_evalData hP hy hd i) hL).of_enc_eq fun x ↦ by
    simp [retainsData]

/-- The test for data of a channel, within the budget. -/
theorem budget_isChannelData {P : α → ℕ} {d : α → ChannelData}
    (hP : ComputableInSpace P encIn encNat Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ decide (IsChannelData (P x) (d x))) encIn encBool Bs := by
  have h₁ := budget_forall fun i ↦ budget_natLt (budget_piApply hd.fst' i) hP
  have h₂ := budget_forall fun i ↦ budget_natLt (budget_piApply hd.snd' i) hP
  have h₃ := budget_boolNot (budget_forall fun i ↦ budget_natIsZero (budget_piApply hd.snd' i))
  refine (budget_boolAnd h₁ (budget_boolAnd h₂ h₃)).of_enc_eq fun x ↦ ?_
  congr 1
  rw [Bool.eq_iff_iff]
  simp [IsChannelData]

/-! ### Moves -/

/-- The encoding of the arguments of a step: the prime and the side, the channel. -/
private noncomputable abbrev encMove : ((ℕ × ℕ) × ChannelData) ↪ List Bool :=
  encPair (encPair encNat encNat) encChannelData

private theorem affineData_inSpace (g : Fin 4 → Fin 4 → ℤ) (c z : Fin 4 → ℤ) :
    ComputableInSpace (fun q : (ℕ × ℕ) × ChannelData ↦ affineData q.1.1 q.1.2 g c z q.2) encMove
      encChannelData fun q ↦ (encMove q).length := by
  have hP := (fst (encPair encNat encNat) encChannelData).fst'
  have hL := (fst (encPair encNat encNat) encChannelData).snd'
  have hd := snd (encPair encNat encNat) encChannelData
  exact budget_prod (encC := encVecData)
    (pi_linear fun i ↦ budget_combData (g i) (c i) (z i) hP hL (budget_piApply hd.fst'))
    (pi_linear fun i ↦ budget_combData (g i) 0 0 hP hL (budget_piApply hd.snd'))

/-- A step with fixed letter and role. -/
private theorem budget_stepData_fixed (j : Fin J) (e : WrappedStep J) {P L : α → ℕ}
    {d : α → ChannelData} (hP : ComputableInSpace P encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ stepData (P x) (L x) j (d x) e) encIn encChannelData Bs := by
  obtain ⟨e, z⟩ := e
  rcases h : stepMove j e with _ | ⟨g, c⟩
  · exact hd.of_enc_eq fun x ↦ by simp only [stepData, h]
  · exact (budget_comp_linear (affineData_inSpace g c z)
      (budget_prod (budget_prod hP hL) hd)).of_enc_eq fun x ↦ by simp only [stepData, h]

private theorem budget_stepFitsData_fixed (j : Fin J) (e : WrappedStep J) {P L y : α → ℕ}
    {d : α → ChannelData} (hP : ComputableInSpace P encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hy : ComputableInSpace y encIn encNat Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ stepFitsData (P x) (L x) j (y x) (d x) e) encIn encBool Bs := by
  obtain ⟨⟨⟨i, k⟩ | k, b⟩ | e, z⟩ := e
  · refine (budget_boolOr (budget_const (encB := encBool) (decide (i ≠ j)))
      (budget_forall fun r ↦ budget_inBoxData
        ((Cslib.Probability.signedMove (affineGenerator 4 k) b).1.val r)
        ((Cslib.Probability.signedMove (affineGenerator 4 k) b).2 r) (z r) hL
        (budget_evalData hP hy hd))).of_enc_eq fun x ↦ ?_
    congr 1
    rw [stepFitsData]
    congr 2
  · exact budget_const _
  · exact budget_const _

/-- The parameters of a channel: the prime, the side, the identifier and the role. -/
private abbrev Par (J : ℕ) : Type := ((ℕ × ℕ) × ℕ) × Fin J

/-- The encoding of the parameters of a channel. -/
private noncomputable abbrev encPar : Par J ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) encNat) (encRole J)

/-- The encoding of the state of the test of a word. -/
private noncomputable abbrev encFits : Bool × ChannelData ↪ List Bool :=
  encPair encBool encChannelData

private theorem fitsStep_inSpace :
    ComputableInSpace (fun q : (Par J × (Bool × ChannelData)) × Letter J ↦
        fitsStepData q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2 q.1.1.1.2 q.1.2 q.2.wrapped)
      (encPair (encPair encPar encFits) (encLetter J)) encFits
      fun q ↦ (encPair (encPair encPar encFits) (encLetter J) q).length := by
  have hp := (fst (encPair (encPar (J := J)) encFits) (encLetter J)).fst'
  have hs := (fst (encPair (encPar (J := J)) encFits) (encLetter J)).snd'
  have hl := snd (encPair (encPar (J := J)) encFits) (encLetter J)
  refine finite_cases (Tag := Fin J × Letter J)
    (branch := fun (j, e) q ↦ fitsStepData q.1.1.1.1.1 q.1.1.1.1.2 j q.1.1.1.2 q.1.2 e.wrapped)
    (budget_prod hp.snd' hl) fun (j, e) ↦ ?_
  have hP := hp.fst'.fst'.fst'
  have hL := hp.fst'.fst'.snd'
  exact budget_prod
    (budget_boolAnd hs.fst' (budget_stepFitsData_fixed j e.wrapped hP hL hp.fst'.snd' hs.snd'))
    (budget_stepData_fixed j e.wrapped hP hL hs.snd')

private theorem Short.stepData {w P L : ℕ} (hP : (encNat P).length ≤ w) (j : Fin J)
    {d : ChannelData} (h : Short w d) (e : WrappedStep J) :
    Short w (H4RankEnvironment.stepData P L j d e) := by
  obtain ⟨e, z⟩ := e
  simp only [H4RankEnvironment.stepData]
  rcases stepMove j e with _ | ⟨g, c⟩
  · exact h
  · exact ⟨fun i ↦ (length_encNat_mono (modData_le _ _)).trans hP,
      fun i ↦ (length_encNat_mono (modData_le _ _)).trans hP⟩

private theorem short_foldl {w P L y : ℕ} (hP : (encNat P).length ≤ w) (j : Fin J)
    (l : List (Letter J)) (s : Bool × ChannelData) (h : Short w s.2) :
    Short w (l.foldl (fun s e ↦ fitsStepData P L j y s e.wrapped) s).2 := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => exact ih _ (Short.stepData hP j h e.wrapped)

private theorem foldl_fitsStepData_snd (P L : ℕ) (j : Fin J) (y : ℕ) (l : List (WrappedStep J))
    (s : Bool × ChannelData) :
    (l.foldl (fitsStepData P L j y) s).2 = wordData P L j l s.2 := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => exact ih _

private theorem budget_foldl {P L y : α → ℕ} {j : α → Fin J} {l : α → List (Letter J)}
    {d : α → ChannelData} (hP : ComputableInSpace P encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hy : ComputableInSpace y encIn encNat Bs)
    (hj : ComputableInSpace j encIn (encRole J) Bs)
    (hl : ComputableInSpace l encIn (encWord J) Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ ((l x).map Letter.wrapped).foldl
      (fitsStepData (P x) (L x) (j x) (y x)) (true, d x)) encIn encFits Bs := by
  have hpar := budget_prod (budget_prod (budget_prod hP hL) hy) hj
  have hinit := budget_prod (budget_const (encB := encBool) true) hd
  let w (x : α) : ℕ := (encNat (P x)).length + (encChannelData (d x)).length
  have hstate (x : α) (i : ℕ) : (encFits (((l x).take i).foldl
      (fun s e ↦ fitsStepData (P x) (L x) (j x) (y x) s e.wrapped) (true, d x))).length ≤
      24 * w x + 16 := by
    have h := (short_foldl (w := w x) (P := P x) (L := L x) (y := y x) (Nat.le_add_right _ _) (j x)
      ((l x).take i) (true, d x) ((short_self (d x)).mono (Nat.le_add_left _ _))).length_le
    rw [length_encPair]
    generalize ((l x).take i).foldl
      (fun s e ↦ fitsStepData (P x) (L x) (j x) (y x) s e.wrapped) (true, d x) = s at h ⊢
    have hb : (encBool s.1).length = 1 := by cases s.1 <;> rfl
    omega
  have hw : (fun x ↦ 24 * w x + 16) ≼ Bs :=
    (BigOLe.of_le_linear (v := w) 24 16 fun _ ↦ le_rfl).trans (hP.length_le.add hd.length_le)
  have hmem (x : α) (i : ℕ) (hi : i < (l x).length) :
      (encLetter J (l x)[i]).length ≤ (encWord J (l x)).length :=
    length_le_encList_of_mem (encLetter J) (List.getElem_mem hi)
  have h := foldlWith (encL := encWord J)
    (step := fun (p : Par J) s (e : Letter J) ↦
      fitsStepData p.1.1.1 p.1.1.2 p.2 p.1.2 s e.wrapped) hpar hl hinit fitsStep_inSpace
    (Q := fun x ↦ 4 * ((encPar (((P x, L x), y x), j x)).length + (24 * w x + 16) +
      (encWord J (l x)).length + 1)) (B := fun x ↦ 24 * w x + 16)
    (fun x i hi ↦ by
      have h₁ := hstate x i
      have h₂ := hmem x i hi
      refine (length_encPair _).trans_le ?_
      dsimp only
      rw [length_encPair (enc₁ := encPar)]
      dsimp only
      omega)
    (fun x i _ ↦ hstate x i)
  refine (h.weaken ?_).of_enc_eq fun x ↦ by rw [List.foldl_map]
  refine ((((((BigOLe.refl _).add (.refl _)).add (.refl _)).add ?_).add hw).add
    hpar.length_le).add hl.length_le
  exact (BigOLe.of_le_linear 4 4 fun _ ↦ le_rfl).trans ((hpar.length_le.add hw).add hl.length_le)

/-- **The move of a channel by a word**, within the budget. -/
theorem budget_wordData {P L : α → ℕ} {j : α → Fin J} {l : α → List (Letter J)}
    {d : α → ChannelData} (hP : ComputableInSpace P encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hj : ComputableInSpace j encIn (encRole J) Bs)
    (hl : ComputableInSpace l encIn (encWord J) Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ wordData (P x) (L x) (j x) ((l x).map Letter.wrapped) (d x)) encIn
      encChannelData Bs :=
  (budget_foldl hP hL (budget_const 0) hj hl hd).snd'.of_enc_eq fun x ↦ by
    rw [foldl_fitsStepData_snd]

/-- **The test of a word for a channel and an identifier**, within the budget. -/
theorem budget_fitsData {P L y : α → ℕ} {j : α → Fin J} {l : α → List (Letter J)}
    {d : α → ChannelData} (hP : ComputableInSpace P encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hy : ComputableInSpace y encIn encNat Bs)
    (hj : ComputableInSpace j encIn (encRole J) Bs)
    (hl : ComputableInSpace l encIn (encWord J) Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ fitsData (P x) (L x) (j x) (y x) ((l x).map Letter.wrapped) (d x))
      encIn encBool Bs :=
  (budget_foldl hP hL hy hj hl hd).fst'

/-- **The move of a channel by one step**, within the budget. -/
theorem budget_stepData {P L : α → ℕ} {j : α → Fin J} {e : α → Letter J} {d : α → ChannelData}
    (hP : ComputableInSpace P encIn encNat Bs) (hL : ComputableInSpace L encIn encNat Bs)
    (hj : ComputableInSpace j encIn (encRole J) Bs)
    (he : ComputableInSpace e encIn (encLetter J) Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ stepData (P x) (L x) (j x) (d x) (e x).wrapped) encIn
      encChannelData Bs := by
  have hl : ComputableInSpace (fun x ↦ [e x]) encIn (encWord J) Bs :=
    budget_cons he (budget_const [])
  have h := budget_wordData hP hL hj hl hd
  simpa only [wordData, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil] using h

/-- **The test of one step for a channel and an identifier**, within the budget. -/
theorem budget_stepFitsData {P L y : α → ℕ} {j : α → Fin J} {e : α → Letter J}
    {d : α → ChannelData} (hP : ComputableInSpace P encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hy : ComputableInSpace y encIn encNat Bs)
    (hj : ComputableInSpace j encIn (encRole J) Bs)
    (he : ComputableInSpace e encIn (encLetter J) Bs)
    (hd : ComputableInSpace d encIn encChannelData Bs) :
    ComputableInSpace (fun x ↦ stepFitsData (P x) (L x) (j x) (y x) (d x) (e x).wrapped) encIn
      encBool Bs := by
  have hl : ComputableInSpace (fun x ↦ [e x]) encIn (encWord J) Bs :=
    budget_cons he (budget_const [])
  have h := budget_fitsData hP hL hy hj hl hd
  simpa only [fitsData, fitsStepData, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    Bool.true_and] using h

/-! ### Pairs -/

private theorem channel_inSpace :
    ComputableInSpace (fun q : Fin J × EnvData J ↦ q.2 q.1) (encPair (encRole J) (encEnvData J))
      encChannelData fun q ↦ (encPair (encRole J) (encEnvData J) q).length :=
  finite_cases (Tag := Fin J) (tag := fun q : Fin J × EnvData J ↦ q.1)
    (branch := fun i q ↦ q.2 i) (fst (encRole J) (encEnvData J))
    fun i ↦ budget_piApply (snd (encRole J) (encEnvData J)) i

/-- **The channel of a role**, within the budget. -/
theorem budget_channel {j : α → Fin J} {d : α → EnvData J}
    (hj : ComputableInSpace j encIn (encRole J) Bs)
    (hd : ComputableInSpace d encIn (encEnvData J) Bs) :
    ComputableInSpace (fun x ↦ d x (j x)) encIn encChannelData Bs := by
  have h : ComputableInSpace (fun x ↦ (j x, d x)) encIn (encPair (encRole J) (encEnvData J)) Bs :=
    budget_prod hj hd
  exact budget_comp_linear (f := fun x ↦ (j x, d x)) (g := fun q : Fin J × EnvData J ↦ q.2 q.1)
    channel_inSpace h

/-- The test for data of an environment, within the budget. -/
theorem budget_isEnvData {P : α → ℕ} {d : α → EnvData J}
    (hP : ComputableInSpace P encIn encNat Bs)
    (hd : ComputableInSpace d encIn (encEnvData J) Bs) :
    ComputableInSpace (fun x ↦ decide (∀ j, IsChannelData (P x) (d x j))) encIn encBool Bs :=
  (budget_forall fun j ↦ budget_isChannelData hP (budget_piApply hd j)).of_enc_eq fun x ↦ by simp

private theorem budget_pairSide {P Ls Lt : α → ℕ} {s t : α → Fin J} (j : Fin J)
    (hP : ComputableInSpace P encIn encNat Bs) (hLs : ComputableInSpace Ls encIn encNat Bs)
    (hLt : ComputableInSpace Lt encIn encNat Bs)
    (hs : ComputableInSpace s encIn (encRole J) Bs)
    (ht : ComputableInSpace t encIn (encRole J) Bs) :
    ComputableInSpace (fun x ↦ pairSide (P := P x) (s x) (t x) (Ls x) (Lt x) j) encIn encNat Bs :=
  (budget_ite (budget_finite (encC := encBool) (fun i ↦ decide (j = i)) hs) hLs
    (budget_ite (budget_finite (encC := encBool) (fun i ↦ decide (j = i)) ht) hLt hP)).of_enc_eq
    fun x ↦ by simp [pairSide]

/-- The test of a word for the channels that are neither `s` nor `t`, within the budget. -/
theorem budget_restFitsData {P : α → ℕ} {s t : α → Fin J} {l : α → List (Letter J)}
    {d : α → EnvData J} (hP : ComputableInSpace P encIn encNat Bs)
    (hs : ComputableInSpace s encIn (encRole J) Bs)
    (ht : ComputableInSpace t encIn (encRole J) Bs)
    (hl : ComputableInSpace l encIn (encWord J) Bs)
    (hd : ComputableInSpace d encIn (encEnvData J) Bs) :
    ComputableInSpace
      (fun x ↦ restFitsData (P x) (s x) (t x) ((l x).map Letter.wrapped) (d x)) encIn encBool Bs :=
  (budget_forall fun j ↦ budget_boolOr
    (budget_finite (encC := encBool) (fun i ↦ decide (j = i)) hs)
    (budget_boolOr (budget_finite (encC := encBool) (fun i ↦ decide (j = i)) ht)
      (budget_fitsData hP hP (budget_const 0) (budget_const j) hl (budget_piApply hd j)))).of_enc_eq
    fun x ↦ by
      congr 1
      rw [restFitsData, decide_eq_decide]
      refine forall_congr' fun j ↦ ?_
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        or_iff_not_imp_left, or_iff_not_imp_left]

/-- The encoding of the arguments of the move of an environment. -/
private noncomputable abbrev encPairArgs :
    ((ℕ × ℕ × ℕ) × (Fin J × Fin J)) × List (Letter J) × EnvData J ↪ List Bool :=
  encPair (encPair (encPair encNat (encPair encNat encNat)) (encPair (encRole J) (encRole J)))
    (encPair (encWord J) (encEnvData J))

private theorem pairMoveData_inSpace :
    ComputableInSpace
      (fun q : ((ℕ × ℕ × ℕ) × (Fin J × Fin J)) × List (Letter J) × EnvData J ↦
        pairMoveData q.1.1.1 q.1.2.1 q.1.2.2 q.1.1.2.1 q.1.1.2.2 (q.2.1.map Letter.wrapped) q.2.2)
      encPairArgs (encEnvData J) fun q ↦ (encPairArgs q).length := by
  have hp := fst (encPair (encPair encNat (encPair encNat encNat))
    (encPair (encRole J) (encRole J))) (encPair (encWord J) (encEnvData J))
  have hq := snd (encPair (encPair encNat (encPair encNat encNat))
    (encPair (encRole J) (encRole J))) (encPair (encWord J) (encEnvData J))
  have hP := hp.fst'.fst'
  exact pi_linear fun j ↦ budget_wordData hP
    (budget_pairSide j hP hp.fst'.snd'.fst' hp.fst'.snd'.snd' hp.snd'.fst' hp.snd'.snd')
    (budget_const j) hq.fst' (budget_piApply hq.snd' j)

/-- **The move of an environment by a word**, within the budget. -/
theorem budget_pairMoveData {P Ls Lt : α → ℕ} {s t : α → Fin J} {l : α → List (Letter J)}
    {d : α → EnvData J} (hP : ComputableInSpace P encIn encNat Bs)
    (hs : ComputableInSpace s encIn (encRole J) Bs)
    (ht : ComputableInSpace t encIn (encRole J) Bs)
    (hLs : ComputableInSpace Ls encIn encNat Bs) (hLt : ComputableInSpace Lt encIn encNat Bs)
    (hl : ComputableInSpace l encIn (encWord J) Bs)
    (hd : ComputableInSpace d encIn (encEnvData J) Bs) :
    ComputableInSpace (fun x ↦ pairMoveData (P x) (s x) (t x) (Ls x) (Lt x)
      ((l x).map Letter.wrapped) (d x)) encIn (encEnvData J) Bs :=
  budget_comp_linear pairMoveData_inSpace (budget_prod
    (budget_prod (budget_prod hP (budget_prod hLs hLt)) (budget_prod hs ht)) (budget_prod hl hd))

/-! ### Sides, identifiers and symbols -/

private theorem halve_inSpace : ComputableInSpace (fun n ↦ (n + 1) / 2) encNat encNat
    fun n ↦ (encNat n).length :=
  budget_natDiv (budget_natSucc (of_inO (ComputableInO.of_eq fun _ ↦ rfl))) (budget_const 2)

/-- **The side of an exponent**, within the budget. The exponent is a binary number. -/
theorem budget_sideData {P k : α → ℕ} (hP : ComputableInSpace P encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x ↦ sideData (P x) (k x)) encIn encNat Bs :=
  budget_iterate hk hP halve_inSpace (B := fun x ↦ (encNat (P x)).length)
    (fun x i _ ↦ length_encNat_mono (by
      change sideData (P x) i ≤ P x
      rw [sideData_eq_side]
      exact side_le _ _)) hP.length_le

private theorem identifierStep_inSpace :
    ComputableInSpace (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ modData q.1.1.1 (q.1.1.2 * q.1.2 + q.2))
      (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat
      fun q ↦ (encPair (encPair (encPair encNat encNat) encNat) encNat q).length := by
  have hp := (fst (encPair (encPair encNat encNat) encNat) encNat).fst'
  have hx := (fst (encPair (encPair encNat encNat) encNat) encNat).snd'
  exact budget_modData hp.fst' (budget_natAdd (budget_natMul hp.snd' hx) (snd _ _))

/-- **The padded identifier of a vertex**, within the budget. -/
theorem budget_identifierData {P D v : α → ℕ} {l : α → List ℕ}
    (hP : ComputableInSpace P encIn encNat Bs) (hD : ComputableInSpace D encIn encNat Bs)
    (hl : ComputableInSpace l encIn (encList encNat) Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x ↦ identifierData (P x) (D x) (l x) (v x)) encIn encNat Bs := by
  have hpar := budget_prod hP hD
  have hstate (x : α) (i : ℕ) : (encNat (((l x).take i).foldl
      (fun u j ↦ modData (P x) (D x * u + j)) (v x))).length ≤
      (encNat (P x)).length + (encNat (v x)).length := by
    rcases List.eq_nil_or_concat ((l x).take i) with h | ⟨l', a, h⟩
    · rw [h]
      exact Nat.le_add_left _ _
    · rw [h, List.concat_eq_append, List.foldl_concat]
      exact (length_encNat_mono (modData_le _ _)).trans (Nat.le_add_right _ _)
  have hw : (fun x ↦ (encNat (P x)).length + (encNat (v x)).length) ≼ Bs :=
    hP.length_le.add hv.length_le
  have hmem (x : α) (i : ℕ) (hi : i < (l x).length) :
      (encNat (l x)[i]).length ≤ (encList encNat (l x)).length :=
    length_le_encList_of_mem encNat (List.getElem_mem hi)
  have h := foldlWith (encL := encList encNat)
    (step := fun (p : ℕ × ℕ) u (j : ℕ) ↦ modData p.1 (p.2 * u + j)) hpar hl hv
    identifierStep_inSpace
    (Q := fun x ↦ 4 * ((encPair encNat encNat (P x, D x)).length +
      ((encNat (P x)).length + (encNat (v x)).length) + (encList encNat (l x)).length + 1))
    (fun x i hi ↦ by
      have h₁ := hstate x i
      have h₂ := hmem x i hi
      refine (length_encPair _).trans_le ?_
      dsimp only
      rw [length_encPair (enc₁ := encPair encNat encNat)]
      dsimp only
      omega)
    (fun x i _ ↦ hstate x i)
  refine h.weaken ((((((BigOLe.refl _).add (.refl _)).add (.refl _)).add ?_).add hw).add
    hpar.length_le |>.add hl.length_le)
  exact (BigOLe.of_le_linear 4 4 fun _ ↦ le_rfl).trans ((hpar.length_le.add hw).add hl.length_le)

/-- The symbol of a vertex, within the budget. -/
theorem budget_symbol (m : ℕ) {v : α → ℕ} (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (⟨v x % (m + 1), Nat.mod_lt _ m.succ_pos⟩ : Fin (m + 1))) encIn
      (encFinite (Fin (m + 1))) Bs :=
  budget_finite id (budget_finMod m.succ_pos hv)

/-! ### Words of numbers -/

private noncomputable def digitStep : ℕ × List (Letter J) → ℕ × List (Letter J)
  | (N, l) => (N / letterCount J, l ++ [letterOfNat J N])

private theorem iterate_digitStep (n N : ℕ) (l : List (Letter J)) :
    digitStep^[n] (N, l) = (N / letterCount J ^ n, l ++ wordOfNat J n N) := by
  induction n generalizing N l with
  | zero => simp [wordOfNat]
  | succ n ih =>
    rw [Function.iterate_succ_apply, digitStep, ih, wordOfNat, Nat.div_div_eq_div_mul, pow_succ']
    simp

private theorem digitStep_inSpace :
    ComputableInSpace (digitStep (J := J)) (encPair encNat (encWord J))
      (encPair encNat (encWord J)) fun q ↦ (encPair encNat (encWord J) q).length := by
  have hN := fst encNat (encWord J)
  have hletter := budget_finite (encC := encLetter J)
    (fun d ↦ (Fintype.equivFinOfCardEq card_letter).symm d) (budget_finMod letterCount_pos hN)
  exact budget_prod (budget_natDiv hN (budget_const _))
    (budget_snoc (snd encNat (encWord J)) hletter)

/-- **The word of a number**, within a budget that covers the length of the word. -/
theorem budget_wordOfNat {n N : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs)
    (hb : n ≼ Bs) (hN : ComputableInSpace N encIn encNat Bs) :
    ComputableInSpace (fun x ↦ wordOfNat J (n x) (N x)) encIn (encWord J) Bs := by
  let c := Nat.card (Letter J)
  have hletter (l : List (Letter J)) : (encWord J l).length ≤ l.length * (2 * c + 1) :=
    length_encList_le (encLetter J) l fun a _ ↦ (length_encFinite_lt a).le
  have h := budget_iterate (step := digitStep (J := J)) hn
    (budget_prod hN (budget_const (encB := encWord J) []))
    digitStep_inSpace
    (B := fun x ↦ (2 * (encNat (N x)).length + 1) + (2 * c + 1) * n x) (fun x k hk ↦ by
      rw [iterate_digitStep, List.nil_append, length_encPair]
      dsimp only
      have h₁ := length_encNat_mono (Nat.div_le_self (N x) (letterCount J ^ k))
      have h₂ := hletter (wordOfNat J k (N x))
      rw [length_wordOfNat] at h₂
      have h₃ := Nat.mul_le_mul_right (2 * c + 1) hk
      rw [Nat.mul_comm (n x)] at h₃
      omega)
    (((BigOLe.of_le_linear 2 1 fun _ ↦ le_rfl).trans hN.length_le).add
      ((BigOLe.of_le_linear (2 * c + 1) 0 fun _ ↦ le_rfl).trans hb))
  exact h.snd'.of_enc_eq fun x ↦ by rw [iterate_digitStep, List.nil_append]

end Matrix.HierarchyParams.H4RankEnvironment
