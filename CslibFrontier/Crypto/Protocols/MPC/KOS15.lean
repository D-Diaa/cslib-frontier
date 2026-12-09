/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.CorrelationRobust
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.IKNP
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# KOS '15 Actively Secure Oblivious Transfer Extension (Consistency Check & Hybrid Layer)

This module formalizes the fixed-instance, base-OT-hybrid layer of the Keller–Orsini–Scholl
[KellerOrsiniScholl2015] actively secure oblivious transfer (OT) extension protocol over an
arbitrary finite field `F` (specializing directly to `|F| = 2 ^ s`), extending the passive IKNP
OT extension framework (`CslibFrontier.Crypto.Protocols.MPC.IKNP`,
[IshaiKilianNissimPetrank2003]) with an information-theoretic MAC consistency check backed by
vector oblivious linear evaluation correlations (`CslibFrontier.Crypto.Protocols.VOLE.Basic`).

## Protocol overview

Given parameters `m : ℕ` (extended OTs), `κ : ℕ` (base OTs), and a finite field `F`:

1. **Base OT phase (`batchOTSpec κ (Fin (m + 1) → F)`)**:
   - The sender holds a secret key `Δ : Fin κ → Bool`.
   - The honest receiver holds choice vector `x : Fin m → F`, uniform padding `x_pad : F`
     (combined into `Fin.snoc x x_pad : Fin (m + 1) → F`), and a uniform matrix
     `T : Fin κ → Fin (m + 1) → F`, submitting `(T i, T i + Fin.snoc x x_pad)` in column `i`.
   - A malicious receiver submits arbitrary column pairs `(T i, U i)` with column differences
     `d i = U i - T i`. The sender receives `Q i = if Δ i then U i else T i`.
   - Each column `i` forms a valid `VOLECorrelation F (m + 1)` under the binary key
     `kos15DeltaVec Δ i ∈ {0, 1}` (`kos15ColumnVOLE_valid`).
2. **Consistency check phase**:
   - On random challenge `χ : Fin m → F`, the honest receiver sends
     `x_check = x_pad + ∑ j, χ j * x j` and `t_check i = T i (Fin.last m) + ∑ j, χ j * T i j`.
   - The sender computes `q_check i = Q i (Fin.last m) + ∑ j, χ j * Q i j` and checks
     `kos15Check Δ Q χ x_check t_check`: `∀ i, q_check i = t_check i + if Δ i then x_check else 0`.
3. **Output phase**:
   - For binary choices `r : Fin m → Bool` (`x j = if r j then 1 else 0`) and correlation-robust
     hash family `H : Fin m → (Fin κ → F) → L`, the sender masks `X j b` with
     `H j (q_j - b • Δ_vec)` and the receiver unmasks `Y j (r j)` with `H j t_j`, directly
     generalizing `Cslib.Crypto.Protocols.MPC.iknpMasked`.

## Scope

This module formalizes the standalone fixed-instance, base-OT-hybrid consistency check, exact
malicious-sender simulation, and `ZMod 2` output-phase correlation-robustness advantage identity.
It does **not** prove a uniform PPT security theorem, an asymptotic correlation-robustness
endpoint, or a UC composition theorem replacing the ideal base OTs;
`kos15CorrelationRobustReduction` is a fixed-instance reduction without a word-level `IsPPT`
certificate (tracked in #5293).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.kos15DeltaVec`, `Cslib.Crypto.Protocols.MPC.kos15ChoiceVec`,
  `Cslib.Crypto.Protocols.MPC.kos15MainRow`, `Cslib.Crypto.Protocols.MPC.kos15BaseOTColumns`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestColumns`, `Cslib.Crypto.Protocols.MPC.kos15BaseOTQuery`,
  `Cslib.Crypto.Protocols.MPC.kos15SenderMatrix`, `Cslib.Crypto.Protocols.MPC.kos15ColDiff`:
  base-OT matrix and correlation definitions.
* `Cslib.Crypto.Protocols.MPC.kos15LinComb`, `Cslib.Crypto.Protocols.MPC.kos15HonestXCheck`,
  `Cslib.Crypto.Protocols.MPC.kos15HonestTCheck`, `Cslib.Crypto.Protocols.MPC.kos15QCheck`,
  `Cslib.Crypto.Protocols.MPC.kos15Check`, `Cslib.Crypto.Protocols.MPC.kos15BadCols`,
  `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE`: consistency check and per-column VOLE view.
* `Cslib.Crypto.Protocols.MPC.kos15Masked`, `Cslib.Crypto.Protocols.MPC.kos15ReceiverOutput`:
  output-phase masking and receiver unmasking.
* `Cslib.Crypto.Protocols.MPC.kos15RealSenderView`,
  `Cslib.Crypto.Protocols.MPC.kos15MaliciousSenderSim`: real and simulated base-OT-hybrid sender
  views.
* `Cslib.Crypto.Protocols.MPC.kos15OutputRealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15OutputIdealGame`,
  `Cslib.Crypto.Protocols.MPC.kos15CorrelationRobustReduction`: `ZMod 2` output-phase
  distinguishing games and correlation-robustness reduction.

## Main results

* `Cslib.Crypto.Protocols.MPC.kos15ColumnVOLE_valid`,
  `Cslib.Crypto.Protocols.MPC.kos15QCheck_eq_voleLinearComb`: VOLE validity and linear-combination
  characterization of the sender's check tags.
* `Cslib.Crypto.Protocols.MPC.kos15HonestColumns_zmod2_eq_iknpColumns`,
  `Cslib.Crypto.Protocols.MPC.kos15Masked_zmod2_eq_iknpMasked`: exact `ZMod 2` agreement with
  `iknpColumns` and `iknpMasked`.
* `Cslib.Crypto.Protocols.MPC.kos15_mask_input`, `Cslib.Crypto.Protocols.MPC.kos15_correct`,
  `Cslib.Crypto.Protocols.MPC.kos15_correct_batchOTAnswer`: honest execution passes `kos15Check`,
  maintains the row correlation, and recovers `fun j => X j (r j)`.
* `Cslib.Crypto.Protocols.MPC.kos15_selectiveFailure_bound`: for any `(T, U, χ, x_check, t_check)`,
  passing over uniform `Δ` has probability at most `2 ^ (-(kos15BadCols d χ x_check).card)`.
* `Cslib.Crypto.Protocols.MPC.kos15_inconsistent_columns_prob_eq`: if two columns disagree on
  `Fin m`, the probability over uniform `χ` that some `x_check` avoids marking either bad is
  exactly `|F|⁻¹`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_honestTCheck`,
  `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_pow_two`: with honest `t_check`
  and `Δ i₁ = Δ i₂ = true`, inconsistent columns pass with probability at most `|F|⁻¹` (`2 ^ (-s)`
  when `|F| = 2 ^ s`).
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_pairs`,
  `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness`,
  `Cslib.Crypto.Protocols.MPC.kos15_maliciousReceiver_soundness_of_forall_disagree`: against an
  arbitrary adaptive malicious receiver choosing `(x_check, t_check)` after seeing `χ`, `w`
  disjoint disagreeing pairs (or a subset `S` disagreeing from a reference `x_ref` with at least
  `|S|` agreeing columns, or universal disagreement `≥ w` with `2 * w ≤ κ`) force passing
  probability at most `w / |F| + 2 ^ (-w)`.
* `Cslib.Crypto.Protocols.MPC.kos15_maliciousSender_private`: exact base-OT-hybrid simulation of
  `(Q, x_check, t_check)` against any malicious sender key `Δ` and adaptive challenge strategy
  `advChi`.
* `Cslib.Crypto.Protocols.MPC.kos15_output_correlationRobust_advantage`: exact equality between the
  `ZMod 2` output-phase distinguishing advantage and `Cslib.Crypto.CorrelationRobust.advantage`.

## References

* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015].
* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Finset
open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.VOLE
open Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Protocol Primitives, Base-OT Phase, and VOLE / IKNP Connections -/

section ProtocolDefinitions

/-- Embed a Boolean sender key `Δ : Fin κ → Bool` into `Fin κ → F` via `false ↦ 0, true ↦ 1`. -/
@[expose] def kos15DeltaVec {κ : ℕ} {F : Type*} [Zero F] [One F] (Δ : Fin κ → Bool) : Fin κ → F :=
  fun i => if Δ i then 1 else 0

/-- Embed binary receiver choices `r : Fin m → Bool` into `Fin m → F` via `false ↦ 0, true ↦ 1`. -/
@[expose] def kos15ChoiceVec {m : ℕ} {F : Type*} [Zero F] [One F] (r : Fin m → Bool) : Fin m → F :=
  fun j => if r j then 1 else 0

/-- Extract the `j`-th main (non-padding) row of a column-indexed `(m + 1) × κ` matrix `M`. -/
@[expose] def kos15MainRow {m κ : ℕ} {F : Type*} (M : Fin κ → Fin (m + 1) → F) (j : Fin m) :
    Fin κ → F :=
  fun i => M i j.castSucc

/-- Base-OT column pairs `(T i, U i)` submitted by a (possibly malicious) receiver. -/
@[expose] def kos15BaseOTColumns {m κ : ℕ} {F : Type*}
    (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Bool → (Fin (m + 1) → F) :=
  fun i b => if b then U i else T i

/-- Honest receiver's base-OT column pairs `(T i, T i + Fin.snoc x x_pad)`. -/
@[expose] def kos15HonestColumns {m κ : ℕ} {F : Type*} [Add F]
    (x : Fin m → F) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) :
    Fin κ → Bool → (Fin (m + 1) → F) :=
  kos15BaseOTColumns T (fun i => T i + Fin.snoc x x_pad)

/-- Reversed-role base-OT query tuple for `batchOTSpec κ (Fin (m + 1) → F)`: slot `0` (extension
receiver) submits column pairs `(T, U)` and slot `1` (extension sender) submits key `Δ`. -/
@[expose] def kos15BaseOTQuery {m κ : ℕ} {F : Type}
    (T U : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    (s : Fin 2) → (batchOTSpec κ (Fin (m + 1) → F)).Query () s :=
  Fin.cases (kos15BaseOTColumns T U) (fun _ => Δ)

/-- Matrix `Q` received by the sender from the base OTs: `Q i = if Δ i then U i else T i`. -/
@[expose] def kos15SenderMatrix {m κ : ℕ} {F : Type*}
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => if Δ i then U i else T i

/-- Column differences `d i = U i - T i` of a receiver's base-OT inputs `(T, U)`. -/
@[expose] def kos15ColDiff {m κ : ℕ} {F : Type*} [Sub F]
    (T U : Fin κ → Fin (m + 1) → F) : Fin κ → Fin (m + 1) → F :=
  fun i => U i - T i

/-- The KOS '15 linear combination of a padded column `v : Fin (m + 1) → F` with challenge
`χ : Fin m → F`: `v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc`. -/
@[expose] def kos15LinComb {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (v : Fin (m + 1) → F) : F :=
  v (Fin.last m) + ∑ j : Fin m, χ j * v j.castSucc

/-- Honest receiver's consistency-check scalar `x_check = x_pad + ∑ j, χ j * x j`. -/
@[expose] def kos15HonestXCheck {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (x : Fin m → F) (x_pad : F) : F :=
  x_pad + ∑ j : Fin m, χ j * x j

/-- Honest receiver's consistency-check tag vector `t_check i = kos15LinComb χ (T i)`. -/
@[expose] def kos15HonestTCheck {m κ : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (T : Fin κ → Fin (m + 1) → F) : Fin κ → F :=
  fun i => kos15LinComb χ (T i)

/-- Sender's consistency-check tag vector `q_check i = kos15LinComb χ (Q i)`. -/
@[expose] def kos15QCheck {m κ : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (Q : Fin κ → Fin (m + 1) → F) : Fin κ → F :=
  fun i => kos15LinComb χ (Q i)

/-- The KOS '15 sender consistency check: for every base-OT column `i : Fin κ`,
`q_check i = t_check i + if Δ i then x_check else 0`. -/
@[expose] def kos15Check {m κ : ℕ} {F : Type*} [Semiring F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) : Prop :=
  ∀ i : Fin κ, kos15QCheck χ Q i = t_check i + if Δ i then x_check else 0

instance {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F)
    (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    Decidable (kos15Check Δ Q χ x_check t_check) :=
  inferInstanceAs
    (Decidable (∀ i : Fin κ, kos15QCheck χ Q i = t_check i + if Δ i then x_check else 0))

/-- Sender's output-phase masked OT pairs `X j b + H j (q_j - b • Δ_vec)`, directly generalizing
`Cslib.Crypto.Protocols.MPC.iknpMasked` from `BitString κ` to `Fin κ → F`. -/
@[expose] def kos15Masked {m κ : ℕ} {F L : Type*} [Zero F] [One F] [Sub F] [Add L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (Δ : Fin κ → Bool) (Q : Fin κ → Fin (m + 1) → F) : Fin m → Bool → L :=
  fun j b =>
    X j b + H j (if b then kos15MainRow Q j - kos15DeltaVec Δ else kos15MainRow Q j)

/-- Receiver's output-phase unmasking `Y j (r j) - H j t_j`. -/
@[expose] def kos15ReceiverOutput {m κ : ℕ} {F L : Type*} [Sub L]
    (H : Fin m → (Fin κ → F) → L) (r : Fin m → Bool)
    (T : Fin κ → Fin (m + 1) → F) (Y : Fin m → Bool → L) : Fin m → L :=
  fun j => Y j (r j) - H j (kos15MainRow T j)

/-- Each base-OT column `i : Fin κ` in KOS '15 defines a length-`(m + 1)` VOLE / IT-MAC
correlation authenticating `d i = U i - T i` under the binary MAC key `kos15DeltaVec Δ i`. -/
@[expose] def kos15ColumnVOLE {m κ : ℕ} {F : Type*} [Sub F] [Zero F] [One F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    VOLECorrelation F (m + 1) where
  u := kos15ColDiff T U i
  v := T i
  delta := kos15DeltaVec Δ i
  w := kos15SenderMatrix Δ T U i

private theorem batchOTAnswer_kos15BaseOTQuery {m κ : ℕ} {F : Type}
    (T U : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    batchOTAnswer (kos15BaseOTQuery T U Δ) 1 = kos15SenderMatrix Δ T U :=
  rfl

/-- Every column of the KOS '15 base-OT correlation satisfies `VOLECorrelation.Valid`. -/
theorem kos15ColumnVOLE_valid {m κ : ℕ} {F : Type*} [CommRing F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (i : Fin κ) :
    (kos15ColumnVOLE Δ T U i).Valid := by
  intro j
  cases hΔ : Δ i <;> simp [kos15ColumnVOLE, kos15ColDiff, kos15DeltaVec, kos15SenderMatrix, hΔ]

private theorem kos15LinComb_eq_sum_snoc {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (v : Fin (m + 1) → F) :
    kos15LinComb χ v = ∑ k : Fin (m + 1), (Fin.snoc χ (1 : F) : Fin (m + 1) → F) k * v k := by
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, one_mul, add_comm]
  simp only [kos15LinComb, Fin.snoc_castSucc]

private theorem kos15HonestXCheck_eq_linComb {m : ℕ} {F : Type*} [Semiring F]
    (χ : Fin m → F) (x : Fin m → F) (x_pad : F) :
    kos15HonestXCheck χ x x_pad = kos15LinComb χ (Fin.snoc x x_pad) := by
  simp [kos15HonestXCheck, kos15LinComb, Fin.snoc_last, Fin.snoc_castSucc]

/-- **VOLE linear-combination characterization of the KOS '15 consistency check**: in every column
`i`, the sender's check tag `kos15QCheck χ Q i` equals the IT-MAC linear combination
`kos15HonestTCheck χ T i + if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0`. -/
theorem kos15QCheck_eq_voleLinearComb {m κ : ℕ} {F : Type*} [CommRing F]
    (Δ : Fin κ → Bool) (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (i : Fin κ) :
    kos15QCheck χ (kos15SenderMatrix Δ T U) i =
      kos15HonestTCheck χ T i +
        if Δ i then kos15LinComb χ (kos15ColDiff T U i) else 0 := by
  let coeff : Fin (m + 1) → F := Fin.snoc χ (1 : F)
  have hlin := (kos15ColumnVOLE_valid Δ T U i).linearComb coeff
  change ∑ k : Fin (m + 1), coeff k * kos15SenderMatrix Δ T U i k =
    (∑ k : Fin (m + 1), coeff k * kos15ColDiff T U i k) * kos15DeltaVec Δ i +
      ∑ k : Fin (m + 1), coeff k * T i k at hlin
  simp only [coeff, ← kos15LinComb_eq_sum_snoc] at hlin
  change kos15QCheck χ (kos15SenderMatrix Δ T U) i =
    kos15LinComb χ (kos15ColDiff T U i) * kos15DeltaVec Δ i + kos15HonestTCheck χ T i at hlin
  rw [hlin, add_comm]
  cases hΔ : Δ i <;> simp [kos15DeltaVec, hΔ]

/-- Over `ZMod 2`, dropping the padding row from `kos15HonestColumns` recovers
`Cslib.Crypto.Protocols.MPC.iknpColumns` under `false ↦ 0, true ↦ 1`. -/
theorem kos15HonestColumns_zmod2_eq_iknpColumns {m κ : ℕ}
    (r : Fin m → Bool) (x_pad : ZMod 2) (T : Fin m → BitString κ)
    (T_pad : Fin κ → ZMod 2) (i : Fin κ) (b : Bool) (j : Fin m) :
    kos15HonestColumns (kos15ChoiceVec (F := ZMod 2) r) x_pad
        (fun i' => Fin.snoc (fun j' => if T j' i' then (1 : ZMod 2) else 0) (T_pad i'))
        i b j.castSucc =
      if iknpColumns r T i b j then (1 : ZMod 2) else 0 := by
  cases b
  · simp only [kos15HonestColumns, kos15BaseOTColumns, Bool.false_eq_true, ↓reduceIte,
      Fin.snoc_castSucc, iknpColumns, Bool.false_and]
    cases T j i <;> decide
  · simp only [kos15HonestColumns, kos15BaseOTColumns, ↓reduceIte, Pi.add_apply,
      Fin.snoc_castSucc, kos15ChoiceVec, iknpColumns, Bool.true_and]
    cases r j <;> cases T j i <;> decide

/-- Over `ZMod 2`, `kos15Masked` agrees with `Cslib.Crypto.Protocols.MPC.iknpMasked` when the
main rows of `Q` match `iknpRows` under `false ↦ 0, true ↦ 1`. -/
theorem kos15Masked_zmod2_eq_iknpMasked {m κ : ℕ} {L : Type} [Add L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L)
    (Δ : BitString κ) (Q_main : Fin κ → BitString m) (Q_pad : Fin κ → ZMod 2) :
    kos15Masked H X Δ
        (fun i => Fin.snoc (fun j => if Q_main i j then (1 : ZMod 2) else 0) (Q_pad i)) =
      iknpMasked (fun j v => H j (kos15DeltaVec v)) X Δ Q_main := by
  funext j b
  simp only [kos15Masked, iknpMasked]
  congr 1
  congr 1
  funext i
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, kos15MainRow, Fin.snoc_castSucc, kos15DeltaVec,
      iknpRows]
  · simp only [↓reduceIte, Pi.sub_apply, kos15MainRow, Fin.snoc_castSucc, kos15DeltaVec,
      Pi.add_apply, iknpRows]
    cases Q_main i j <;> cases Δ i <;> decide

end ProtocolDefinitions

/-! ### Correctness of KOS '15 -/

section Correctness

/-- An honest receiver always passes `kos15Check`. -/
theorem kos15Check_honest {m κ : ℕ} {F : Type*} [CommRing F]
    (Δ : Fin κ → Bool) (x : Fin m → F) (x_pad : F)
    (T : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) :
    kos15Check Δ (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)) χ
      (kos15HonestXCheck χ x x_pad) (kos15HonestTCheck χ T) := by
  intro i
  rw [kos15QCheck_eq_voleLinearComb, kos15HonestXCheck_eq_linComb]
  simp [kos15ColDiff]

/-- **Key mask-input identity** (generalizing `Cslib.Crypto.Protocols.MPC.iknp_mask_input` to any
ring `F`): on the chosen branch `b = r j`, the sender's mask input equals the receiver's row
`kos15MainRow T j`; on the unchosen branch `b ≠ r j`, it is shifted by `± kos15DeltaVec Δ`. -/
theorem kos15_mask_input {m κ : ℕ} {F : Type*} [Ring F]
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (j : Fin m) (b : Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)
    (if b then kos15MainRow Q j - kos15DeltaVec Δ else kos15MainRow Q j) =
      if b = r j then kos15MainRow T j
      else if r j then kos15MainRow T j + kos15DeltaVec Δ
      else kos15MainRow T j - kos15DeltaVec Δ := by
  intro Q
  funext i
  cases b <;> cases hr : r j <;> cases hΔ : Δ i <;>
    simp [Q, kos15MainRow, kos15SenderMatrix, kos15ChoiceVec, kos15DeltaVec,
      Fin.snoc_castSucc, hr, hΔ]

/-- For binary choices `r : Fin m → Bool`, an honest execution of KOS '15 delivers `X j (r j)` to
the receiver for every `j : Fin m`. -/
theorem kos15ReceiverOutput_honest {m κ : ℕ} {F L : Type*} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)
    kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) := by
  intro Q
  funext j
  have hmask := kos15_mask_input r x_pad T Δ j (r j)
  simp only [↓reduceIte] at hmask
  simp only [kos15ReceiverOutput, kos15Masked, Q]
  rw [hmask, add_sub_cancel_right]

/-- **Correctness of KOS '15** (after [KellerOrsiniScholl2015]): for any honest receiver with
binary choices `r : Fin m → Bool` (`x = kos15ChoiceVec r`), padding `x_pad : F`, matrix `T`,
sender key `Δ`, and challenge `χ`:
1. The receiver always passes `kos15Check`.
2. Every main entry satisfies `Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0`.
3. The output phase recovers `fun j => X j (r j)`. -/
theorem kos15_correct {m κ : ℕ} {F L : Type*} [CommRing F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F)
    (Δ : Fin κ → Bool) (χ : Fin m → F) :
    let x : Fin m → F := kos15ChoiceVec r
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
    kos15Check Δ Q χ (kos15HonestXCheck χ x x_pad) (kos15HonestTCheck χ T) ∧
      (∀ (i : Fin κ) (j : Fin m), Q i j.castSucc = T i j.castSucc + if Δ i then x j else 0) ∧
      kos15ReceiverOutput H r T (kos15Masked H X Δ Q) = fun j => X j (r j) :=
  ⟨kos15Check_honest Δ (kos15ChoiceVec r) x_pad T χ,
    fun i j => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ, Fin.snoc_castSucc],
    kos15ReceiverOutput_honest H X r x_pad T Δ⟩

/-- Connection of KOS '15 correctness to `Cslib.Crypto.Protocols.MPC.batchOTAnswer`. -/
theorem kos15_correct_batchOTAnswer {m κ : ℕ} {F L : Type} [Ring F] [AddGroup L]
    (H : Fin m → (Fin κ → F) → L) (X : Fin m → Bool → L)
    (r : Fin m → Bool) (x_pad : F) (T : Fin κ → Fin (m + 1) → F) (Δ : Fin κ → Bool) :
    let U := fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad
    let Q := batchOTAnswer (kos15BaseOTQuery T U Δ) 1
    kos15ReceiverOutput H r T (kos15Masked H X Δ Q) =
      batchOTAnswer (Fin.cases X (fun _ => r)) 1 := by
  dsimp only
  rw [batchOTAnswer_kos15BaseOTQuery, kos15ReceiverOutput_honest]
  rfl

end Correctness

/-! ### Malicious Receiver Soundness and Selective-Failure Bounds -/

section MaliciousReceiverSoundness

/-- Columns `i : Fin κ` whose linear combination `kos15LinComb χ (d i)` disagrees with `x_check`. -/
@[expose] def kos15BadCols {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) : Finset (Fin κ) :=
  Finset.univ.filter fun i => kos15LinComb χ (d i) ≠ x_check

private lemma kos15Check_eq_on_badCol {m κ : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    {T U : Fin κ → Fin (m + 1) → F} {χ : Fin m → F} {x_check : F} {t_check : Fin κ → F}
    {Δ₁ Δ₂ : Fin κ → Bool}
    (h₁ : kos15Check Δ₁ (kos15SenderMatrix Δ₁ T U) χ x_check t_check)
    (h₂ : kos15Check Δ₂ (kos15SenderMatrix Δ₂ T U) χ x_check t_check)
    {i : Fin κ} (hi : i ∈ kos15BadCols (kos15ColDiff T U) χ x_check) :
    Δ₁ i = Δ₂ i := by
  have hne : kos15LinComb χ (kos15ColDiff T U i) ≠ x_check := by simpa [kos15BadCols] using hi
  have eq₁ := h₁ i
  have eq₂ := h₂ i
  rw [kos15QCheck_eq_voleLinearComb] at eq₁ eq₂
  cases hb₁ : Δ₁ i <;> cases hb₂ : Δ₂ i
  · rfl
  · simp only [hb₁, Bool.false_eq_true, ↓reduceIte, add_zero] at eq₁
    simp only [hb₂, ↓reduceIte] at eq₂
    exact absurd (add_left_cancel (eq₁ ▸ eq₂)) hne
  · simp only [hb₁, ↓reduceIte] at eq₁
    simp only [hb₂, Bool.false_eq_true, ↓reduceIte, add_zero] at eq₂
    exact absurd (add_left_cancel (eq₂ ▸ eq₁)) hne
  · rfl

private theorem kos15_selectiveFailure_card_le {m κ : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    (Finset.univ.filter fun Δ : Fin κ → Bool =>
      kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check).card ≤
      2 ^ (κ - (kos15BadCols (kos15ColDiff T U) χ x_check).card) := by
  set B := kos15BadCols (kos15ColDiff T U) χ x_check
  set Pass := Finset.univ.filter fun Δ : Fin κ → Bool =>
    kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check
  let restrict : (Fin κ → Bool) → ({i : Fin κ // i ∉ B} → Bool) := fun Δ i => Δ i.val
  have hinj : Set.InjOn restrict (Pass : Set (Fin κ → Bool)) := by
    intro Δ₁ h₁ Δ₂ h₂ hres
    simp only [Finset.mem_coe, Pass, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    funext i
    by_cases hi : i ∈ B
    · exact kos15Check_eq_on_badCol h₁ h₂ hi
    · exact congrFun hres ⟨i, hi⟩
  have hle : Pass.card ≤ (Finset.univ : Finset ({i : Fin κ // i ∉ B} → Bool)).card :=
    Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) hinj
  calc Pass.card
      ≤ Fintype.card ({i : Fin κ // i ∉ B} → Bool) := by simpa using hle
    _ = 2 ^ Fintype.card {i : Fin κ // i ∉ B} := by rw [Fintype.card_fun, Fintype.card_bool]
    _ = 2 ^ (κ - B.card) := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma two_pow_sub_div_eq_zpow_neg {κ k : ℕ} (hk : k ≤ κ) :
    (2 : ℝ) ^ (κ - k) / (2 : ℝ) ^ κ = (2 : ℝ) ^ (-(k : ℤ)) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ κ := by positivity
  have hpow_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  rw [zpow_neg, zpow_natCast, div_eq_iff h2k_pos.ne', ← pow_sub_mul_pow (2 : ℝ) hk]
  field_simp [hpow_ne]

/-- **Selective-failure bound on `Δ`** (after [KellerOrsiniScholl2015]): for any
`(T, U, χ, x_check, t_check)`, the probability over uniform `Δ : Fin κ → Bool` that `kos15Check`
passes is at most `2 ^ (-(kos15BadCols (kos15ColDiff T U) χ x_check).card)`. -/
theorem kos15_selectiveFailure_bound {m κ : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (T U : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (x_check : F) (t_check : Fin κ → F) :
    ((PMF.uniformOfFintype (Fin κ → Bool)).toOuterMeasure
        {Δ : Fin κ → Bool | kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check}).toReal ≤
      (2 : ℝ) ^ (-((kos15BadCols (kos15ColDiff T U) χ x_check).card : ℤ)) := by
  set B := kos15BadCols (kos15ColDiff T U) χ x_check
  have hB_le : B.card ≤ κ := by simpa [Fintype.card_fin] using Finset.card_le_univ B
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcardR :
      ((Finset.univ.filter fun Δ : Fin κ → Bool =>
        kos15Check Δ (kos15SenderMatrix Δ T U) χ x_check t_check).card : ℝ) ≤
      (2 : ℝ) ^ (κ - B.card) := by
    exact_mod_cast kos15_selectiveFailure_card_le T U χ x_check t_check
  have hden : (Fintype.card (Fin κ → Bool) : ℝ) = (2 : ℝ) ^ κ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  rw [hden, ← two_pow_sub_div_eq_zpow_neg hB_le]
  exact div_le_div_of_nonneg_right hcardR (by positivity)

private theorem exists_notMem_kos15BadCols_iff {m κ : ℕ} {F : Type*} [Semiring F] [DecidableEq F]
    (d : Fin κ → Fin (m + 1) → F) (χ : Fin m → F) (i₁ i₂ : Fin κ) :
    (∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check) ↔
      kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂) := by
  simp only [kos15BadCols, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm, fun h => ⟨kos15LinComb χ (d i₁), rfl, h.symm⟩⟩

private theorem kos15_inconsistent_columns_card_eq {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    Fintype.card F *
      (Finset.univ.filter fun χ : Fin m → F =>
        kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)).card =
      Fintype.card (Fin m → F) := by
  let a : Fin m → F := fun j => d i₁ j.castSucc - d i₂ j.castSucc
  have ha₀ : a j₀ ≠ 0 := sub_ne_zero.mpr hne
  let f : (Fin m → F) → F := fun χ => kos15LinComb χ (d i₁) - kos15LinComb χ (d i₂)
  have hshift : ∀ c : F, ∃ e : Equiv.Perm (Fin m → F), ∀ χ, f (e χ) = f χ + c := fun c => by
    let δ : F := c / a j₀
    refine ⟨{
      toFun := fun χ => Function.update χ j₀ (χ j₀ + δ)
      invFun := fun χ => Function.update χ j₀ (χ j₀ - δ)
      left_inv := fun χ => funext fun j => by by_cases hj : j = j₀ <;> simp [hj]
      right_inv := fun χ => funext fun j => by by_cases hj : j = j₀ <;> simp [hj]
    }, fun χ => ?_⟩
    have hf_eq : ∀ χ' : Fin m → F,
        f χ' = (d i₁ (Fin.last m) - d i₂ (Fin.last m)) + ∑ j : Fin m, χ' j * a j := fun χ' => by
      simp only [f, kos15LinComb, a, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hf_eq, hf_eq]
    dsimp only [Equiv.coe_fn_mk]
    have hsum :
        (∑ j : Fin m, Function.update χ j₀ (χ j₀ + δ) j * a j) =
          (∑ j : Fin m, χ j * a j) + δ * a j₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have herase :
          ∑ x ∈ Finset.univ.erase j₀, Function.update χ j₀ (χ j₀ + δ) x * a x =
            ∑ x ∈ Finset.univ.erase j₀, χ x * a x :=
        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
      rw [herase, Function.update_self, add_mul]
      ring
    rw [hsum, div_mul_cancel₀ c ha₀]
    ring
  have hfilt :
      (Finset.univ.filter fun χ : Fin m → F => kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)) =
      (Finset.univ.filter fun χ : Fin m → F => f χ = 0) := by
    ext χ
    simp [f, sub_eq_zero]
  simpa only [hfilt] using Cslib.Probability.card_mul_card_filter_eq_of_shift (f := f) hshift 0

/-- **Inconsistent-column collision probability** (after [KellerOrsiniScholl2015]): if two columns
`i₁, i₂` disagree on some row `j₀ : Fin m`, the probability over uniform `χ : Fin m → F` that some
`x_check` avoids marking either `i₁` or `i₂` as bad equals `(Fintype.card F : ℝ)⁻¹`. -/
theorem kos15_inconsistent_columns_prob_eq {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : Fin κ → Fin (m + 1) → F} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hne : d i₁ j₀.castSucc ≠ d i₂ j₀.castSucc) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check}).toReal =
      (Fintype.card F : ℝ)⁻¹ := by
  have hset :
      {χ : Fin m → F |
        ∃ x_check : F, i₁ ∉ kos15BadCols d χ x_check ∧ i₂ ∉ kos15BadCols d χ x_check} =
      {χ : Fin m → F | kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)} := by
    ext χ
    exact exists_notMem_kos15BadCols_iff d χ i₁ i₂
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq]
  have hcardR :
      (Fintype.card F : ℝ) *
        ((Finset.univ.filter fun χ : Fin m → F =>
          kos15LinComb χ (d i₁) = kos15LinComb χ (d i₂)).card : ℝ) =
      (Fintype.card (Fin m → F) : ℝ) := by
    exact_mod_cast kos15_inconsistent_columns_card_eq hne
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → F) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin m → F)
  rw [div_eq_iff htot_pos.ne', ← hcardR]
  field_simp [hF_pos.ne']

/-- **Malicious receiver soundness with honest `t_check`** (after [KellerOrsiniScholl2015]):
whenever `Δ i₁ = Δ i₂ = true` and `d i₁` differs from `d i₂` on `Fin m`, any adaptive choice
`advX χ` with honest `t_check` passes `kos15Check` with probability at most `(Fintype.card F : ℝ)⁻¹`
over uniform `χ : Fin m → F`. -/
theorem kos15_maliciousReceiver_soundness_honestTCheck {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {Δ : Fin κ → Bool} {i₁ i₂ : Fin κ} {j₀ : Fin m}
    (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (advX : (Fin m → F) → F) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15HonestTCheck χ T)}).toReal ≤
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hsub :
      {χ : Fin m → F |
        kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15HonestTCheck χ T)} ⊆
      {χ : Fin m → F |
        ∃ x_check : F,
          i₁ ∉ kos15BadCols (kos15ColDiff T U) χ x_check ∧
          i₂ ∉ kos15BadCols (kos15ColDiff T U) χ x_check} := by
    intro χ hchk
    refine ⟨advX χ, ?_, ?_⟩
    · have h1 := hchk i₁
      rw [kos15QCheck_eq_voleLinearComb, hΔ₁] at h1
      simp only [↓reduceIte] at h1
      simp [kos15BadCols, add_left_cancel h1]
    · have h2 := hchk i₂
      rw [kos15QCheck_eq_voleLinearComb, hΔ₂] at h2
      simp only [↓reduceIte] at h2
      simp [kos15BadCols, add_left_cancel h2]
  exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.OuterMeasure.mono _ hsub)).trans (kos15_inconsistent_columns_prob_eq hne).le

/-- Specialization of `kos15_maliciousReceiver_soundness_honestTCheck` to a field of size `2 ^ s`:
the passing probability is at most `2 ^ (-s)`. -/
theorem kos15_maliciousReceiver_soundness_pow_two {m κ s : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ s) {T U : Fin κ → Fin (m + 1) → F} {Δ : Fin κ → Bool}
    {i₁ i₂ : Fin κ} {j₀ : Fin m} (hΔ₁ : Δ i₁ = true) (hΔ₂ : Δ i₂ = true)
    (hne : kos15ColDiff T U i₁ j₀.castSucc ≠ kos15ColDiff T U i₂ j₀.castSucc)
    (advX : (Fin m → F) → F) :
    ((PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
        {χ : Fin m → F |
          kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (kos15HonestTCheck χ T)}).toReal ≤
      (2 : ℝ) ^ (-(s : ℤ)) := by
  have h := kos15_maliciousReceiver_soundness_honestTCheck hΔ₁ hΔ₂ hne advX
  rwa [hcard, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg] at h

/-- **Adaptive malicious receiver soundness from `w` disjoint disagreeing column pairs**:
if there are `w` pairwise-disjoint pairs `(a k, b k)` of base-OT columns such that `d (a k)` and
`d (b k)` disagree on `Fin m`, then for any adaptive malicious receiver `(advX, advT)` choosing
`(x_check, t_check)` after observing `χ`, the passing probability over uniform `(Δ, χ)` is at most
`(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_pairs {m κ w : ℕ} {F : Type*} [Field F] [Fintype F]
    {T U : Fin κ → Fin (m + 1) → F} {a b : Fin w → Fin κ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hdisj : ∀ k l : Fin w, a k ≠ b l)
    (hne : ∀ k : Fin w, ∃ j : Fin m,
      kos15ColDiff T U (a k) j.castSucc ≠ kos15ColDiff T U (b k) j.castSucc)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  classical
  set d := kos15ColDiff T U
  set PassAll := Finset.univ.filter fun p : (Fin κ → Bool) × (Fin m → F) =>
    kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)
  set BadChi := Finset.univ.filter fun χ : Fin m → F =>
    ∃ k : Fin w, kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k))
  have hBadChi_mul : BadChi.card * Fintype.card F ≤ w * Fintype.card (Fin m → F) := by
    have hsub : BadChi ⊆ Finset.univ.biUnion fun k : Fin w =>
        Finset.univ.filter fun χ => kos15LinComb χ (d (a k)) = kos15LinComb χ (d (b k)) :=
      fun χ hχ => let ⟨k, hk⟩ := (Finset.mem_filter.mp hχ).2
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp [hk]⟩
    have hle := Nat.mul_le_mul_right (Fintype.card F)
      ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    rw [Finset.sum_mul] at hle
    simpa [mul_comm _ (Fintype.card F),
      fun k => (hne k).elim fun _ hj₀ => kos15_inconsistent_columns_card_eq hj₀] using hle
  have hw_le_κ : w ≤ κ := by
    simpa [Finset.card_image_of_injective _ ha] using Finset.card_le_univ (Finset.univ.image a)
  have hPassAll_le :
      PassAll.card ≤ BadChi.card * 2 ^ κ + Fintype.card (Fin m → F) * 2 ^ (κ - w) := by
    have hsum : ∑ χ : Fin m → F, ((if χ ∈ BadChi then 2 ^ κ else 0) + 2 ^ (κ - w)) =
        BadChi.card * 2 ^ κ + Fintype.card (Fin m → F) * 2 ^ (κ - w) := by
      simp [Finset.sum_add_distrib, Finset.sum_ite_mem]
    rw [← hsum, show PassAll.card = ∑ χ : Fin m → F, (Finset.univ.filter fun Δ : Fin κ → Bool =>
        kos15Check Δ (kos15SenderMatrix Δ T U) χ (advX χ) (advT χ)).card by
      simp only [PassAll, Finset.card_filter, Fintype.sum_prod_type_right]]
    refine Finset.sum_le_sum fun χ _ => ?_
    by_cases hχ : χ ∈ BadChi
    · simpa [hχ] using ((Finset.card_le_univ _).trans_eq (by simp)).trans (Nat.le_add_right _ _)
    · simp only [hχ, ↓reduceIte, zero_add]
      let pick : Fin w → Fin κ := fun k => if kos15LinComb χ (d (a k)) ≠ advX χ then a k else b k
      have hpick : Function.Injective pick := fun k l hkl => by
        dsimp only [pick] at hkl
        split_ifs at hkl <;> first
          | exact ha hkl | exact hb hkl
          | exact absurd hkl (hdisj _ _) | exact absurd hkl.symm (hdisj _ _)
      have hw_le_bad : w ≤ (kos15BadCols d χ (advX χ)).card := by
        simpa [Finset.card_image_of_injective _ hpick] using
          Finset.card_le_card (s := Finset.univ.image pick)
            (t := kos15BadCols d χ (advX χ)) fun i hi => by
          rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
          dsimp only [pick]
          split_ifs with hk
          · simp [kos15BadCols, hk]
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbeq =>
              hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (not_ne_iff.mp hk).trans hbeq.symm⟩)⟩
      exact (kos15_selectiveFailure_card_le T U χ (advX χ) (advT χ)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left hw_le_bad κ))
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hchi_pos : (0 : ℝ) < Fintype.card (Fin m → F) := Nat.cast_pos.mpr Fintype.card_pos
  calc (PassAll.card : ℝ) / ((2 ^ κ * Fintype.card (Fin m → F) : ℕ) : ℝ)
      ≤ ((BadChi.card * 2 ^ κ + Fintype.card (Fin m → F) * 2 ^ (κ - w) : ℕ) : ℝ) / _ :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hPassAll_le) (by positivity)
    _ = (BadChi.card : ℝ) / Fintype.card (Fin m → F) + (2 : ℝ) ^ (κ - w) / (2 : ℝ) ^ κ := by
        push_cast
        field_simp [hchi_pos.ne']
    _ ≤ (w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ)) :=
        add_le_add ((div_le_div_iff₀ hchi_pos (Nat.cast_pos.mpr Fintype.card_pos)).mpr
          (by cast_linarith [hBadChi_mul])) (two_pow_sub_div_eq_zpow_neg hw_le_κ).le

/-- **Malicious receiver soundness for columns disagreeing from a reference vector `x_ref`**
(after [KellerOrsiniScholl2015]): if `S : Finset (Fin κ)` is a set of columns whose main rows
disagree with `x_ref : Fin m → F` and at least `S.card` columns agree with `x_ref`, then against
any adaptive malicious receiver `(advX, advT)`, the passing probability over uniform `(Δ, χ)` is
at most `(S.card : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(S.card : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness {m κ : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F} (x_ref : Fin m → F) (S : Finset (Fin κ))
    (hS_ne : ∀ i ∈ S, ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j)
    (hS_maj : S.card ≤ (Finset.univ.filter fun i : Fin κ =>
      ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (S.card : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(S.card : ℤ)) := by
  set G := Finset.univ.filter fun i : Fin κ =>
    ∀ j : Fin m, kos15ColDiff T U i j.castSucc = x_ref j
  have hSG_disj : Disjoint S G := Finset.disjoint_left.mpr fun i hiS hiG => by
    rcases hS_ne i hiS with ⟨j, hj⟩
    exact hj ((Finset.mem_filter.mp hiG).2 j)
  obtain ⟨eS⟩ : Nonempty (Fin S.card ≃ S) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨eG⟩ : Nonempty (Fin G.card ≃ G) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let a : Fin S.card → Fin κ := fun k => (eS k).val
  let b : Fin S.card → Fin κ := fun k => (eG (Fin.castLE hS_maj k)).val
  have ha : Function.Injective a := Subtype.val_injective.comp eS.injective
  have hb : Function.Injective b :=
    Subtype.val_injective.comp (eG.injective.comp (Fin.castLE_injective hS_maj))
  have hdisj : ∀ k l : Fin S.card, a k ≠ b l := fun k l h => by
    have haS : a k ∈ S := (eS k).property
    have hbG : b l ∈ G := (eG (Fin.castLE hS_maj l)).property
    exact Finset.disjoint_left.mp hSG_disj haS (h ▸ hbG)
  have hne : ∀ k : Fin S.card, ∃ j : Fin m,
      kos15ColDiff T U (a k) j.castSucc ≠ kos15ColDiff T U (b k) j.castSucc := fun k => by
    rcases hS_ne (a k) (eS k).property with ⟨j, hj⟩
    have hbj : kos15ColDiff T U (b k) j.castSucc = x_ref j :=
      (Finset.mem_filter.mp (eG (Fin.castLE hS_maj k)).property).2 j
    exact ⟨j, by rwa [hbj]⟩
  exact kos15_maliciousReceiver_soundness_pairs ha hb hdisj hne advX advT

private lemma exists_disjoint_ne_pairs {α β : Type*} [DecidableEq β] :
    ∀ (w : ℕ) (A : Finset α) (color : α → β),
      2 * w ≤ A.card →
      (∀ c : β, (A.filter fun x => color x = c).card ≤ A.card - w) →
      ∃ (a b : Fin w → α), Function.Injective a ∧ Function.Injective b ∧
        (∀ k l, a k ≠ b l) ∧
        (∀ k, a k ∈ A) ∧ (∀ k, b k ∈ A) ∧ (∀ k, color (a k) ≠ color (b k))
  | 0, _, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | w + 1, A, color, h2w, hcap => by
      classical
      let S : β → Finset α := fun c => A.filter fun x => color x = c
      obtain ⟨c₁, hc₁_mem, hc₁_max⟩ := Finset.exists_max_image (A.image color)
        (fun c => (S c).card) ((Finset.card_pos.mp (by omega)).image color)
      obtain ⟨x₁, hx₁A, hx₁c⟩ := Finset.mem_image.mp hc₁_mem
      have hother_ne : ((A.image color).erase c₁).Nonempty := by_contra fun hempty => by
        have hall : ∀ x ∈ A, color x = c₁ := fun x hx => by_contra fun hne =>
          hempty ⟨color x, Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem color hx⟩⟩
        have : A.card ≤ A.card - (w + 1) := by simpa [Finset.filter_true_of_mem hall] using hcap c₁
        omega
      obtain ⟨c₂, hc₂_mem, hc₂_max⟩ :=
        Finset.exists_max_image ((A.image color).erase c₁) (fun c => (S c).card) hother_ne
      obtain ⟨hc₂_ne, hc₂_in⟩ := Finset.mem_erase.mp hc₂_mem
      obtain ⟨x₂, hx₂A, hx₂c⟩ := Finset.mem_image.mp hc₂_in
      have hx₁₂ : x₁ ≠ x₂ := fun h => hc₂_ne (hx₂c ▸ h ▸ hx₁c)
      have hA'_card : ((A.erase x₁).erase x₂).card = A.card - 2 := by finset_card
      have hcap' : ∀ c : β, (((A.erase x₁).erase x₂).filter fun x => color x = c).card ≤
          ((A.erase x₁).erase x₂).card - w := fun c => by
        rw [Finset.filter_erase, Finset.filter_erase]
        change (((S c).erase x₁).erase x₂).card ≤ _
        by_cases h12 : c = c₁ ∨ c = c₂
        · have : (S c).card ≤ A.card - (w + 1) := hcap c
          rcases h12 with rfl | rfl
          · have : x₁ ∈ S c := Finset.mem_filter.mpr ⟨hx₁A, hx₁c⟩
            finset_card
          · have : x₂ ∈ S c := Finset.mem_filter.mpr ⟨hx₂A, hx₂c⟩
            finset_card
        · rcases not_or.mp h12 with ⟨h1, h2⟩
          rcases (S c).eq_empty_or_nonempty with hemp | ⟨x₃, hx₃⟩
          · simp [hemp]
          · have hle2 : (S c).card ≤ (S c₂).card := hc₂_max c (Finset.mem_erase.mpr
              ⟨h1, (Finset.mem_filter.mp hx₃).2 ▸
                Finset.mem_image_of_mem color (Finset.mem_filter.mp hx₃).1⟩)
            have hle1 : (S c₂).card ≤ (S c₁).card := hc₁_max c₂ hc₂_in
            have hle_er : (((S c).erase x₁).erase x₂).card ≤ (S c).card := by finset_card
            have hsum : (S c₁).card + (S c₂).card + (S c).card ≤ A.card := by
              dsimp only [S]
              clear hA'_card hx₁A hx₂A hx₁₂ hx₁c hx₂c hx₃ hle_er
              finset_card
            omega
      obtain ⟨a, b, ha, hb, hdisj, haA', hbA', hcol⟩ :=
        exists_disjoint_ne_pairs w ((A.erase x₁).erase x₂) color (by omega) hcap'
      have hmemA {x} (hx : x ∈ (A.erase x₁).erase x₂) : x ∈ A :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hne1 {x} (hx : x ∈ (A.erase x₁).erase x₂) : x ≠ x₁ :=
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hne2 {x} (hx : x ∈ (A.erase x₁).erase x₂) : x ≠ x₂ := Finset.ne_of_mem_erase hx
      refine ⟨Fin.cons x₁ a, Fin.cons x₂ b, ?_, ?_, ?_,
        Fin.forall_fin_succ.mpr ⟨hx₁A, fun k => hmemA (haA' k)⟩,
        Fin.forall_fin_succ.mpr ⟨hx₂A, fun k => hmemA (hbA' k)⟩,
        Fin.forall_fin_succ.mpr ⟨hx₁c.symm ▸ hx₂c.symm ▸ hc₂_ne.symm, hcol⟩⟩
      · refine Fin.cases ?_ (fun k => ?_) <;> refine Fin.cases ?_ (fun l => ?_) <;>
          simp [ha.eq_iff, fun k => hne1 (haA' k), Ne.symm]
      · refine Fin.cases ?_ (fun k => ?_) <;> refine Fin.cases ?_ (fun l => ?_) <;>
          simp [hb.eq_iff, fun k => hne2 (hbA' k), Ne.symm]
      · refine Fin.cases ?_ (fun k => ?_) <;> refine Fin.cases ?_ (fun l => ?_) <;>
          simp [hx₁₂, hdisj, fun k => hne2 (haA' k), fun k => hne1 (hbA' k), Ne.symm]

/-- **General adaptive malicious receiver soundness without majority assumption**:
if every candidate vector `x_ref : Fin m → F` disagrees with at least `w` base-OT columns (with
`2 * w ≤ κ`), then against any adaptive malicious receiver `(advX, advT)`, the passing probability
over uniform `(Δ, χ)` is at most `(w : ℝ) / Fintype.card F + (2 : ℝ) ^ (-(w : ℤ))`. -/
theorem kos15_maliciousReceiver_soundness_of_forall_disagree {m κ w : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {T U : Fin κ → Fin (m + 1) → F}
    (h2w : 2 * w ≤ κ)
    (hdisagree : ∀ x_ref : Fin m → F,
      w ≤ (Finset.univ.filter fun i : Fin κ =>
        ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ x_ref j).card)
    (advX : (Fin m → F) → F) (advT : (Fin m → F) → Fin κ → F) :
    ((PMF.uniformOfFintype ((Fin κ → Bool) × (Fin m → F))).toOuterMeasure
        {p : (Fin κ → Bool) × (Fin m → F) |
          kos15Check p.1 (kos15SenderMatrix p.1 T U) p.2 (advX p.2) (advT p.2)}).toReal ≤
      (w : ℝ) / (Fintype.card F : ℝ) + (2 : ℝ) ^ (-(w : ℤ)) := by
  let color : Fin κ → (Fin m → F) := fun i j => kos15ColDiff T U i j.castSucc
  have h2w' : 2 * w ≤ (Finset.univ : Finset (Fin κ)).card := by
    simpa [Fintype.card_fin] using h2w
  have hcap : ∀ c : Fin m → F,
      ((Finset.univ : Finset (Fin κ)).filter fun i => color i = c).card ≤
        (Finset.univ : Finset (Fin κ)).card - w := fun c => by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin κ))) (p := fun i => color i = c)
    have hneq :
        ((Finset.univ : Finset (Fin κ)).filter fun i => ¬ color i = c) =
        (Finset.univ.filter fun i : Fin κ =>
          ∃ j : Fin m, kos15ColDiff T U i j.castSucc ≠ c j) := by
      ext i
      simp [color, Function.ne_iff]
    have hw_le := hdisagree c
    rw [← hneq] at hw_le
    omega
  obtain ⟨a, b, ha, hb, hdisj, _, _, hcol⟩ :=
    exists_disjoint_ne_pairs w (Finset.univ : Finset (Fin κ)) color h2w' hcap
  exact kos15_maliciousReceiver_soundness_pairs ha hb hdisj
    (fun k => Function.ne_iff.mp (hcol k)) advX advT

end MaliciousReceiverSoundness

/-! ### Malicious Sender Privacy (Exact Base-OT-Hybrid Simulation) -/

section MaliciousSenderPrivacy

/-- Real distribution of the receiver's messages `(Q, x_check, t_check)` seen by a malicious sender
holding base-OT key `Δ` and adaptive challenge strategy `advChi`, in the base-OT hybrid model. -/
@[expose] noncomputable def kos15RealSenderView {m κ : ℕ} {F : Type*} [CommRing F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF ((Fin κ → Fin (m + 1) → F) × F × (Fin κ → F)) := do
  let x_pad ← PMF.uniformOfFintype F
  let T ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  let χ := advChi Q
  return (Q, kos15HonestXCheck χ x x_pad, kos15HonestTCheck χ T)

/-- Explicit simulator for a malicious sender in the base-OT hybrid model: samples uniform `Q`,
computes `χ := advChi Q`, samples uniform `x_check : F`, and solves the KOS '15 check equation for
`t_check i = kos15QCheck χ Q i - if Δ i then x_check else 0`. -/
@[expose] noncomputable def kos15MaliciousSenderSim {m κ : ℕ} {F : Type*} [CommRing F] [Fintype F]
    (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    PMF ((Fin κ → Fin (m + 1) → F) × F × (Fin κ → F)) := do
  let Q ← PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)
  let χ := advChi Q
  let x_check ← PMF.uniformOfFintype F
  let t_check : Fin κ → F := fun i => kos15QCheck χ Q i - if Δ i then x_check else 0
  return (Q, x_check, t_check)

private def kos15SenderMatrixEquiv {m κ : ℕ} {F : Type*} [AddGroup F]
    (x : Fin m → F) (x_pad : F) (Δ : Fin κ → Bool) :
    (Fin κ → Fin (m + 1) → F) ≃ (Fin κ → Fin (m + 1) → F) where
  toFun T := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
  invFun Q i := if Δ i then Q i - Fin.snoc x x_pad else Q i
  left_inv T := funext fun i => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]
  right_inv Q := funext fun i => by cases hΔ : Δ i <;> simp [kos15SenderMatrix, hΔ]

/-- **Exact privacy against a malicious sender** (after [KellerOrsiniScholl2015], base-OT hybrid
model): for every receiver input `x : Fin m → F`, malicious sender key `Δ : Fin κ → Bool`, and
adaptive challenge strategy `advChi`, the simulated view `kos15MaliciousSenderSim Δ advChi` has the
exact same `PMF` as `kos15RealSenderView x Δ advChi`. -/
theorem kos15_maliciousSender_private {m κ : ℕ} {F : Type*} [CommRing F] [Fintype F]
    (x : Fin m → F) (Δ : Fin κ → Bool)
    (advChi : (Fin κ → Fin (m + 1) → F) → (Fin m → F)) :
    kos15RealSenderView x Δ advChi = kos15MaliciousSenderSim Δ advChi := by
  let mkView (Q : Fin κ → Fin (m + 1) → F) (x_check : F) :
      PMF ((Fin κ → Fin (m + 1) → F) × F × (Fin κ → F)) :=
    PMF.pure (Q, x_check, fun i => kos15QCheck (advChi Q) Q i - if Δ i then x_check else 0)
  have hreal : kos15RealSenderView x Δ advChi =
      (PMF.uniformOfFintype F).bind fun x_pad =>
        (PMF.uniformOfFintype (Fin κ → Fin (m + 1) → F)).bind fun Q =>
          mkView Q (kos15HonestXCheck (advChi Q) x x_pad) := by
    simp only [kos15RealSenderView, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure]
    congr 1
    funext x_pad
    have hrew : (fun T => PMF.pure
        (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad),
         kos15HonestXCheck (advChi (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)))
           x x_pad,
         kos15HonestTCheck
           (advChi (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad))) T)) =
        fun T => mkView (kos15SenderMatrixEquiv x x_pad Δ T)
          (kos15HonestXCheck (advChi (kos15SenderMatrixEquiv x x_pad Δ T)) x x_pad) := by
      funext T
      let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc x x_pad)
      have ht : kos15HonestTCheck (advChi Q) T =
          fun i => kos15QCheck (advChi Q) Q i -
            if Δ i then kos15HonestXCheck (advChi Q) x x_pad else 0 :=
        funext fun i => eq_sub_iff_add_eq.mpr (kos15Check_honest Δ x x_pad T (advChi Q) i).symm
      change PMF.pure (Q, kos15HonestXCheck (advChi Q) x x_pad, kos15HonestTCheck (advChi Q) T) =
        mkView Q (kos15HonestXCheck (advChi Q) x x_pad)
      rw [ht]
    rw [hrew]
    exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv (kos15SenderMatrixEquiv x x_pad Δ)
      (fun Q => mkView Q (kos15HonestXCheck (advChi Q) x x_pad))
  rw [hreal]
  simp only [kos15MaliciousSenderSim, Cslib.Probability.PMF.monad_bind_eq_bind,
    Cslib.Probability.PMF.monad_pure_eq_pure]
  pmf_swap with Q
  exact Cslib.Probability.PMF.uniformOfFintype_bind_add_right
    (∑ j : Fin m, advChi Q j * x j) (mkView Q)

end MaliciousSenderPrivacy

/-! ### Output-Phase Correlation-Robustness Reduction (`Cslib.Crypto.CorrelationRobust`) -/

section CorrelationRobustBridge

/-- Real output-phase experiment for a semi-honest receiver over `ZMod 2`: samples uniform sender
key `Δ`, matrix `T`, and padding `x_pad`, forms the KOS '15 masked pairs, and runs `D`. -/
@[expose] noncomputable def kos15OutputRealGame {m κ : ℕ} {L : Type} [AddCommGroup L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let Δ ← ProbComp.uniform (Fin κ → Bool)
    let T ← ProbComp.uniform (Fin κ → Fin (m + 1) → ZMod 2)
    let x_pad ← ProbComp.uniform (ZMod 2)
    let Q := kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)
    D (kos15MainRow T, kos15Masked H X Δ Q)

/-- Ideal output-phase experiment: the receiver's chosen entries `X j (r j) + H j (t j)` are real
while the unchosen entries are replaced by independent uniform values `u j : L`. -/
@[expose] noncomputable def kos15OutputIdealGame {m κ : ℕ} {L : Type} [AddCommGroup L] [Fintype L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) : Game :=
  ProbComp.eval do
    let t ← ProbComp.uniform (Fin m → Fin κ → ZMod 2)
    let u ← ProbComp.uniform (Fin m → L)
    D (t, fun j b => if b = r j then X j (r j) + H j (t j) else u j)

/-- Fixed-instance reduction from a KOS '15 output-phase distinguisher `D` to a
`Cslib.Crypto.CorrelationRobust.Adversary` against `H : Fin m → (Fin κ → ZMod 2) → L` (uncertified
at the word level; PPT certification is tracked in #5293). -/
def kos15CorrelationRobustReduction {m κ : ℕ} {L : Type} [Add L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) :
    CorrelationRobust.Adversary m (Fin κ → ZMod 2) L :=
  fun p => D (p.1, fun j b => X j b + if b = r j then H j (p.1 j) else p.2 j)

private def kos15MatrixSplitEquiv (m κ : ℕ) (F : Type*) :
    (Fin κ → Fin (m + 1) → F) ≃ (Fin m → Fin κ → F) × (Fin κ → F) where
  toFun T := (kos15MainRow T, fun i => T i (Fin.last m))
  invFun p i := Fin.snoc (fun j => p.1 j i) (p.2 i)
  left_inv T := funext fun i => funext fun k =>
    Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc, kos15MainRow]) k
  right_inv p := by
    ext j i
    · simp [kos15MainRow, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

private def kos15DeltaVecZMod2Equiv (κ : ℕ) : (Fin κ → Bool) ≃ (Fin κ → ZMod 2) where
  toFun := kos15DeltaVec
  invFun s i := decide (s i ≠ 0)
  left_inv Δ := funext fun i => by cases h : Δ i <;> simp [kos15DeltaVec, h]
  right_inv s := funext fun i => by
    dsimp only [kos15DeltaVec]
    exact (by decide : ∀ x : ZMod 2, (if decide (x ≠ 0) = true then (1 : ZMod 2) else 0) = x) (s i)

/-- **Exact correlation-robustness advantage identity** for the KOS '15 output phase over `ZMod 2`:
every distinguisher's advantage between `kos15OutputRealGame` and `kos15OutputIdealGame` equals
`Cslib.Crypto.CorrelationRobust.advantage H (kos15CorrelationRobustReduction H X r D)`. -/
theorem kos15_output_correlationRobust_advantage {m κ : ℕ} {L : Type}
    [AddCommGroup L] [Fintype L]
    (H : Fin m → (Fin κ → ZMod 2) → L) (X : Fin m → Bool → L) (r : Fin m → Bool)
    (D : (Fin m → Fin κ → ZMod 2) × (Fin m → Bool → L) → ProbComp Bool) :
    Game.advantage (kos15OutputRealGame H X r D) (kos15OutputIdealGame H X r D) =
      CorrelationRobust.advantage H (kos15CorrelationRobustReduction H X r D) := by
  have hreal : kos15OutputRealGame H X r D =
      CorrelationRobust.realGame H (kos15CorrelationRobustReduction H X r D) := by
    have hmask : ∀ (Δ : Fin κ → Bool) (T : Fin κ → Fin (m + 1) → ZMod 2) (x_pad : ZMod 2),
        kos15Masked H X Δ
            (kos15SenderMatrix Δ T (fun i => T i + Fin.snoc (kos15ChoiceVec r) x_pad)) =
          fun j b => X j b + if b = r j then H j (kos15MainRow T j)
            else H j (kos15MainRow T j + kos15DeltaVec Δ) := fun Δ T x_pad => by
      funext j b
      rw [kos15Masked, kos15_mask_input r x_pad T Δ j b]
      by_cases hbr : b = r j
      · simp [hbr]
      · simp only [hbr, ↓reduceIte]
        cases hr : r j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 2
          funext i
          exact (by decide : ∀ x y : ZMod 2, x - y = x + y) _ _
        · simp
    simp only [kos15OutputRealGame, CorrelationRobust.realGame, kos15CorrelationRobustReduction,
      pmf_norm, ProbComp.eval_uniform]
    simp_rw [hmask]
    simp only [PMF.bind_const]
    relabel_uniform (kos15DeltaVecZMod2Equiv κ) with Δ
    have hpad : ∀ f : (Fin m → Fin κ → ZMod 2) → PMF Bool,
        (PMF.uniformOfFintype (Fin m → Fin κ → ZMod 2)).bind f =
        (PMF.uniformOfFintype (Fin m → Fin κ → ZMod 2)).bind fun t =>
          (PMF.uniformOfFintype (Fin κ → ZMod 2)).bind fun _ => f t := fun f => by
      simp only [PMF.bind_const]
    rw [hpad]
    relabel_uniform (kos15MatrixSplitEquiv m κ (ZMod 2))
  have hideal : kos15OutputIdealGame H X r D =
      CorrelationRobust.idealGame (kos15CorrelationRobustReduction H X r D) := by
    simp only [kos15OutputIdealGame, CorrelationRobust.idealGame, kos15CorrelationRobustReduction,
      pmf_norm, ProbComp.eval_uniform]
    congr 1
    funext t
    relabel_uniform (Equiv.addLeft fun j => -X j (!r j)) with w
    congr 3
    funext j b
    cases b <;> cases hr : r j <;> simp [hr]
  rw [hreal, hideal]

end CorrelationRobustBridge

end Cslib.Crypto.Protocols.MPC
