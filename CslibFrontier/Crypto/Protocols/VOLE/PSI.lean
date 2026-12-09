/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.OKVS
public import CslibFrontier.Crypto.Protocols.VOLE.World
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.UniformRelabel

/-!
# VOLE-Based Private Set Intersection from a Linear OKVS

The VOLE-PSI protocol of Rindal and Schoppmann [RindalSchoppmann2021] builds a multi-point
oblivious PRF (OPRF), and from it private set intersection (PSI), from a linear oblivious
key-value store (`Cslib.Crypto.OKVS.LinearOKVS`) [GarimellaPinkasRosulekTrieuYanai2021;
PinkasRosulekTrieuYanai2020] and one vector oblivious linear evaluation (VOLE) correlation of
length `m` (`Cslib.Crypto.Protocols.VOLE.VOLECorrelation`). The receiver holds keys
`Y : Fin nY → K`, the sender holds keys `X : Fin nX → K`, and `H : K → R` is a public key
embedding. From the ideal VOLE functionality the receiver obtains `(u, v)` and the sender obtains
a key `Δ` and tags `w` satisfying `w i = u i * Δ + v i`.

1. The receiver encodes a store `P` with `O.decode P (Y i) = H (Y i)` and sends the witness
   commitment `A = P - u` (`voleReceiverMessage`, `m` ring elements).
2. The sender adjusts its tags `B = w + Δ • A = v + Δ • P` (`voleSenderKey`) and sends its OPRF
   values `senderOPRF x = O.decode B x - Δ * H x` for `x ∈ X` (`voleSenderMessage`, `nX` elements).
3. The receiver evaluates `receiverOPRF y = O.decode v y` and outputs the matches
   (`volePSIOutput`, `volePSIReceiverOutput`).

Because `senderOPRF x = receiverOPRF x + Δ * (O.decode P x - H x)` (`senderOPRF_eq`), the two
OPRF evaluations agree on every encoded key (no false negatives, `inter_subset_volePSIOutput`).
Over a finite field `F`, for any key with `O.decode P x ≠ H x` the sender's value is uniform over
`Δ` (`senderOPRF_uniform`), so each pair collides with probability `1 / |F|`
(`senderOPRF_collision_prob`) and false positives occur with probability at most `nX * nY / |F|`
(`voleOPRF_falsePositive_le`, `volePSIOutput_falsePositive_le`, `volePSIOutput_ne_inter_prob_le`).
In the ideal VOLE functionality (`voleIdealDist`) and the cached ideal VOLE world (`voleWorld`),
the sender's view `((Δ, w), A)` is exactly uniform (`voleIdealDist_map_senderView`,
`voleOPRF_receiver_private`, `volePSISenderViewWorld_eq_uniform`), establishing exact zero-error
receiver privacy.

## Scope and limitations

* False-positive probabilities over `Δ` condition on fixed receiver vectors `(u, v)` and store `P`,
  and require `O.decode P x ≠ H x` for non-member keys `x`. Bounding the probability that an
  OKVS encoding satisfies `O.decode P x ≠ H x` for non-member keys (e.g., via random-oracle or
  row-independence assumptions on the OKVS) is out of scope.
* This module formalizes semi-honest receiver privacy and correctness in the ideal VOLE model;
  malicious security, hashing/cuckoo extensions, and circuit-PSI variants from
  [RindalSchoppmann2021] are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PSI.voleReceiverMessage`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleSenderKey`,
  `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF`,
  `Cslib.Crypto.Protocols.VOLE.PSI.receiverOPRF`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleSenderMessage`: protocol messages and OPRF evaluations.
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSIOutput`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSIReceiverOutput`: PSI outputs.
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSISenderViewProgram`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSISenderViewWorld`: the protocol in `voleWorld` and the
  induced sender-view distribution.
* `Cslib.Crypto.Protocols.VOLE.PSI.volePSITranscript`: the full two-message transcript.

## Main results

* `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF_eq`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_eq_on_mem`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_eq_on_mem_of_encodeDist`,
  `Cslib.Crypto.Protocols.VOLE.PSI.inter_subset_volePSIOutput`: OPRF identity and zero false
  negatives.
* `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF_uniform`,
  `Cslib.Crypto.Protocols.VOLE.PSI.senderOPRF_collision_prob`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_falsePositive_le`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSIOutput_falsePositive_le`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSIOutput_ne_inter_prob_le`: uniformity of non-encoded
  OPRF evaluations, exact `1 / |F|` collision law, and `nX * nY / |F|` false-positive / exact
  intersection bounds.
* `Cslib.Crypto.Protocols.VOLE.PSI.voleIdealDist_map_senderView`,
  `Cslib.Crypto.Protocols.VOLE.PSI.voleOPRF_receiver_private`,
  `Cslib.Crypto.Protocols.VOLE.PSI.volePSISenderViewWorld_eq_uniform`: exact zero-error receiver
  privacy in `voleIdealDist` and `voleWorld`.
* `Cslib.Crypto.Protocols.VOLE.PSI.card_volePSITranscript`,
  `Cslib.Crypto.Protocols.VOLE.PSI.slots_lt_of_floor_rate`: exact transcript cardinality
  `|R| ^ (m + nX)` and rate-to-slot bound `m < (⌊α₁ m⌋ + 1) / α₁`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRosulekTrieuYanai2020]
-/

public section

open Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Probability
open scoped ENNReal

namespace Cslib.Crypto.Protocols.VOLE.PSI

/-! ### 1. The VOLE-based multi-point OPRF -/

section Protocol

variable {K R : Type*} [CommRing R] {m : ℕ}

/-- The receiver's single message `A = P - u`: its OKVS store `P` masked by the VOLE vector `u`
via `voleCommitWitness`. -/
@[expose] def voleReceiverMessage (c : VOLECorrelation R m) (P : Fin m → R) : Fin m → R :=
  voleCommitWitness P c.u

/-- The sender's derived key vector `B = w + A * Δ`, reusing `voleAdjustReceiver`. -/
@[expose] def voleSenderKey (c : VOLECorrelation R m) (A : Fin m → R) : Fin m → R :=
  voleAdjustReceiver c.w A c.delta

variable (O : LinearOKVS K R m) (H : K → R)

/-- The sender's OPRF value at `x`: `O.decode B x - Δ * H x`. -/
@[expose] def senderOPRF (c : VOLECorrelation R m) (P : Fin m → R) (x : K) : R :=
  O.decode (voleSenderKey c (voleReceiverMessage c P)) x - c.delta * H x

/-- The receiver's OPRF value at `y`: `O.decode v y`. -/
@[expose] def receiverOPRF (c : VOLECorrelation R m) (y : K) : R :=
  O.decode c.v y

/-- The sender's single message: its OPRF values on its `nX` keys. -/
@[expose] def voleSenderMessage {nX : ℕ} (c : VOLECorrelation R m) (P : Fin m → R)
    (X : Fin nX → K) : Fin nX → R :=
  fun a => senderOPRF O H c P (X a)

/-- The PSI output: the sender keys whose OPRF value matches some receiver OPRF value. -/
@[expose] def volePSIOutput [DecidableEq K] [DecidableEq R] {nX nY : ℕ}
    (c : VOLECorrelation R m) (P : Fin m → R) (X : Fin nX → K) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image X).filter fun x => ∃ b, senderOPRF O H c P x = receiverOPRF O c (Y b)

/-- The receiver-side PSI output, computed from the sender's message and the receiver's own data:
the receiver keys whose OPRF value appears in the sender's message. -/
@[expose] def volePSIReceiverOutput [DecidableEq K] [DecidableEq R] {nX nY : ℕ}
    (c : VOLECorrelation R m) (msg : Fin nX → R) (Y : Fin nY → K) : Finset K :=
  (Finset.univ.image Y).filter fun y => ∃ a, msg a = receiverOPRF O c y

/-- For a valid VOLE correlation, the sender's derived key is `B = v + Δ • P`. -/
theorem voleSenderKey_eq {c : VOLECorrelation R m} (hc : c.Valid) (P : Fin m → R) :
    voleSenderKey c (voleReceiverMessage c P) = c.v + c.delta • P := by
  funext j
  simp only [voleSenderKey, voleReceiverMessage, voleAdjustReceiver_voleCommitWitness hc,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The OPRF identity**: for a valid correlation,
`senderOPRF x = receiverOPRF x + Δ * (O.decode P x - H x)`. -/
theorem senderOPRF_eq {c : VOLECorrelation R m} (hc : c.Valid) (P : Fin m → R) (x : K) :
    senderOPRF O H c P x = receiverOPRF O c x + c.delta * (O.decode P x - H x) := by
  rw [senderOPRF, receiverOPRF, voleSenderKey_eq hc, LinearOKVS.decode_add,
    LinearOKVS.decode_smul]
  ring

/-- **No false negatives**: on every encoded key the sender and receiver OPRF values agree. -/
theorem voleOPRF_eq_on_mem {nY : ℕ} {c : VOLECorrelation R m} (hc : c.Valid)
    {Y : Fin nY → K} {P : Fin m → R} (hP : ∀ i, O.decode P (Y i) = H (Y i)) (i : Fin nY) :
    senderOPRF O H c P (Y i) = receiverOPRF O c (Y i) := by
  rw [senderOPRF_eq O H hc, hP i, sub_self, mul_zero, add_zero]

/-- Every encoding produced by the affine-fiber encoder of the receiver's keys satisfies the
hypothesis of `voleOPRF_eq_on_mem`. -/
theorem voleOPRF_eq_on_mem_of_encodeDist [Fintype R] {nY : ℕ} {c : VOLECorrelation R m}
    (hc : c.Valid) {Y : Fin nY → K} {Rinv : Matrix (Fin m) (Fin nY) R}
    (hR : O.rowMatrix Y * Rinv = 1) {P : Fin m → R}
    (hP : P ∈ (encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).support) (i : Fin nY) :
    senderOPRF O H c P (Y i) = receiverOPRF O c (Y i) :=
  voleOPRF_eq_on_mem O H hc (fun j => encodeDist_correct O Y hR (H ∘ Y) P hP j) i

/-- The PSI output always contains the true intersection. -/
theorem inter_subset_volePSIOutput [DecidableEq K] [DecidableEq R] {nX nY : ℕ}
    {c : VOLECorrelation R m} (hc : c.Valid) {Y : Fin nY → K} {P : Fin m → R}
    (hP : ∀ i, O.decode P (Y i) = H (Y i)) (X : Fin nX → K) :
    Finset.univ.image X ∩ Finset.univ.image Y ⊆ volePSIOutput O H c P X Y := by
  intro x hx
  obtain ⟨hxX, hxY⟩ := Finset.mem_inter.1 hx
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hxY
  exact Finset.mem_filter.2 ⟨hxX, b, voleOPRF_eq_on_mem O H hc hP b⟩

/-- Membership characterization for the receiver-side PSI output computed from the sender's
message. -/
theorem mem_volePSIReceiverOutput_iff [DecidableEq K] [DecidableEq R] {nX nY : ℕ}
    (c : VOLECorrelation R m) (P : Fin m → R) (X : Fin nX → K) (Y : Fin nY → K) (y : K) :
    y ∈ volePSIReceiverOutput O c (voleSenderMessage O H c P X) Y ↔
      (∃ b, Y b = y) ∧ ∃ a, senderOPRF O H c P (X a) = receiverOPRF O c y := by
  unfold volePSIReceiverOutput voleSenderMessage
  rw [Finset.mem_filter, Finset.mem_image]
  simp

end Protocol

/-! ### 2. False positives -/

section FalsePositive

variable {K F : Type*} [Field F] [Fintype F] {m : ℕ} (O : LinearOKVS K F m) (H : K → F)

/-- **Uniformity of a non-encoded OPRF value**: with the receiver's VOLE vectors `(u, v)` and
store `P` fixed (hence also its message `A = P - u`), if `O.decode P x ≠ H x` then the sender's
OPRF value at `x` is uniformly distributed over the sender's uniform key `Δ`. -/
theorem senderOPRF_uniform (u v P : Fin m → F) {x : K} (hx : O.decode P x ≠ H x) :
    (PMF.uniformOfFintype F).map (fun Δ => senderOPRF O H (voleSample u v Δ) P x) =
      PMF.uniformOfFintype F := by
  relabel_uniform ((Equiv.mulRight₀ (O.decode P x - H x) (sub_ne_zero.2 hx)).trans
    (Equiv.addLeft (O.decode v x))) with Δ
  rw [senderOPRF_eq O H (valid_voleSample u v Δ)]
  simp [receiverOPRF]

/-- **Collision probability of a non-encoded key**: if `O.decode P x ≠ H x`, the sender's OPRF
value at `x` equals the receiver's OPRF value at any `y` with probability exactly `1 / |F|` over
`Δ`. -/
theorem senderOPRF_collision_prob (u v P : Fin m → F) {x : K} (hx : O.decode P x ≠ H x)
    (y : K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | senderOPRF O H (voleSample u v Δ) P x = receiverOPRF O (voleSample u v Δ) y} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hset : {Δ | senderOPRF O H (voleSample u v Δ) P x = receiverOPRF O (voleSample u v Δ) y} =
      (fun Δ => senderOPRF O H (voleSample u v Δ) P x) ⁻¹' {O.decode v y} := by
    ext Δ
    simp [receiverOPRF]
  rw [hset, ← PMF.toOuterMeasure_map_apply, senderOPRF_uniform O H u v P hx,
    PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

/-- **PSI false-positive union bound**: over the sender's uniform key `Δ`, the probability that
some sender key `X a` with `O.decode P (X a) ≠ H (X a)` collides with some receiver OPRF value is
at most `nX * nY / |F|`. -/
theorem voleOPRF_falsePositive_le {nX nY : ℕ} (u v P : Fin m → F) (X : Fin nX → K)
    (Y : Fin nY → K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | ∃ a b, O.decode P (X a) ≠ H (X a) ∧
          senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  have hset : {Δ | ∃ a b, O.decode P (X a) ≠ H (X a) ∧
      senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} =
      ⋃ a, ⋃ b, {Δ | O.decode P (X a) ≠ H (X a) ∧
        senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} := by
    ext Δ
    simp
  have hab : ∀ a b, (PMF.uniformOfFintype F).toOuterMeasure {Δ | O.decode P (X a) ≠ H (X a) ∧
      senderOPRF O H (voleSample u v Δ) P (X a) = receiverOPRF O (voleSample u v Δ) (Y b)} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ := fun a b => by
    by_cases hx : O.decode P (X a) = H (X a)
    · simp [hx]
    · rw [← senderOPRF_collision_prob O H u v P hx (Y b)]
      exact (PMF.uniformOfFintype F).toOuterMeasure.mono fun Δ hΔ => hΔ.2
  rw [hset]
  calc _ ≤ ∑ a, (PMF.uniformOfFintype F).toOuterMeasure (⋃ b, {Δ | O.decode P (X a) ≠ H (X a) ∧
          senderOPRF O H (voleSample u v Δ) P (X a) =
            receiverOPRF O (voleSample u v Δ) (Y b)}) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin nX, ∑ _b : Fin nY, (Fintype.card F : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun a _ =>
          (MeasureTheory.measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun b _ => hab a b)
    _ = (nX * nY : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, Finset.card_univ, div_eq_mul_inv, mul_assoc]

/-- PSI false positives, stated on the PSI output: the probability over `Δ` that the output
contains some key `x` with `O.decode P x ≠ H x` is at most `nX * nY / |F|`. -/
theorem volePSIOutput_falsePositive_le [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (u v P : Fin m → F) (X : Fin nX → K) (Y : Fin nY → K) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | ∃ x ∈ volePSIOutput O H (voleSample u v Δ) P X Y, O.decode P x ≠ H x} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  refine le_trans ((PMF.uniformOfFintype F).toOuterMeasure.mono ?_)
    (voleOPRF_falsePositive_le O H u v P X Y)
  rintro Δ ⟨x, hx, hne⟩
  obtain ⟨hxX, b, hb⟩ := Finset.mem_filter.1 hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxX
  exact ⟨a, b, hne, hb⟩

/-- **Exact intersection recovery with high probability**: if `P` encodes `H` on the receiver's
keys and every sender key outside the receiver's set decodes to a value different from its
embedding, then the PSI output equals the true intersection except with probability at most
`nX * nY / |F|` over the sender's key `Δ`. -/
theorem volePSIOutput_ne_inter_prob_le [DecidableEq K] [DecidableEq F] {nX nY : ℕ}
    (u v : Fin m → F) {P : Fin m → F} {X : Fin nX → K} {Y : Fin nY → K}
    (hP : ∀ i, O.decode P (Y i) = H (Y i))
    (hXY : ∀ a, X a ∉ Finset.univ.image Y → O.decode P (X a) ≠ H (X a)) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {Δ | volePSIOutput O H (voleSample u v Δ) P X Y ≠
          Finset.univ.image X ∩ Finset.univ.image Y} ≤
      (nX * nY : ℝ≥0∞) / Fintype.card F := by
  refine le_trans ((PMF.uniformOfFintype F).toOuterMeasure.mono ?_)
    (volePSIOutput_falsePositive_le O H u v P X Y)
  intro Δ hΔ
  have hsub := inter_subset_volePSIOutput O H (valid_voleSample u v Δ) hP X
  obtain ⟨x, hx, hxinter⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub (Ne.symm hΔ))
  obtain ⟨hxX, -⟩ := Finset.mem_filter.1 hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxX
  exact ⟨X a, hx, hXY a fun hY => hxinter (Finset.mem_inter.2 ⟨hxX, hY⟩)⟩

end FalsePositive

/-! ### 3. Receiver privacy -/

section Privacy

variable {K R : Type*} [CommRing R] [Fintype R] {m : ℕ}

/-- **Exact receiver privacy against the sender (fixed store)**: in the ideal VOLE functionality,
the sender's view `((Δ, w), A)` with `A = P - u` is exactly uniform, whatever the store `P`. -/
theorem voleIdealDist_map_senderView (P : Fin m → R) :
    (voleIdealDist R m).map (fun c => (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((R × (Fin m → R)) × (Fin m → R)) := by
  let e : (Fin m → R) × (Fin m → R) × R ≃ (R × (Fin m → R)) × (Fin m → R) :=
    { toFun := fun ⟨u, v, Δ⟩ => ((Δ, fun i => u i * Δ + v i), P - u)
      invFun := fun ⟨⟨Δ, w⟩, A⟩ => (P - A, fun i => w i - (P - A) i * Δ, Δ)
      left_inv := fun ⟨u, v, Δ⟩ => by
        refine Prod.ext (sub_sub_cancel P u) (Prod.ext ?_ rfl)
        funext i
        simp only [sub_sub_cancel, add_sub_cancel_left]
      right_inv := fun ⟨⟨Δ, w⟩, A⟩ => by
        refine Prod.ext (Prod.ext rfl ?_) (sub_sub_cancel P A)
        funext i
        exact add_sub_cancel _ _ }
  simp only [voleIdealDist, pmf_norm, VOLECorrelation.receiverView, voleReceiverMessage,
    voleCommitWitness, voleSample]
  relabel_uniform e with x

/-- **Exact zero-error receiver privacy of VOLE-PSI**: in the ideal VOLE functionality, the
sender's entire view `((Δ, w), A)` is exactly uniform and hence independent of the receiver's set
`Y`, for any linear OKVS, key embedding `H`, and reconstruction matrix `Rinv`. -/
theorem voleOPRF_receiver_private {nY : ℕ} (O : LinearOKVS K R m) (H : K → R)
    (Y : Fin nY → K) (Rinv : Matrix (Fin m) (Fin nY) R) :
    ((encodeDist (O.rowMatrix Y) Rinv (H ∘ Y)).bind fun P =>
      (voleIdealDist R m).map fun c => (c.receiverView, voleReceiverMessage c P)) =
      PMF.uniformOfFintype ((R × (Fin m → R)) × (Fin m → R)) := by
  simp only [voleIdealDist_map_senderView, PMF.bind_const]

end Privacy

/-! ### 4. The sender's view in the cached ideal VOLE world -/

section World

open Cslib

variable {R : Type} [CommRing R] [Fintype R] {m : ℕ}

/-- The PSI program in one session of the cached ideal VOLE world, recording the PSI sender's
view: the receiver reads its VOLE vectors `(u, v)` through the sender interface of the
correlation and sends `A = P - u`, while the PSI sender reads its share `(Δ, w)` through the
receiver interface. -/
@[expose] noncomputable def volePSISenderViewProgram (P : Fin m → R) :
    ProbOracleComp (voleSenderSpec R m ⊕ₒ voleReceiverSpec R m)
      ((R × (Fin m → R)) × (Fin m → R)) := do
  let uv ← ProbOracleComp.query (Sum.inl ())
  let share ← ProbOracleComp.query (Sum.inr ())
  return (share, voleCommitWitness P uv.1)

/-- The law of the PSI sender's view in one session of `voleWorld`. -/
@[expose] noncomputable def volePSISenderViewWorld (P : Fin m → R) :
    PMF ((R × (Fin m → R)) × (Fin m → R)) :=
  (voleWorld R m).eval (volePSISenderViewProgram P)

/-- **Exact zero-error receiver privacy in `voleWorld`**: the PSI sender's view in the cached
ideal VOLE world is exactly uniform, for every receiver store `P`. -/
theorem volePSISenderViewWorld_eq_uniform (P : Fin m → R) :
    volePSISenderViewWorld P = PMF.uniformOfFintype ((R × (Fin m → R)) × (Fin m → R)) := by
  rw [← voleIdealDist_map_senderView P]
  unfold volePSISenderViewWorld volePSISenderViewProgram
  simp only [voleWorld_eval, interp_norm, pmf_norm, ProbOracleComp.query, OracleComp.sumHandler,
    VOLECorrelation.senderView, PMF.map]
  rfl

end World

/-! ### 5. Communication -/

section Communication

variable {K R : Type*} [CommRing R] {m : ℕ}

/-- The full VOLE-PSI transcript: the receiver's `m` ring elements `A = P - u` followed by the
sender's `nX` OPRF values. -/
@[expose] def volePSITranscript (O : LinearOKVS K R m) (H : K → R) {nX : ℕ}
    (c : VOLECorrelation R m) (P : Fin m → R) (X : Fin nX → K) : (Fin m → R) × (Fin nX → R) :=
  (voleReceiverMessage c P, voleSenderMessage O H c P X)

/-- **Communication**: the transcript consists of exactly `m + nX` ring elements. -/
theorem card_volePSITranscript {S : Type*} [Fintype S] (m nX : ℕ) :
    Fintype.card ((Fin m → S) × (Fin nX → S)) = Fintype.card S ^ (m + nX) := by
  simp [Fintype.card_prod, pow_add]

/-- At OKVS rate `α₁ > 0` with `nY = ⌊α₁ m⌋` receiver keys, the receiver's message has
`m < (nY + 1) / α₁` elements. -/
theorem slots_lt_of_floor_rate (m : ℕ) {α₁ : ℝ} (hα₁ : 0 < α₁) :
    (m : ℝ) < ((⌊α₁ * (m : ℝ)⌋₊ : ℝ) + 1) / α₁ := by
  rw [lt_div_iff₀ hα₁, mul_comm]
  exact Nat.lt_floor_add_one _

end Communication

end Cslib.Crypto.Protocols.VOLE.PSI
