/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind

/-!
# BDN compact multi-signatures: algebraic core and typed ROM known-secret-key step

This module formalizes the algebraic core of the Boneh–Drijvers–Neven (BDN) weighted BLS
multi-signature scheme (after [BonehDrijversNeven2018]) over an arbitrary (asymmetric, Type-3)
bilinear map `e : G₀ →ₗ[F] G₁ →ₗ[F] GT`, together with a **fixed-group typed random-oracle model
(ROM) intermediate step** for unweighted BLS multi-signatures in the known-secret-key (proof of
possession) model (after [BonehDrijversNeven2018] and [Boldyreva2003]).

This module does **not** prove the asymptotic word-level multi-signature EUF-CMA theorems of
[BonehDrijversNeven2018] or [Boldyreva2003]: `popToBls` is an uncertified fixed-group typed ROM
reduction without a word-level `IsOraclePPT` certificate, and the plain public-key forking
reduction is not included here. Word-level efficiency certification and asymptotic security remain
open in #5293 and #5739.

For a list of public keys `L = [pk₁, …, pkₙ]` and key-aggregation weights `a : G₁ → List G₁ → F`,
the algebraic scheme is:

* **Key aggregation**: `apk := ∑ᵢ a(pkᵢ, L) • pkᵢ` (`keyAgg`).
* **Signing** by `skᵢ` on hash point `h`: `σᵢ := (a(pkᵢ, L) * skᵢ) • h` (`sign`).
* **Aggregation**: sum `sigs.sum` of signature shares, or weighted sum
  `∑ᵢ a(pkᵢ, L) • σᵢ` of plain BLS signatures (`aggregateWeighted`).
* **Verification**: `e(σ, g₁) = e(h, apk)` (`multiVerify`), two pairings independent of `n`.

## Main definitions

* `Cslib.Crypto.BDN.keyAgg`, `Cslib.Crypto.BDN.sign`, `Cslib.Crypto.BDN.aggregateWeighted`,
  `Cslib.Crypto.BDN.multiVerify`: algebraic BDN key aggregation, share signing, weighted
  aggregation, and verification.
* `Cslib.Crypto.BDN.PopOutput`, `Cslib.Crypto.BDN.PopForger`,
  `Cslib.Crypto.BDN.PopForger.CallBounded`, `Cslib.Crypto.BDN.popKeys`,
  `Cslib.Crypto.BDN.PopWins`, `Cslib.Crypto.BDN.popGame`, `Cslib.Crypto.BDN.popToBls`:
  fixed-group typed ROM known-secret-key unweighted multi-signature game and its zero-loss
  reduction to single-signer typed BLS (`PairingGroupFamily.blsTypedROMScheme`).

## Main results

* `Cslib.Crypto.BDN.multiVerify_honest`, `Cslib.Crypto.BDN.multiVerify_weighted_of_verify`:
  correctness of honest share aggregation and of weighted aggregation of valid plain signatures.
* `Cslib.Crypto.BDN.keyAgg_perm`, `Cslib.Crypto.BDN.multiVerify_perm`,
  `Cslib.Crypto.BDN.multiVerify_unique`: permutation invariance and unique verification.
* `Cslib.Crypto.BDN.unweighted_rogueKey_attack`: with constant weight `1`, the rogue key
  `pk₂ := β • g₁ - pk₁` makes `β • h` verify for `[pk₁, pk₂]`.
* `Cslib.Crypto.BDN.uniform_keyAgg_apply`: in a prime-order group `G` of order `q`, for any
  duplicate-free key list `L` containing a nonzero honest key `pk₁` and any fixed weights for the
  remaining keys, drawing `pk₁`'s weight uniformly from `ZMod q` makes `keyAgg` hit every target
  with probability `q⁻¹`.
* `Cslib.Crypto.BDN.keyAgg_sub_of_agree`, `Cslib.Crypto.BDN.popExtract_verify`,
  `Cslib.Crypto.BDN.forkExtract_eq`, `Cslib.Crypto.BDN.forkExtract_coCdh`: algebraic cancellation,
  zero-loss known-secret-key extraction, and two-run forking extraction.
* `Cslib.Crypto.BDN.PopForger.CallBounded.popToBls`,
  `Cslib.Crypto.BDN.succProbability_popGame_le_single`,
  `Cslib.Crypto.BDN.succProbability_popGame_le_coCdh`: intermediate fixed-group typed ROM
  zero-loss reduction to single-signer typed BLS and Coron co-CDH bound.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018].
* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003][Boldyreva2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (Theorem 15.1, eq. (15.9), p. 629).
-/

public section

namespace Cslib.Crypto.BDN

open Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### The algebraic scheme -/

section Algebraic

variable {F G₀ G₁ GT : Type*} [CommSemiring F] [AddCommMonoid G₀] [AddCommMonoid G₁]
  [AddCommMonoid GT] [Module F G₀] [Module F G₁] [Module F GT]

/-- The BDN aggregate public key `apk := ∑ᵢ a(pkᵢ, L) • pkᵢ` of the key list `L`. -/
@[expose] def keyAgg (a : G₁ → List G₁ → F) (L : List G₁) : G₁ :=
  (L.map fun pk => a pk L • pk).sum

/-- The BDN signature share `(a(pk, L) * sk) • h` of signer `(sk, pk)` in `L` on hash point
`h`. -/
@[expose] def sign (a : G₁ → List G₁ → F) (sk : F) (pk : G₁) (L : List G₁) (h : G₀) : G₀ :=
  (a pk L * sk) • h

/-- Weighted aggregation of plain BLS signatures `σᵢ = skᵢ • h`: `∑ᵢ a(pkᵢ, L) • σᵢ`. -/
@[expose] def aggregateWeighted (a : G₁ → List G₁ → F) (L : List G₁) (sigs : List G₀) : G₀ :=
  (List.zipWith (fun pk σ => a pk L • σ) L sigs).sum

/-- BDN multi-signature verification for key list `L`: `e(σ, g₁) = e(h, keyAgg a L)`. -/
@[expose] def multiVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (a : G₁ → List G₁ → F)
    (L : List G₁) (h σ : G₀) : Prop :=
  e σ g₁ = e h (keyAgg a L)

instance [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (a : G₁ → List G₁ → F)
    (L : List G₁) (h σ : G₀) : Decidable (multiVerify e g₁ a L h σ) :=
  inferInstanceAs (Decidable (e σ g₁ = e h (keyAgg a L)))

variable (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)

/-- Honest shares against a fixed key list `L` pair like the corresponding weighted keys. -/
private theorem pair_sum_honest (a : G₁ → List G₁ → F) (L : List G₁) (h : G₀) (sks : List F) :
    e (sks.map fun sk => sign a sk (sk • g₁) L h).sum g₁ =
      e h ((sks.map (· • g₁)).map fun pk => a pk L • pk).sum := by
  induction sks with
  | nil => simp
  | cons sk sks ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [ih]
    simp only [sign, map_smul, LinearMap.smul_apply, mul_smul]

/-- **Correctness** (after [BonehDrijversNeven2018]): honest BDN signature shares for the signers
`L = sks.map (· • g₁)` sum to a valid multi-signature for `L`. -/
theorem multiVerify_honest (a : G₁ → List G₁ → F) (sks : List F) (h : G₀) :
    multiVerify e g₁ a (sks.map (· • g₁)) h
      (sks.map fun sk => sign a sk (sk • g₁) (sks.map (· • g₁)) h).sum :=
  pair_sum_honest e g₁ a _ h sks

/-- Weighted sums of individually valid signatures pair like the weighted keys. -/
private theorem pair_sum_weighted (h : G₀) (w : G₁ → F) :
    ∀ (L : List G₁) (sigs : List G₀), L.length = sigs.length →
      (∀ i (h₁ : i < sigs.length) (h₂ : i < L.length), e sigs[i] g₁ = e h L[i]) →
      e (List.zipWith (fun pk σ => w pk • σ) L sigs).sum g₁ = e h (L.map fun pk => w pk • pk).sum
  | [], _, _, _ => by simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | pk :: L, σ :: sigs, hlen, hv => by
    have h0 := hv 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := pair_sum_weighted h w L sigs (by simpa using hlen)
      fun i h₁ h₂ => by
        have := hv (i + 1) (by simpa using h₁) (by simpa using h₂)
        simpa only [List.getElem_cons_succ] using this
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, map_add,
      LinearMap.add_apply, ih, map_smul, LinearMap.smul_apply, h0]

/-- **Correctness of weighted aggregation** (after [BonehDrijversNeven2018]): plain BLS signatures
that are individually valid for the keys of `L` combine with weights `a(pkᵢ, L)` into a valid
multi-signature for `L`. -/
theorem multiVerify_weighted_of_verify (a : G₁ → List G₁ → F) (L : List G₁) (h : G₀)
    (sigs : List G₀) (hlen : L.length = sigs.length)
    (hv : ∀ i (h₁ : i < sigs.length) (h₂ : i < L.length), e sigs[i] g₁ = e h L[i]) :
    multiVerify e g₁ a L h (aggregateWeighted a L sigs) :=
  pair_sum_weighted e g₁ h (fun pk => a pk L) L sigs hlen hv

/-- **Order invariance of key aggregation**: permuting `L₁` to `L₂` preserves `keyAgg`, provided
the weights agree on every key in `L₁`. -/
theorem keyAgg_perm {a : G₁ → List G₁ → F} {L₁ L₂ : List G₁} (hp : L₁.Perm L₂)
    (ha : ∀ pk ∈ L₁, a pk L₁ = a pk L₂) : keyAgg a L₁ = keyAgg a L₂ := by
  unfold keyAgg
  rw [List.map_congr_left fun pk hpk => by rw [ha pk hpk]]
  exact (hp.map _).sum_eq

/-- **Order invariance of verification**: a multi-signature for `L₁` verifies for any permutation
`L₂` when the weights agree on every key in `L₁`. -/
theorem multiVerify_perm {a : G₁ → List G₁ → F} {L₁ L₂ : List G₁} (hp : L₁.Perm L₂)
    (ha : ∀ pk ∈ L₁, a pk L₁ = a pk L₂) (h σ : G₀) :
    multiVerify e g₁ a L₁ h σ ↔ multiVerify e g₁ a L₂ h σ := by
  unfold multiVerify
  rw [keyAgg_perm hp ha]

/-- **Unique multi-signatures**: when `σ ↦ e(σ, g₁)` is injective, a key list and hash point have
at most one valid multi-signature. -/
theorem multiVerify_unique (hinj : Function.Injective fun σ : G₀ => e σ g₁)
    {a : G₁ → List G₁ → F} {L : List G₁} {h σ₁ σ₂ : G₀} (h₁ : multiVerify e g₁ a L h σ₁)
    (h₂ : multiVerify e g₁ a L h σ₂) : σ₁ = σ₂ :=
  hinj (h₁.trans h₂.symm)

end Algebraic

/-! ### Rogue keys and weight cancellation -/

section GroupAlgebra

variable {F G₀ G₁ GT : Type*} [CommRing F] [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [Module F G₀] [Module F G₁] [Module F GT]

/-- **Rogue-key attack on unweighted aggregation**: with constant weight `1`, for any honest key
`pk₁`, hash point `h`, and scalar `β`, the rogue key `pk₂ := β • g₁ - pk₁` makes `β • h` a valid
multi-signature for `[pk₁, pk₂]`. -/
theorem unweighted_rogueKey_attack (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ pk₁ : G₁) (h : G₀) (β : F) :
    multiVerify e g₁ (fun _ _ => 1) [pk₁, β • g₁ - pk₁] h (β • h) := by
  simp [multiVerify, keyAgg, map_smul]

/-- Weighted sums over a duplicate-free list whose weights agree except at `pk` differ by the
difference of the weights at `pk`. -/
private theorem sum_map_smul_sub_of_agree (w₁ w₂ : G₁ → F) (pk : G₁) :
    ∀ l : List G₁, l.Nodup → pk ∈ l → (∀ x ∈ l, x ≠ pk → w₁ x = w₂ x) →
      (l.map fun x => w₁ x • x).sum - (l.map fun x => w₂ x • x).sum = (w₁ pk - w₂ pk) • pk
  | [], _, hmem, _ => absurd hmem List.not_mem_nil
  | x :: l, hnd, hmem, hw => by
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxp : x = pk
    · subst hxp
      rw [List.map_congr_left fun y hy => by
        rw [hw y (List.mem_cons_of_mem _ hy) fun h => hx (h ▸ hy)], sub_smul]
      abel
    · have hpl : pk ∈ l := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxp)
      have ih := sum_map_smul_sub_of_agree w₁ w₂ pk l hnd hpl
        fun y hy => hw y (List.mem_cons_of_mem _ hy)
      rw [hw x List.mem_cons_self hxp, ← ih]
      abel

/-- Two aggregate keys of the same duplicate-free list `L ∋ pk` whose weights agree on every key
other than `pk` differ by `(a₁(pk, L) - a₂(pk, L)) • pk`. -/
theorem keyAgg_sub_of_agree {a₁ a₂ : G₁ → List G₁ → F} {L : List G₁} {pk : G₁}
    (hnd : L.Nodup) (hmem : pk ∈ L) (hagree : ∀ x ∈ L, x ≠ pk → a₁ x L = a₂ x L) :
    keyAgg a₁ L - keyAgg a₂ L = (a₁ pk L - a₂ pk L) • pk :=
  sum_map_smul_sub_of_agree (fun x => a₁ x L) (fun x => a₂ x L) pk L hnd hmem hagree

end GroupAlgebra

/-! ### Algebraic extraction lemmas -/

section FieldExtraction

variable {F G₀ G₁ GT : Type*} [Field F] [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [Module F G₀] [Module F G₁] [Module F GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)

/-- **Zero-loss extraction for unweighted multi-signatures with known co-signer keys** (after
[BonehDrijversNeven2018] and [Boldyreva2003]): if `L` is a permutation of `c` copies of `pk`
together with `sks.map (· • g₁)` and `(c : F) ≠ 0`, then a valid unweighted multi-signature `σ`
yields the plain BLS signature `c⁻¹ • (σ - ∑ sk • h)` on `h` under `pk`. -/
theorem popExtract_verify {L : List G₁} {pk : G₁} {c : ℕ} {sks : List F}
    (hL : L.Perm (List.replicate c pk ++ sks.map (· • g₁))) (hc : (c : F) ≠ 0) {h σ : G₀}
    (hσ : multiVerify e g₁ (fun _ _ => 1) L h σ) :
    e ((c : F)⁻¹ • (σ - (sks.map (· • h)).sum)) g₁ = e h pk := by
  have hagg : keyAgg (fun _ _ => (1 : F)) L = (c : F) • pk + (sks.map (· • g₁)).sum := by
    simp only [keyAgg, one_smul, List.map_id']
    rw [hL.sum_eq, List.sum_append, List.sum_replicate, Nat.cast_smul_eq_nsmul]
  have hpair : e (sks.map (· • h)).sum g₁ = e h (sks.map (· • g₁)).sum := by
    simpa [sign, Function.comp_def] using pair_sum_honest e g₁ (fun _ _ => (1 : F)) [] h sks
  have hσ' : e σ g₁ = e h ((c : F) • pk + (sks.map (· • g₁)).sum) := hagg ▸ hσ
  rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hσ', hpair, map_add,
    add_sub_cancel_right, map_smul, inv_smul_smul₀ hc]

/-- **Algebraic forking extraction step** (after [BonehDrijversNeven2018]): two valid
multi-signatures `σ₁, σ₂` for the same duplicate-free key list `L ∋ α • g₁`, on hash points
`r₁ • v` and `r₂ • v` (`r₁, r₂ ≠ 0`), under weights agreeing on `L` except at `α • g₁` and
differing at `α • g₁`, determine `α • v`. -/
theorem forkExtract_eq (hinj : Function.Injective fun σ : G₀ => e σ g₁)
    {a₁ a₂ : G₁ → List G₁ → F} {L : List G₁} {α : F} {v σ₁ σ₂ : G₀} {r₁ r₂ : F}
    (hnd : L.Nodup) (hmem : α • g₁ ∈ L)
    (hagree : ∀ x ∈ L, x ≠ α • g₁ → a₁ x L = a₂ x L) (hdiff : a₁ (α • g₁) L ≠ a₂ (α • g₁) L)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (h₁ : multiVerify e g₁ a₁ L (r₁ • v) σ₁)
    (h₂ : multiVerify e g₁ a₂ L (r₂ • v) σ₂) :
    (a₁ (α • g₁) L - a₂ (α • g₁) L)⁻¹ • (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) = α • v := by
  have hsub := keyAgg_sub_of_agree hnd hmem hagree
  have hδ : a₁ (α • g₁) L - a₂ (α • g₁) L ≠ 0 := sub_ne_zero.mpr hdiff
  apply hinj
  simp only [multiVerify] at h₁ h₂
  have key : e (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) g₁ = e v (keyAgg a₁ L - keyAgg a₂ L) := by
    rw [map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, h₁, h₂, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, inv_smul_smul₀ hr₁, inv_smul_smul₀ hr₂, map_sub]
  change e (_ • _) g₁ = e (α • v) g₁
  rw [map_smul, LinearMap.smul_apply, key, hsub, map_smul, map_smul, smul_smul,
    inv_mul_cancel₀ hδ, one_smul, map_smul, LinearMap.smul_apply]

end FieldExtraction

/-- **Forking extraction in a pairing group family** (algebraic step after
[BonehDrijversNeven2018]): specializes `forkExtract_eq` via
`PairingGroupFamily.pair_right_generator_injective` to recover `(α * β) • g₀`. -/
theorem forkExtract_coCdh (P : PairingGroupFamily) (d : P.G₀.Desc)
    {a₁ a₂ : P.G₁.Carrier d → List (P.G₁.Carrier d) → ZMod (P.G₀.order d)}
    {L : List (P.G₁.Carrier d)} {α β r₁ r₂ : ZMod (P.G₀.order d)} {σ₁ σ₂ : P.G₀.Carrier d}
    (hnd : L.Nodup) (hmem : α • P.G₁.generator d ∈ L)
    (hagree : ∀ x ∈ L, x ≠ α • P.G₁.generator d → a₁ x L = a₂ x L)
    (hdiff : a₁ (α • P.G₁.generator d) L ≠ a₂ (α • P.G₁.generator d) L)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h₁ : multiVerify (P.pair d) (P.G₁.generator d) a₁ L (r₁ • β • P.G₀.generator d) σ₁)
    (h₂ : multiVerify (P.pair d) (P.G₁.generator d) a₂ L (r₂ • β • P.G₀.generator d) σ₂) :
    (a₁ (α • P.G₁.generator d) L - a₂ (α • P.G₁.generator d) L)⁻¹ •
        (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) =
      (α * β) • P.G₀.generator d := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [forkExtract_eq (P.pair d) (P.G₁.generator d) (P.pair_right_generator_injective d) hnd hmem
    hagree hdiff hr₁ hr₂ h₁ h₂, mul_smul]

/-! ### Rogue-key target hitting probability under uniform weight -/

/-- **Uniformity of the weighted aggregate key** (after [BonehDrijversNeven2018]): in a group `G`
of prime order `q`, for any duplicate-free key list `L` containing a nonzero honest key `pk₁`, any
fixed weights `w : G → ZMod q` for the remaining keys, and any `target : G`, drawing `pk₁`'s weight
uniformly from `ZMod q` makes `keyAgg` equal `target` with probability exactly `q⁻¹`. Without
weights the rogue key `target - pk₁` hits `target` with probability `1`
(`unweighted_rogueKey_attack`). -/
theorem uniform_keyAgg_apply {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (hcard : Nat.card G = q) {L : List G} {pk₁ : G}
    (hnd : L.Nodup) (hmem : pk₁ ∈ L) (hpk₁ : pk₁ ≠ 0) (w : G → ZMod q) (target : G) :
    ((PMF.uniformOfFintype (ZMod q)).map fun a₁ =>
      keyAgg (fun pk _ => Function.update w pk₁ a₁ pk) L) target = (q : ℝ≥0∞)⁻¹ := by
  set rest : G := keyAgg (fun pk _ => Function.update w pk₁ 0 pk) L
  have hdecomp : ∀ a₁ : ZMod q,
      keyAgg (fun pk _ => Function.update w pk₁ a₁ pk) L = a₁ • pk₁ + rest := fun a₁ => by
    have hsub := keyAgg_sub_of_agree
      (a₁ := fun pk _ => Function.update w pk₁ a₁ pk)
      (a₂ := fun pk _ => Function.update w pk₁ 0 pk) hnd hmem
      fun x _ hx => by simp [Function.update, hx]
    simp only [Function.update_self, sub_zero] at hsub
    exact eq_add_of_sub_eq hsub
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : q.Prime).ne_zero)
  have hbij : Function.Bijective fun a : ZMod q => a • pk₁ :=
    (smul_left_injective (ZMod q) hpk₁).bijective_of_nat_card_le (by rw [hcard, Nat.card_zmod])
  obtain ⟨a₀, ha₀⟩ := hbij.2 (target - rest)
  simp only [hdecomp]
  rw [PMF.map_apply, tsum_eq_single a₀]
  · simp [eq_sub_iff_add_eq.mp ha₀, PMF.uniformOfFintype_apply, ZMod.card]
  · intro a ha
    have hne : target ≠ a • pk₁ + rest := fun h =>
      ha (hbij.1 ((eq_sub_iff_add_eq.mpr h.symm).trans ha₀.symm))
    simp [hne]

/-! ### Fixed-group typed ROM known-secret-key (PoP) step -/

section KnownSecretKey

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Output of a known-secret-key unweighted multi-signature forger: multiplicity `mult` of the
challenge key, revealed secret keys `coSignerSks` of the co-signers, forged message `msg`, and
candidate multi-signature `sig`. -/
structure PopOutput where
  /-- Multiplicity of the challenge key in the key list. -/
  mult : ℕ
  /-- Revealed secret keys of the co-signers. -/
  coSignerSks : List (ZMod (P.G₀.order d))
  /-- Forged message. -/
  msg : List Bool
  /-- Candidate unweighted multi-signature. -/
  sig : P.G₀.Carrier d

/-- A fixed-group typed ROM forger against unweighted BLS multi-signatures in the known-secret-key
(proof of possession) model: it queries the BLS signer for `pk*` and the random oracle `H₀`, and
outputs a `PopOutput`. -/
structure PopForger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Distribution over the forger's coins. -/
  coins : PMF Coins
  /-- Forging oracle computation calling `Sign` and `H₀`. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (PopOutput P d)

variable {P d}

/-- `A` makes at most `Qs` signing queries and `Qro` random-oracle hash queries on every path. -/
@[expose] def PopForger.CallBounded (A : PopForger P d) (Qs Qro : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded signingCost (A.forge pk coins) Qs ∧
    IsCostBounded hashCost (A.forge pk coins) Qro

/-- Key list consisting of `c` copies of `pk` followed by `sks.map (· • g₁)`. -/
@[expose] def popKeys (pk : P.G₁.Carrier d) (c : ℕ) (sks : List (ZMod (P.G₀.order d))) :
    List (P.G₁.Carrier d) :=
  List.replicate c pk ++ sks.map (· • P.G₁.generator d)

/-- Winning condition for the known-secret-key unweighted multi-signature game: the challenge-key
multiplicity is nonzero modulo the group order, `out.msg` was never queried to the signing oracle,
and `out.sig` is a valid unweighted multi-signature for `popKeys pk out.mult out.coSignerSks` on
`h = H₀(out.msg)`. -/
@[expose] def PopWins (pk : P.G₁.Carrier d) (out : PopOutput P d) (h : P.G₀.Carrier d)
    (signed : List (List Bool)) : Prop :=
  (out.mult : ZMod (P.G₀.order d)) ≠ 0 ∧ out.msg ∉ signed ∧
    multiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => 1)
      (popKeys pk out.mult out.coSignerSks) h out.sig

instance (pk : P.G₁.Carrier d) (out : PopOutput P d) (h : P.G₀.Carrier d)
    (signed : List (List Bool)) : Decidable (PopWins pk out h signed) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Fixed-group typed ROM known-secret-key unweighted multi-signature game (intermediate model step
after [BonehDrijversNeven2018] and [Boldyreva2003]): draws BLS keys, answers `Sign` and `H₀` via
the typed BLS ROM handler, evaluates `H₀(out.msg)`, and tests `PopWins`. -/
noncomputable def popGame (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : PopForger P d) : Game := do
  let keys ← (P.blsTypedROMScheme d).keyGen
  let s ← A.coins
  let ⟨out, cache, signed⟩ ←
    (interpret (handler (P.blsTypedROMScheme d) keys.2) (A.forge keys.1 s)).run ([], [])
  let h ← (oracle (P.G₀.Carrier d) out.msg).run cache
  return decide (PopWins keys.1 out h.1 signed)

/-- Specification equation for `popGame`. -/
theorem popGame_eq (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : PopForger P d) :
    popGame P d A = do
      let keys ← (P.blsTypedROMScheme d).keyGen
      let s ← A.coins
      let ⟨out, cache, signed⟩ ←
        (interpret (handler (P.blsTypedROMScheme d) keys.2) (A.forge keys.1 s)).run ([], [])
      let h ← (oracle (P.G₀.Carrier d) out.msg).run cache
      return decide (PopWins keys.1 out h.1 signed) := by
  rfl

/-- Uncertified fixed-group typed ROM reduction from a known-secret-key unweighted multi-signature
forger to a single-signer typed BLS forger: runs `A`, queries `H₀(out.msg)`, and outputs the
extracted signature `mult⁻¹ • (sig - ∑ sk • h)`. Word-level `IsOraclePPT` certification is tracked
in #5293 and #5739. -/
def popToBls (A : PopForger P d) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge pk s := do
    let out ← A.forge pk s
    let h ← OracleComp.query
      (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (.inr out.msg)
    return (out.msg,
      (out.mult : ZMod (P.G₀.order d))⁻¹ • (out.sig - (out.coSignerSks.map (· • h)).sum))

/-- `popToBls` runs `A.forge`, queries `H₀(out.msg)`, and extracts the single-signer BLS
signature. -/
theorem popToBls_eq (A : PopForger P d) :
    popToBls A =
      { Coins := A.Coins
        coins := A.coins
        forge := fun pk s => do
          let out ← A.forge pk s
          let h ← OracleComp.query
            (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
            (.inr out.msg)
          return (out.msg,
            (out.mult : ZMod (P.G₀.order d))⁻¹ •
              (out.sig - (out.coSignerSks.map (· • h)).sum)) } := by
  rfl

/-- `popToBls` preserves the signing-query budget and adds one random-oracle hash query. -/
theorem PopForger.CallBounded.popToBls {A : PopForger P d} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (popToBls A).CallBounded Qs (Qro + 1) := by
  intro pk s
  refine ⟨((hA pk s).1.bind fun out => (IsCostBounded.query
      (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (Sum.inr out.msg)).bind fun _ =>
    IsCostBounded.pure _ 0).mono (by simp), ((hA pk s).2.bind fun out =>
    (IsCostBounded.query (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
      (P.G₀.Carrier d)) (Sum.inr out.msg)).bind fun _ => IsCostBounded.pure _ 0).mono
      (by simp)⟩

private theorem popGame_apply_true_le_eufCmaGame [Fintype (P.G₀.Carrier d)]
    (A : PopForger P d) :
    popGame P d A true ≤ eufCmaGame (P.blsTypedROMScheme d) (popToBls A) true := by
  unfold popGame eufCmaGame
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun s _ => ?_
  simp only [popToBls, interp_norm, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨out, cache, signed⟩ _ => ?_
  simp only [handler, StateT.run, Probability.PMF.monad_bind_eq_bind,
    Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun hh hhs => ?_
  have hlook := (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _
    (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d)) out.msg _ _ _ hhs).1
  obtain ⟨α, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  change _ ≤ (PMF.map _ ((oracle (P.G₀.Carrier d) out.msg).run hh.2)).bind _ true
  rw [run_oracle_of_lookup_eq_some hlook]
  simp only [PMF.pure_map, PMF.pure_bind]
  by_cases hw : PopWins (α • P.G₁.generator d) out hh.1 signed
  · obtain ⟨hc, hm, hv⟩ := hw
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    have hx := (popExtract_verify (P.pair d) (P.G₁.generator d) (List.Perm.refl _) hc hv).symm
    simp only [hx, hm, decide_true, List.contains_eq_mem, decide_false, Bool.not_false,
      Bool.and_self, PMF.pure_apply]
    split_ifs <;> simp
  · simp [hw]

/-- **Intermediate fixed-group typed ROM step (zero-loss reduction to single-signer BLS)** (after
[BonehDrijversNeven2018] and [Boldyreva2003]): not an asymptotic word-level security theorem (no
`IsOraclePPT` certificate on `popToBls`; tracked in #5293 and #5739). For fixed `d`, the winning
probability of `A` in `popGame` is at most the typed BLS EUF-CMA winning probability of
`popToBls A`. -/
theorem succProbability_popGame_le_single [Fintype (P.G₀.Carrier d)] (A : PopForger P d) :
    Game.succProbability (popGame P d A) ≤
      Game.succProbability (eufCmaGame (P.blsTypedROMScheme d) (popToBls A)) := by
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) (popGame_apply_true_le_eufCmaGame A)

/-- **Intermediate fixed-group typed ROM step (known-secret-key multi-signatures to co-CDH)**
(after [BonehDrijversNeven2018] and [Boldyreva2003]): not an asymptotic word-level security theorem
(`popToBls` lacks a word-level `IsOraclePPT` certificate; tracked in #5293 and #5739). Combines
`succProbability_popGame_le_single` with
`PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le` ([BonehShoup2023], Theorem
15.1, eq. (15.9), p. 629) to bound `popGame` by `2.72 * (Qs + 1)` times the co-CDH winning
probability of `P.blsBankedReduction` on `popToBls A`. -/
theorem succProbability_popGame_le_coCdh [Fintype (P.G₀.Carrier d)] (A : PopForger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (popGame P d A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (popToBls A) (Qs + (Qro + 1) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) :=
  (NNReal.coe_le_coe.mpr (succProbability_popGame_le_single A)).trans
    (P.succProbability_eufCmaGame_blsTypedROMScheme_le d (popToBls A) hA.popToBls)

end KnownSecretKey

end Cslib.Crypto.BDN
