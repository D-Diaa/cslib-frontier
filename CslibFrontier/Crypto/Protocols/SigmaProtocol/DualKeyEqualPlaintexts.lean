/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear

/-!
# Equal plaintexts under two ElGamal keys

For a generator `g`, two ElGamal public keys `u₀, u₁` and ciphertexts `ct₀ = (v₀, e₀)`,
`ct₁ = (v₁, e₁)`, the relation `dualKeyEqualPlaintextsRel g (r₀, r₁)` says
`r₀ • g = v₀`, `r₁ • g = v₁` and `r₀ • u₀ - r₁ • u₁ = e₀ - e₁`; equivalently both ciphertexts
encrypt one common message under their respective keys (`dualKeyEqualPlaintextsRel_iff`). This is
the equal-plaintext statement proved inside the Naor–Yung double-encryption scheme
[NaorYung1990], instantiated with ElGamal, and is the two-key analogue of
`Cslib.Crypto.Protocols.SigmaProtocol.equalPlaintexts` (one key, [BonehShoup2023], Example 20.2).

The witness map `(r₀, r₁) ↦ (r₀ • g, r₁ • g, r₀ • u₀ - r₁ • u₁)` is `ZMod q`-linear, so the
protocol is the generic linear Sigma protocol `SigmaProtocol.linear` of
`CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear` (a Chaum–Pedersen-style proof
[ChaumPedersen1992]), and completeness, special soundness, special HVZK and the Fiat–Shamir NIZK
bounds of `CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK` transfer directly.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsRel`: the relation.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsPsi`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsTarget`: the linear witness map and
  the statement target.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts`: the Sigma protocol.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsRel_iff`: a statement has a witness
  iff the two ciphertexts encrypt one message under the two keys.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintextsPsi_injective`: for prime `q` and
  `g ≠ 0` the witness map is injective (the witness is unique).
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_complete`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_specialSoundness`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_specialHVZK`: completeness, special
  soundness (prime `q`) and special HVZK.
* `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_fiatShamirNIZK_complete`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_fiatShamirNIZK_zk_le`,
  `Cslib.Crypto.Protocols.SigmaProtocol.dualKeyEqualPlaintexts_fiatShamirNIZK_pok_le`: Fiat–Shamir
  NIZK completeness, the query-bounded zero-knowledge bound `Qp * (Qp + Qro) / q ^ 2` and the ROM
  proof-of-knowledge bound.
* `Cslib.Crypto.Protocols.SigmaProtocol.elGamal_dualKeyEqualPlaintextsRel`: honest ElGamal
  encryptions of one message under two `PrimeOrderGroupFamily` keys satisfy the relation and
  decrypt to that message under both secret keys.

## References

* [M. Naor, M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext
  attacks*][NaorYung1990].
* [D. Chaum, T. P. Pedersen, *Wallet databases with observers*][ChaumPedersen1992].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Example 20.2.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Cslib.Crypto

section DualKeyEqualPlaintexts

variable {q : ℕ} {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- The two-key equal-plaintexts relation: a witness `(r₀, r₁)` for public keys `u₀, u₁` and
ciphertexts `ct₀ = (v₀, e₀)`, `ct₁ = (v₁, e₁)` satisfies `r₀ • g = v₀`, `r₁ • g = v₁` and
`r₀ • u₀ - r₁ • u₁ = e₀ - e₁`. -/
@[expose] def dualKeyEqualPlaintextsRel (g : G) (w : ZMod q × ZMod q) :
    G × G × (G × G) × (G × G) → Prop
  | (u₀, u₁, ct₀, ct₁) =>
      w.1 • g = ct₀.1 ∧ w.2 • g = ct₁.1 ∧ w.1 • u₀ - w.2 • u₁ = ct₀.2 - ct₁.2

/-- A statement has a witness iff the two ciphertexts are ElGamal encryptions of one common
message `m` under the keys `u₀` and `u₁`. -/
theorem dualKeyEqualPlaintextsRel_iff (g u₀ u₁ : G) (ct₀ ct₁ : G × G) :
    (∃ r₀ r₁ : ZMod q, dualKeyEqualPlaintextsRel g (r₀, r₁) (u₀, u₁, ct₀, ct₁)) ↔
      ∃ (m : G) (r₀ r₁ : ZMod q), ct₀ = (r₀ • g, r₀ • u₀ + m) ∧ ct₁ = (r₁ • g, r₁ • u₁ + m) := by
  constructor
  · rintro ⟨r₀, r₁, h0, h1, hdiff⟩
    refine ⟨ct₀.2 - r₀ • u₀, r₀, r₁, Prod.ext h0.symm (add_sub_cancel _ _).symm,
      Prod.ext h1.symm ?_⟩
    have h : r₁ • u₁ + (ct₀.2 - r₀ • u₀) = ct₀.2 - (r₀ • u₀ - r₁ • u₁) := by abel
    rw [h, hdiff, sub_sub_cancel]
  · rintro ⟨m, r₀, r₁, rfl, rfl⟩
    exact ⟨r₀, r₁, rfl, rfl, (add_sub_add_right_eq_sub _ _ _).symm⟩

/-- The statement-dependent `ZMod q`-linear witness map
`(r₀, r₁) ↦ (r₀ • g, r₁ • g, r₀ • u₀ - r₁ • u₁)`. -/
@[expose] def dualKeyEqualPlaintextsPsi (g : G) (y : G × G × (G × G) × (G × G)) :
    (ZMod q × ZMod q) →ₗ[ZMod q] (G × G × G) :=
  match y with
  | (u₀, u₁, _) =>
    { toFun := fun w => (w.1 • g, w.2 • g, w.1 • u₀ - w.2 • u₁)
      map_add' := fun w₁ w₂ => by
        refine Prod.ext (add_smul _ _ _) (Prod.ext (add_smul _ _ _) ?_)
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun c w => by
        refine Prod.ext (smul_assoc c w.1 g) (Prod.ext (smul_assoc c w.2 g) ?_)
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, smul_assoc] }

/-- The statement target `(u₀, u₁, (v₀, e₀), (v₁, e₁)) ↦ (v₀, v₁, e₀ - e₁)`. -/
@[expose] def dualKeyEqualPlaintextsTarget : G × G × (G × G) × (G × G) → G × G × G
  | (_, _, ct₀, ct₁) => (ct₀.1, ct₁.1, ct₀.2 - ct₁.2)

private theorem dualKeyPsi_eq_target_iff (g : G) (w : ZMod q × ZMod q)
    (y : G × G × (G × G) × (G × G)) :
    dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y ↔
      dualKeyEqualPlaintextsRel g w y := by
  rcases y with ⟨u₀, u₁, ct₀, ct₁⟩
  simp [dualKeyEqualPlaintextsPsi, dualKeyEqualPlaintextsTarget, dualKeyEqualPlaintextsRel,
    Prod.ext_iff]

/-- For prime `q` and `g ≠ 0` the witness map is injective, so a statement has at most one
witness. -/
theorem dualKeyEqualPlaintextsPsi_injective [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (y : G × G × (G × G) × (G × G)) :
    Function.Injective (dualKeyEqualPlaintextsPsi (q := q) g y) := fun w₁ w₂ h => by
  rcases y with ⟨u₀, u₁, ct₀, ct₁⟩
  simp only [dualKeyEqualPlaintextsPsi, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
  exact Prod.ext
    (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h.1, sub_self])).resolve_right hg))
    (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, h.2.1, sub_self])).resolve_right hg))

variable [NeZero q] {C : Type} [DecidableEq G]

/-- The two-key equal-plaintexts Sigma protocol: `SigmaProtocol.linear` of the witness map
`dualKeyEqualPlaintextsPsi g` with target `dualKeyEqualPlaintextsTarget` and challenge embedding
`ι : C ↪ ZMod q`. -/
@[expose] noncomputable def dualKeyEqualPlaintexts (ι : C ↪ ZMod q) (g : G) :
    SigmaProtocol (ZMod q × ZMod q) (G × G × (G × G) × (G × G)) (G × G × G) C
      (ZMod q × ZMod q) :=
  SigmaProtocol.linear (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι

/-- Completeness of `dualKeyEqualPlaintexts`. -/
theorem dualKeyEqualPlaintexts_complete {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).Complete (dualKeyEqualPlaintextsRel g) :=
  (linear_complete _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mpr h

/-- Special soundness of `dualKeyEqualPlaintexts` for prime `q`. -/
theorem dualKeyEqualPlaintexts_specialSoundness [Fact q.Prime] {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).SpecialSoundness (dualKeyEqualPlaintextsRel (q := q) g)
      (linearExtract ι) :=
  (linear_specialSoundness _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mp h

/-- Special honest-verifier zero knowledge of `dualKeyEqualPlaintexts`. -/
theorem dualKeyEqualPlaintexts_specialHVZK {ι : C ↪ ZMod q} {g : G} :
    (dualKeyEqualPlaintexts ι g).SpecialHVZK (dualKeyEqualPlaintextsRel g)
      (linearSimulate (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι) :=
  (linear_specialHVZK _ _ ι).mono fun w y h => (dualKeyPsi_eq_target_iff g w y).mpr h

/-- Perfect completeness of the Fiat–Shamir NIZK instantiation of `dualKeyEqualPlaintexts`, from
any random-oracle cache. -/
theorem dualKeyEqualPlaintexts_fiatShamirNIZK_complete [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} {w : ZMod q × ZMod q} {y : G × G × (G × G) × (G × G)}
    (hwy : dualKeyEqualPlaintextsRel g w y)
    (cache : List (((G × G × (G × G) × (G × G)) × (G × G × G)) × C)) :
    (do
      let coins ← (dualKeyEqualPlaintexts ι g).commit w y
      let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKProve (dualKeyEqualPlaintexts ι g) w y coins)).run cache
      let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKVerify (dualKeyEqualPlaintexts ι g) y prf)).run cache'
      return acc) = PMF.pure true :=
  fiatShamirNIZK_complete dualKeyEqualPlaintexts_complete hwy cache

/-- Adaptive multi-theorem zero knowledge of the Fiat–Shamir NIZK instantiation: for prime `q`
and `g ≠ 0`, every distinguisher making at most `Qp` prover and `Qro` random-oracle calls has
advantage at most `Qp * (Qp + Qro) / q ^ 2`. -/
theorem dualKeyEqualPlaintexts_fiatShamirNIZK_zk_le [Fact q.Prime] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0)
    {D : OracleComp (NIZKDistinguisherSpec (ZMod q × ZMod q) (G × G × (G × G) × (G × G))
      (G × G × G) C (ZMod q × ZMod q)) Bool} {Qp Qro : ℕ} (hD : NIZKCallBounded D Qp Qro) :
    (Game.advantage
      (fiatShamirNIZKRealGame (dualKeyEqualPlaintexts ι g)
        (fun w y => decide (dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y)) D)
      (fiatShamirNIZKSimGame
        (linearSimulate (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι)
        (fun w y => decide (dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y)) D) :
      ℝ) ≤ Qp * (Qp + Qro) / (q : ℝ) ^ 2 := by
  have h := linear_advantage_fiatShamirNIZKRealGame_simGame_le
    (dualKeyEqualPlaintextsPsi g) dualKeyEqualPlaintextsTarget ι
    (fun _ y _ => dualKeyEqualPlaintextsPsi_injective hg y) hD
  unfold dualKeyEqualPlaintexts
  simpa [Fintype.card_prod, ZMod.card, sq] using h

/-- Random-oracle proof of knowledge for the Fiat–Shamir NIZK instantiation: a prover making at
most `Qro` random-oracle queries convinces the verifier with probability at most
`(Qro + 1) / |C| + √((Qro + 1) · Pr[extraction])`. -/
theorem dualKeyEqualPlaintexts_fiatShamirNIZK_pok_le [Fact q.Prime] [Fintype C] [Nonempty C]
    [DecidableEq C] {ι : C ↪ ZMod q} {g : G}
    (A : NIZKProver (G × G × (G × G) × (G × G)) (G × G × G) C (ZMod q × ZMod q))
    {Qro : ℕ} (y : G × G × (G × G) × (G × G))
    (hQro : ∀ s, OracleComp.IsQueryBounded (A.prove y s) Qro) :
    (Game.succProbability (fiatShamirNIZKPokGame (dualKeyEqualPlaintexts ι g) A y) : ℝ) ≤
      (Qro + 1) / Fintype.card C +
        √((Qro + 1) * Game.succProbability
          (fiatShamirNIZKExtractGame
            (fun w y => dualKeyEqualPlaintextsPsi g y w = dualKeyEqualPlaintextsTarget y)
            (fiatShamirNIZKExtract (dualKeyEqualPlaintexts ι g) (linearExtract ι) A Qro y) y)) :=
  linear_succProbability_fiatShamirNIZKPokGame_le _ _ ι A y hQro

end DualKeyEqualPlaintexts

/-- Honest ElGamal encryptions of one message `m` under two `PrimeOrderGroupFamily` keys
`u₀ = sk₀ • g`, `u₁ = sk₁ • g` satisfy `dualKeyEqualPlaintextsRel` with witness `(r₀, r₁)` and
decrypt to `m` under both secret keys. -/
theorem elGamal_dualKeyEqualPlaintextsRel (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : F.Carrier d) (sk₀ sk₁ r₀ r₁ : ZMod (F.order d)) :
    let u₀ := sk₀ • F.generator d
    let u₁ := sk₁ • F.generator d
    let ct₀ := F.elGamalEncrypt d u₀ m r₀
    let ct₁ := F.elGamalEncrypt d u₁ m r₁
    dualKeyEqualPlaintextsRel (F.generator d) (r₀, r₁) (u₀, u₁, ct₀, ct₁) ∧
      F.elGamalDecrypt d sk₀ ct₀ = m ∧ F.elGamalDecrypt d sk₁ ct₁ = m :=
  ⟨⟨rfl, rfl, by simp [PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt]⟩,
    F.elGamalDecrypt_elGamalEncrypt d sk₀ r₀ m, F.elGamalDecrypt_elGamalEncrypt d sk₁ r₁ m⟩

end Cslib.Crypto.Protocols.SigmaProtocol
