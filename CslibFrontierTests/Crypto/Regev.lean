/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Crypto.Computational.GPVIBE
import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Parameters
import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Crypto.Computational.LWE.Regev.Security
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
Regression clients for Regev and dual-Regev encryption: concrete encryptions and decryptions with
nonzero errors, a gadget preimage sampler satisfying the trapdoor interface, and the growing
GSW parameter family, which satisfies every correctness and security premise apart from its
decision-LWE assumption.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Regev

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Regev Turing.MultiTapeTM
open scoped Matrix

/-! ### Regev -/

private def toyB : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 4)) := !![3; 7]
private def toySecret : Fin 1 → ZMod (2 ^ 4) := ![5]
private def toyError : Fin 2 → ℤ := ![1, -1]

-- Both bits round-trip with nonzero errors of both signs, and the coins select the noise.
example : decrypt toySecret
      (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) false ![true, false])
      = false ∧
    decrypt toySecret
      (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) true ![true, true])
      = true ∧
    noise ![true, false] toyError = 1 := by
  decide +kernel

-- The generic correctness theorem covers this instance: `4 * (2 * 1) < 2 ^ 4`.
example (μ : Bool) (x : Fin 2 → Bool) :
    decrypt toySecret (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) μ x)
      = μ :=
  decrypt_encryptWithCoins toyB toySecret toyError μ x (by norm_num) (bound := 1)
    (by decide) (by norm_num)

-- Without a noise margin, decryption can fail: errors of `±4` cross the quarter boundary.
example : decrypt toySecret
    (encryptWithCoins (LWE.publicMatrixInt toyB toySecret ![4, 0]) false ![true, false])
      = true := by
  decide +kernel

-- The parameter family's fresh-noise margin gives zero-error correctness for every generated key.
example (security : ℕ) (μ : Bool)
    {keys : PublicKey (Homomorphic.GSW.Parameters.dimension security)
        (Homomorphic.GSW.Parameters.samples security) (Homomorphic.GSW.Parameters.width security) ×
      (Fin (Homomorphic.GSW.Parameters.dimension security) →
        ZMod (2 ^ Homomorphic.GSW.Parameters.width security))}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGen
      (Homomorphic.GSW.Parameters.dimension security) (Homomorphic.GSW.Parameters.samples security)
      (Homomorphic.GSW.Parameters.width security)
      (Homomorphic.GSW.Parameters.noise security))).support)
    {c : Ciphertext (Homomorphic.GSW.Parameters.dimension security)
      (Homomorphic.GSW.Parameters.width security)}
    (hc : c ∈ (ProbComp.eval (encrypt keys.1 μ)).support) : decrypt keys.2 c = μ := by
  have hmargin := Homomorphic.GSW.Parameters.fresh_margin security
  rw [Nat.mul_assoc] at hmargin
  exact keyGen_encrypt_correct (Homomorphic.GSW.Parameters.width_pos security) hmargin hkeys μ hc

-- An adaptive two-query adversary: the second query depends on the first ciphertext.
private noncomputable def adaptiveAdversary :
    LoRAdversary 1 2 4 (List (Ciphertext 1 4)) where
  start _ := PMF.pure []
  query transcript := PMF.pure (⟨false, (transcript.headD 0) 0 == 0⟩, transcript)
  receive transcript c := c :: transcript
  guess transcript := PMF.pure ((transcript.headD 0) 0 == 0)

-- The two-query bound applies to this adaptive adversary (numerically trivial at these sizes).
example : (Game.advantage
      (lorGame (PMF.uniformOfFintype (PublicKey 1 2 4)) 2 adaptiveAdversary false)
      (lorGame (PMF.uniformOfFintype (PublicKey 1 2 4)) 2 adaptiveAdversary true) : ℝ) ≤
    2 * Real.sqrt ((2 : ℝ) ^ ((1 + 1) * 4) / (2 : ℝ) ^ 2) := by
  exact_mod_cast lorGame_uniform_advantage_le 2 adaptiveAdversary

-- The reduction covers this adversary under the generated-key law with the actual noise law.
example : (Game.advantage
      (lorGame (LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)) 2 adaptiveAdversary false)
      (lorGame (LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)) 2 adaptiveAdversary
        true) : ℝ) ≤
    Game.advantage
        ((LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)).bind
          (lorDistinguisher 2 adaptiveAdversary false))
        ((PMF.uniformOfFintype (PublicKey 1 2 4)).bind (lorDistinguisher 2 adaptiveAdversary false))
      + Game.advantage
        ((LWE.publicMatrixLaw 1 2 (LWE.noiseLaw 4 1)).bind
          (lorDistinguisher 2 adaptiveAdversary true))
        ((PMF.uniformOfFintype (PublicKey 1 2 4)).bind (lorDistinguisher 2 adaptiveAdversary true))
      + 2 * Real.sqrt ((2 : ℝ) ^ ((1 + 1) * 4) / (2 : ℝ) ^ 2) := by
  exact_mod_cast lorGame_advantage_le (LWE.noiseLaw 4 1) 2 adaptiveAdversary

-- A uniform PPT adversary choosing its messages from the public key and keeping it as state.
private def keyAdversary : Encryption.Adversary where
  choose _ pk := pure ((pk.headD false, !pk.headD false), pk)
  guess _ state ciphertext := pure (state.headD false ^^ ciphertext.headD false)

private theorem keyAdversary_isPPT : keyAdversary.IsPPT := by
  constructor <;> simp only [keyAdversary] <;> ppt

-- The honest encryption and decryption programs are strict PPT / polynomial-time for the
-- growing parameter family, and decrypt every generated key and ciphertext with zero error.
example : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => encryptSerialized (Homomorphic.GSW.Parameters.dimension p.1)
      (Homomorphic.GSW.Parameters.samples p.1) (Homomorphic.GSW.Parameters.width p.1)
      p.2.1 p.2.2) :=
  isPPTOn_encryptSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

example : ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool =>
      decryptSerialized (Homomorphic.GSW.Parameters.dimension p.1)
        (Homomorphic.GSW.Parameters.width p.1) p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encBits)) encBool :=
  computableInPolyTime_decryptSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

-- Both bits round-trip on raw serialized keys and noisy ciphertexts via `decryptSerialized`.
example :
    decryptSerialized 1 4 (LWE.serializeSecret toySecret)
      (encryptWithCoinsSerialized 1 2 4
        (LWE.serializePublicMatrix (LWE.publicMatrixInt toyB toySecret toyError))
        false [true, false]) = false ∧
    decryptSerialized 1 4 (LWE.serializeSecret toySecret)
      (encryptWithCoinsSerialized 1 2 4
        (LWE.serializePublicMatrix (LWE.publicMatrixInt toyB toySecret toyError))
        true [true, true]) = true ∧
    decodeCiphertext 1 4
      (serializeCiphertext
        (encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) true ![true, true])) =
      encryptWithCoins (LWE.publicMatrixInt toyB toySecret toyError) true ![true, true] := by
  decide +kernel

example (security : ℕ) (μ : Bool) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (LWE.keyGenSerialized
      (Homomorphic.GSW.Parameters.dimension security) (Homomorphic.GSW.Parameters.samples security)
      (Homomorphic.GSW.Parameters.width security)
      (Homomorphic.GSW.Parameters.noise security))).support)
    {ciphertext : List Bool}
    (hc : ciphertext ∈ (ProbComp.eval (encryptSerialized
      (Homomorphic.GSW.Parameters.dimension security) (Homomorphic.GSW.Parameters.samples security)
      (Homomorphic.GSW.Parameters.width security) keys.1 μ)).support) :
    decryptSerialized (Homomorphic.GSW.Parameters.dimension security)
      (Homomorphic.GSW.Parameters.width security) keys.2 ciphertext = μ := by
  have hmargin := Homomorphic.GSW.Parameters.fresh_margin security
  rw [Nat.mul_assoc] at hmargin
  exact keyGenSerialized_encryptSerialized_correct
    (Homomorphic.GSW.Parameters.width_pos security) hmargin hkeys μ hc

-- The asymptotic theorem applies to an actual family; only decision LWE remains assumed.
example (hLWE : DecisionLWE Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
        (Homomorphic.GSW.Parameters.noise k))) :
    Negligible (fun k => Encryption.advantage
      (Encryption.game
        (fun k => LWE.keyGenSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k)
          (Homomorphic.GSW.Parameters.noise k))
        (fun k => encryptSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k))
        keyAdversary) k) :=
  indCPA_of_decisionLWE Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width
    (Filter.Eventually.of_forall Homomorphic.GSW.Parameters.entropy_margin) hLWE
    keyAdversary keyAdversary_isPPT

-- A stateful word-level adaptive multi-challenge adversary whose queries depend on the saved
-- state and latest ciphertext word in the reverse transcript, updating the saved state at every
-- query step.
private def wordAdaptiveAdversary : Encryption.LoRAdversary where
  start _ pk := pure pk
  query _ st transcript :=
    let b := (transcript.headD []).headD false
    pure ((st.headD false, b), b :: st)
  guess _ st transcript :=
    pure (st.headD false ^^ (transcript.headD []).headD false)

private theorem wordAdaptiveAdversary_isPPT : wordAdaptiveAdversary.IsPPT := by
  have htr : ComputableInPolyTime
      (fun x : ℕ × List Bool × List (List Bool) => x.2.2.headD [])
      Encryption.encLoRStageInput encBits :=
    (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
      (by fun_prop)
  refine ⟨?_, ?_, ?_, ⟨fun _ => 1, by fun_prop, ?_⟩, ⟨4, 0, ?_⟩⟩
  · simp only [wordAdaptiveAdversary]; ppt
  · simp only [wordAdaptiveAdversary]; ppt
  · simp only [wordAdaptiveAdversary]; ppt
  · intro _ st tr choice hchoice
    simp only [wordAdaptiveAdversary, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
    subst hchoice
    simp
  · intro _ _ _ _ _
    simp [Encryption.ChoiceOut.msgs, encProd_apply, encBool_apply]

-- Both the per-bit and hidden-bit multi-challenge Decision-LWE distinguishers are uniform strict
-- PPT for any polynomial-time query schedule, and yield asymptotic Q-query security.
example (bit : Bool) :
    IsPPT encBool (lorDistinguisherSerialized Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => k + 2) wordAdaptiveAdversary bit) :=
  isPPT_lorDistinguisherSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    wordAdaptiveAdversary_isPPT bit

example :
    IsPPT encBool (lorLweDistinguisher Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => k + 2) wordAdaptiveAdversary) :=
  isPPT_lorLweDistinguisher (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    wordAdaptiveAdversary_isPPT

example (hLWE : DecisionLWE Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
      (fun k => LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
        (Homomorphic.GSW.Parameters.noise k))) :
    Negligible (fun k => Game.advantage
      (ProbComp.eval (lorGameSerialized Homomorphic.GSW.Parameters.dimension
        Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
        Homomorphic.GSW.Parameters.noise (fun k => k + 2) wordAdaptiveAdversary false k))
      (ProbComp.eval (lorGameSerialized Homomorphic.GSW.Parameters.dimension
        Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width
        Homomorphic.GSW.Parameters.noise (fun k => k + 2) wordAdaptiveAdversary true k))) :=
  lorIndCPA_of_decisionLWE Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width (by fun_prop)
    (Filter.Eventually.of_forall Homomorphic.GSW.Parameters.entropy_margin) hLWE
    wordAdaptiveAdversary wordAdaptiveAdversary_isPPT

/-! ### Dual Regev -/

open Cslib.Crypto.DualRegev in
private def dualA : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 4)) := !![3; 6]

open Cslib.Crypto.DualRegev in
-- Both bits round-trip with a short secret and nonzero errors.
example : DualRegev.decrypt ![1, -1]
      (DualRegev.encryptWithCoins (publicKeyOf dualA ![1, -1]) false ![5] ![1, -1] 1) = false ∧
    DualRegev.decrypt ![1, -1]
      (DualRegev.encryptWithCoins (publicKeyOf dualA ![1, -1]) true ![5] ![1, 0] (-1)) = true := by
  decide +kernel

/-- The gadget matrix `(1, 2, 4)ᵀ` with binary decomposition as its preimage sampler. -/
private def gadgetTrapdoor : DualRegev.GPVTrapdoor 1 3 3 Unit where
  trapGen := pure (!![1; 2; 4], ())
  samplePre _ u := pure fun k => ((u 0).val.testBit k.val).toNat

private theorem gadget_preimage (u : Fin 1 → ZMod (2 ^ 3)) :
    DualRegev.castVector 3 (fun k : Fin 3 => (((u 0).val.testBit k.val).toNat : ℤ)) ᵥ*
      !![1; 2; 4] = u := by
  revert u
  decide +kernel

-- The trapdoor interface is satisfiable with entry bound one (a non-uniform gadget matrix).
example : gadgetTrapdoor.SamplesShortPreimages 1 := by
  intro keys hkeys u e he
  simp only [gadgetTrapdoor, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hkeys he
  subst hkeys he
  exact ⟨gadget_preimage u, fun k => by simpa using Bool.toNat_le _⟩

open Cslib.Crypto.DualRegev in
private def dualToyPK : DualRegev.PublicKey 1 2 4 :=
  ⟨dualA, ![3]⟩

open Cslib.Crypto.DualRegev in
private def dualToyCT : DualRegev.Ciphertext 2 4 :=
  ⟨![2, 9], 11⟩

open Cslib.Crypto.DualRegev in
-- Checked `rfl` layout equalities confirming that migrating `DualRegev.PublicKey` and
-- `DualRegev.Ciphertext` from tuple `abbrev`s to `structure`s preserves exact serialized words.
example {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (u : Fin n → ZMod (2 ^ w)) :
    DualRegev.serializePublicKey ⟨A, u⟩ =
      Cslib.Matrix.toBinary
        (_root_.Matrix.of (Fin.cons (α := fun _ => Fin n → ZMod (2 ^ w)) u (fun r => A r))) :=
  rfl

open Cslib.Crypto.DualRegev in
example {m w : ℕ} (b : Fin m → ZMod (2 ^ w)) (c₀ : ZMod (2 ^ w)) :
    DualRegev.serializeCiphertext ⟨b, c₀⟩ =
      Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => Fin.cons c₀ b) :=
  rfl

open Cslib.Crypto.DualRegev in
-- Canonical serialization and zero-padded decoding roundtrip for public keys, secrets, and
-- ciphertexts, including empty inputs, excess trailing padding, and concrete `decryptSerialized`
-- round-trips on `false` and `true` with nonzero errors.
example :
    DualRegev.decodePublicKey 1 2 4 (DualRegev.serializePublicKey dualToyPK) = dualToyPK ∧
      (DualRegev.serializePublicKey dualToyPK).length = 12 ∧
      DualRegev.decodePublicKey 1 2 4 [] = ⟨0, 0⟩ ∧
      DualRegev.decodePublicKey 1 2 4
        (DualRegev.serializePublicKey dualToyPK ++ [true, true]) = dualToyPK ∧
      DualRegev.decodeCiphertext 2 4 (DualRegev.serializeCiphertext dualToyCT) = dualToyCT ∧
      (DualRegev.serializeCiphertext dualToyCT).length = 12 ∧
      DualRegev.decodeSecret 2 (DualRegev.serializeSecret ![1, 0]) = ![1, 0] ∧
      (DualRegev.serializeSecret ![1, 0]).length = 2 ∧
      DualRegev.decryptSerialized 2 4 (DualRegev.serializeSecret ![1, 0])
        (DualRegev.encryptWithCoinsSerialized 1 2 4
          (DualRegev.serializePublicKey (DualRegev.publicKeyOf dualA ![1, 0]))
          false ⟨[5], [1, -1], 1⟩) = false ∧
      DualRegev.decryptSerialized 2 4 (DualRegev.serializeSecret ![1, 0])
        (DualRegev.encryptWithCoinsSerialized 1 2 4
          (DualRegev.serializePublicKey (DualRegev.publicKeyOf dualA ![1, 0]))
          true ⟨[5], [1, 0], -1⟩) = true := by
  decide +kernel

-- Serialized dual-Regev key generation and encryption satisfy strict uniform PPT certificates
-- on the GSW parameter family.
example :
    IsPPTOn encUnary (encProd encBits encBits) (fun k => DualRegev.keyGenSerialized
      (Homomorphic.GSW.Parameters.dimension k) (Homomorphic.GSW.Parameters.samples k)
      (Homomorphic.GSW.Parameters.width k)) :=
  DualRegev.isPPTOn_keyGenSerialized (by fun_prop) (by fun_prop) (by fun_prop)

example :
    IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits (fun p =>
      DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension p.1)
        (Homomorphic.GSW.Parameters.samples p.1) (Homomorphic.GSW.Parameters.width p.1)
        (Homomorphic.GSW.Parameters.noise p.1) p.2.1 p.2.2) :=
  DualRegev.isPPTOn_encryptSerialized (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop)

example :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        DualRegev.decryptSerialized (Homomorphic.GSW.Parameters.samples p.1)
          (Homomorphic.GSW.Parameters.width p.1) p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBool :=
  DualRegev.computableInPolyTime_decryptSerialized (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

-- The uniform hidden-bit (m + 1)-sample Decision-LWE reduction is uniform strict PPT.
example :
    IsPPT encBool (DualRegev.lweDistinguisher Homomorphic.GSW.Parameters.dimension
      Homomorphic.GSW.Parameters.samples Homomorphic.GSW.Parameters.width keyAdversary) :=
  DualRegev.isPPT_lweDistinguisher (by fun_prop) (by fun_prop) (by fun_prop) keyAdversary_isPPT

private theorem dualRegev_entropy_margin (security : ℕ) :
    Homomorphic.GSW.Parameters.width security * Homomorphic.GSW.Parameters.dimension security +
      2 * security ≤ Homomorphic.GSW.Parameters.samples security := by
  have hm := Homomorphic.GSW.Parameters.entropy_margin security
  rw [Homomorphic.GSW.Parameters.rows] at hm
  nlinarith

example (hLWE : DecisionLWE Homomorphic.GSW.Parameters.dimension
      (fun k => Homomorphic.GSW.Parameters.samples k + 1) Homomorphic.GSW.Parameters.width
      (fun k => LWE.noiseLaw (Homomorphic.GSW.Parameters.width k)
        (Homomorphic.GSW.Parameters.noise k))) :
    Negligible (fun k => Encryption.advantage
      (Encryption.game
        (fun k => DualRegev.keyGenSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k))
        (fun k => DualRegev.encryptSerialized (Homomorphic.GSW.Parameters.dimension k)
          (Homomorphic.GSW.Parameters.samples k) (Homomorphic.GSW.Parameters.width k)
          (Homomorphic.GSW.Parameters.noise k))
        keyAdversary) k) :=
  DualRegev.indCPA_of_decisionLWE Homomorphic.GSW.Parameters.computableInPolyTime_dimension
    Homomorphic.GSW.Parameters.computableInPolyTime_samples
    Homomorphic.GSW.Parameters.computableInPolyTime_width
    (Filter.Eventually.of_forall dualRegev_entropy_margin) hLWE
    keyAdversary keyAdversary_isPPT

section DualRegevOpened

open Cslib.Crypto.DualRegev (SerializedKeyInputs encSerializedKeyInputs SerializedEncCoins
  encSerializedEncCoins)

example : ComputableInPolyTime
    (fun inputs : SerializedKeyInputs =>
      ({ publicPart := inputs.publicPart, bits := inputs.bits } : SerializedKeyInputs))
    encSerializedKeyInputs encSerializedKeyInputs := by
  fun_prop

example : ComputableInPolyTime
    (fun coins : SerializedEncCoins =>
      ({ secret := coins.secret, error := coins.error,
         scalarError := coins.scalarError } : SerializedEncCoins))
    encSerializedEncCoins encSerializedEncCoins := by
  fun_prop

end DualRegevOpened

end CslibFrontierTests.Regev

namespace CslibFrontierTests.RegevUnopened

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun inputs : Cslib.Crypto.DualRegev.SerializedKeyInputs =>
      ({ publicPart := inputs.publicPart, bits := inputs.bits } :
        Cslib.Crypto.DualRegev.SerializedKeyInputs))
    Cslib.Crypto.DualRegev.encSerializedKeyInputs
    Cslib.Crypto.DualRegev.encSerializedKeyInputs := by
  fun_prop

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun coins : Cslib.Crypto.DualRegev.SerializedEncCoins =>
      ({ secret := coins.secret, error := coins.error,
         scalarError := coins.scalarError } : Cslib.Crypto.DualRegev.SerializedEncCoins))
    Cslib.Crypto.DualRegev.encSerializedEncCoins
    Cslib.Crypto.DualRegev.encSerializedEncCoins := by
  fun_prop

end CslibFrontierTests.RegevUnopened

/-! ### GPV '08 Dual-Regev IBE -/

namespace CslibFrontierTests.GPVIBE

open Cslib Cslib.Crypto Cslib.Crypto.DualRegev Cslib.Crypto.GPVIBE Cslib.Crypto.GPVSignature
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal _root_.Matrix

private def concreteIBEBitVec (b : Fin 36 → Bool) : Fin 36 → ℤ :=
  fun i => ((b i).toNat : ℤ)

private theorem concreteIBEBitVec_injective : Function.Injective concreteIBEBitVec := by
  intro b₁ b₂ h
  funext i
  have hi := congrFun h i
  cases h₁ : b₁ i <;> cases h₂ : b₂ i <;> simp_all [concreteIBEBitVec]

private theorem concreteIBEBitVec_natAbs_le (b : Fin 36 → Bool) (i : Fin 36) :
    (concreteIBEBitVec b i).natAbs ≤ 1 := by
  cases h : b i <;> simp [concreteIBEBitVec, h]

private def concreteIBEGadgetMatrix : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) :=
  fun i _ => if i.val < 8 then (2 ^ i.val : ZMod (2 ^ 8)) else 0

private theorem concreteIBEGadgetMatrix_syndrome (u : Fin 1 → ZMod (2 ^ 8)) :
    ∃ b : Fin 36 → Bool, gpvSyndromeOf concreteIBEGadgetMatrix (concreteIBEBitVec b) = u := by
  let b : Fin 36 → Bool := fun i => if i.val < 8 then (u 0).val.testBit i.val else false
  refine ⟨b, funext fun j => ?_⟩
  cases Subsingleton.elim j 0
  have hdec : ∀ c : Fin 256, (∑ k : Fin 8, (c.val.testBit k.val).toNat * 2 ^ k.val) = c.val := by
    decide +kernel
  have hcast : ∀ i : Fin 36, (castVector 8 (concreteIBEBitVec b) i : ZMod (2 ^ 8)) =
      (((b i).toNat : ℕ) : ZMod (2 ^ 8)) := fun _ => rfl
  simp only [gpvSyndromeOf, _root_.Matrix.vecMul, dotProduct, hcast]
  have hcast36 : 8 + 28 = 36 := rfl
  have hsplit :
      (∑ i : Fin 36, ((b i).toNat : ZMod (2 ^ 8)) * concreteIBEGadgetMatrix i 0) =
        ∑ i : Fin (8 + 28),
          ((b (Fin.cast hcast36 i)).toNat : ZMod (2 ^ 8)) *
            concreteIBEGadgetMatrix (Fin.cast hcast36 i) 0 :=
    (Fintype.sum_equiv (finCongr hcast36) _ _ fun _ => rfl).symm
  rw [hsplit, Fin.sum_univ_add]
  have htail :
      (∑ k : Fin 28,
        ((b (Fin.cast hcast36 (Fin.natAdd 8 k))).toNat : ZMod (2 ^ 8)) *
          concreteIBEGadgetMatrix (Fin.cast hcast36 (Fin.natAdd 8 k)) 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [b]
  have hhead :
      (∑ k : Fin 8,
        ((b (Fin.cast hcast36 (Fin.castAdd 28 k))).toNat : ZMod (2 ^ 8)) *
          concreteIBEGadgetMatrix (Fin.cast hcast36 (Fin.castAdd 28 k)) 0) =
        (((∑ k : Fin 8, ((u 0).val.testBit k.val).toNat * 2 ^ k.val) : ℕ) : ZMod (2 ^ 8)) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [b, concreteIBEGadgetMatrix]
  rw [htail, add_zero, hhead, hdec ⟨(u 0).val, ZMod.val_lt (u 0)⟩, ZMod.natCast_zmod_val]

private def concreteIBEGoodMatrix (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) : Prop :=
  ∀ u : Fin 1 → ZMod (2 ^ 8), ∃ b : Fin 36 → Bool, gpvSyndromeOf A (concreteIBEBitVec b) = u

open Classical in
private noncomputable def concreteIBERepair
    (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :
    _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) :=
  if concreteIBEGoodMatrix A then A else concreteIBEGadgetMatrix

open Classical in
private theorem concreteIBERepair_good (A : _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :
    concreteIBEGoodMatrix (concreteIBERepair A) := by
  unfold concreteIBERepair
  split_ifs with h
  · exact h
  · exact concreteIBEGadgetMatrix_syndrome

open Classical in
private noncomputable def concreteIBETrapdoor :
    GPVTrapdoor 1 36 8 (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) where
  trapGen := do
    let A ← LWE.sampleMatrix 36 1 8
    return (concreteIBERepair A, concreteIBERepair A)
  samplePre A u :=
    if h : Nonempty {b : Fin 36 → Bool // gpvSyndromeOf A (concreteIBEBitVec b) = u} then
      letI := h
      (concreteIBEBitVec ∘ Subtype.val) <$>
        ProbComp.uniform {b : Fin 36 → Bool // gpvSyndromeOf A (concreteIBEBitVec b) = u}
    else
      pure (fun _ => 0)

open Classical in
private theorem concreteIBETrapdoor_short :
    concreteIBETrapdoor.SamplesShortPreimages 1 := by
  intro keys hkeys u e he
  supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  obtain ⟨b₀, hb₀⟩ := concreteIBERepair_good A u
  have hne : Nonempty {b : Fin 36 → Bool //
      gpvSyndromeOf (concreteIBERepair A) (concreteIBEBitVec b) = u} := ⟨⟨b₀, hb₀⟩⟩
  simp only [concreteIBETrapdoor, dite_eq_left hne, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff, Function.comp_def] at he
  rcases he with ⟨x, _, rfl⟩
  exact ⟨x.property, fun i => concreteIBEBitVec_natAbs_le x.val i⟩

private noncomputable def concreteIBED : PMF (Fin 36 → ℤ) :=
  (PMF.uniformOfFintype (Fin 36 → Bool)).map concreteIBEBitVec

open Classical in
private theorem concreteIBE_hpre :
    ∀ keys ∈ (ProbComp.eval concreteIBETrapdoor.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (concreteIBETrapdoor.samplePre keys.2 u))
        (gpvCondPre concreteIBED keys.1 u) 0 := by
  intro keys hkeys u
  supp_cases hkeys [concreteIBETrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  set R := concreteIBERepair A
  obtain ⟨b₀, hb₀⟩ := concreteIBERepair_good A u
  let fib := {b : Fin 36 → Bool // gpvSyndromeOf R (concreteIBEBitVec b) = u}
  have : Nonempty fib := ⟨⟨b₀, hb₀⟩⟩
  have hne : Nonempty {b : Fin 36 → Bool // gpvSyndromeOf R (concreteIBEBitVec b) = u} :=
    ⟨⟨b₀, hb₀⟩⟩
  have heval : ProbComp.eval (concreteIBETrapdoor.samplePre R u) =
      ((PMF.uniformOfFintype fib).map Subtype.val).map concreteIBEBitVec := by
    simp only [concreteIBETrapdoor, fib]
    rw [dite_eq_left hne, ProbComp.eval_map, ProbComp.eval_uniform]
    exact (PMF.map_comp _ _ _).symm
  let P : PMF ((Fin 1 → ZMod (2 ^ 8)) × (Fin 36 → ℤ)) :=
    (PMF.uniformOfFintype (Fin 36 → Bool)).map fun b =>
      (gpvSyndromeOf R (concreteIBEBitVec b), concreteIBEBitVec b)
  let Q : PMF ((Fin 1 → ZMod (2 ^ 8)) × (Fin 36 → Bool)) :=
    (PMF.uniformOfFintype (Fin 36 → Bool)).map fun b =>
      (gpvSyndromeOf R (concreteIBEBitVec b), b)
  have hP : gpvJointDist concreteIBED R = P := by
    simp [gpvJointDist, concreteIBED, P, PMF.map_comp, Function.comp_def]
  have hPQ_fst : P.map Prod.fst = Q.map Prod.fst := by
    simp [P, Q, PMF.map_comp, Function.comp_def]
  have hsuppQ : u ∈ (Q.map Prod.fst).support := by
    simp only [Q, PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff]
    exact ⟨b₀, PMF.mem_support_uniformOfFintype b₀, hb₀⟩
  have hsuppP : u ∈ (P.map Prod.fst).support := hPQ_fst ▸ hsuppQ
  have hcond_eq : PMF.conditionalSnd P u = (PMF.conditionalSnd Q u).map concreteIBEBitVec := by
    ext y
    rw [PMF.conditionalSnd_apply P u hsuppP y, hPQ_fst]
    conv_rhs => rw [PMF.map_apply]
    by_cases hy : ∃ b, concreteIBEBitVec b = y
    · rcases hy with ⟨b, rfl⟩
      have hPQ_apply : P (u, concreteIBEBitVec b) = Q (u, b) := by
        simp only [P, Q, PMF.map_apply]
        refine tsum_congr fun b' => ?_
        simp only [Prod.mk.injEq, concreteIBEBitVec_injective.eq_iff]
      rw [hPQ_apply, ← PMF.conditionalSnd_apply Q u hsuppQ b]
      symm
      simp only [concreteIBEBitVec_injective.eq_iff, tsum_ite_eq']
    · have hP0 : P (u, y) = 0 := by
        simp only [P, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun b' =>
          ite_eq_right fun h => hy ⟨b', (congrArg Prod.snd h).symm⟩
      rw [hP0, ENNReal.zero_div]
      symm
      exact tsum_eq_zero_iff.mpr fun b' => ite_eq_right fun h => hy ⟨b', h.symm⟩
  have hfib := PMF.conditionalSnd_uniform_map (fun b => gpvSyndromeOf R (concreteIBEBitVec b)) u
  rw [gpvCondPre, hP, heval, hcond_eq, hfib]
  have hclose : ∀ (I₁ I₂ : Fintype fib) (N₁ N₂ : Nonempty fib),
      CloseTo (((@PMF.uniformOfFintype fib I₁ N₁).map Subtype.val).map concreteIBEBitVec)
        (((@PMF.uniformOfFintype fib I₂ N₂).map Subtype.val).map concreteIBEBitVec) 0 := by
    intro I₁ I₂ N₁ N₂
    cases Subsingleton.elim I₁ I₂
    exact CloseTo.refl _
  exact hclose _ _ _ _

private theorem concreteIBE_hsyn :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind fun A =>
        (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind fun A =>
        (gpvSyndromeDist concreteIBED A).map (A, ·)) ((1 / 32768 : ℝ≥0) : ℝ≥0∞) := by
  refine Game.closeTo_iff_forall_advantage_map_le.mpr fun f => ?_
  let pkPair : DualRegev.PublicKey 1 36 8 →
      _root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8)) :=
    fun pk => (pk.matrix, pk.syndrome)
  let ePK : (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8))) ≃
      DualRegev.PublicKey 1 36 8 :=
    ⟨fun p => ⟨p.1, p.2⟩, pkPair, fun _ => rfl, fun _ => rfl⟩
  have hL :
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind (fun A =>
          (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)) =
        (PMF.uniformOfFintype (DualRegev.PublicKey 1 36 8)).map pkPair := by
    rw [PMF.uniformOfFintype_bind_map Prod.mk, ← PMF.uniformOfFintype_map_equiv ePK.symm,
      PMF.map_comp]
    rfl
  have hR :
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind (fun A =>
          (gpvSyndromeDist concreteIBED A).map (A, ·)) =
        ((ProbComp.eval (DualRegev.keyGen 1 36 8)).map Prod.fst).map pkPair := by
    simp only [DualRegev.keyGen, DualRegev.publicKeyOf, ProbComp.eval_bind, ProbComp.eval_pure,
      LWE.eval_sampleMatrix, ProbComp.eval_replicateFin, ProbComp.eval_uniform,
      PMF.pi_uniformOfFintype, PMF.map_bind, PMF.pure_map, pkPair, gpvSyndromeDist,
      gpvJointDist, concreteIBED, PMF.map_comp, Function.comp_def]
    rfl
  rw [hL, hR, PMF.map_comp, PMF.map_comp, Game.advantage_eq_nnDist, ← NNReal.coe_le_coe,
    coe_nnDist, dist_comm]
  have hdist : dist ((ProbComp.eval (DualRegev.keyGen 1 36 8)).map Prod.fst)
      (PMF.uniformOfFintype (DualRegev.PublicKey 1 36 8)) ≤ (1 / 32768 : ℝ) := by
    refine (DualRegev.dist_keyGen_uniform_le 1 36 8).trans_eq ?_
    have hpow : (2 : ℝ) ^ (8 * 1) / (2 : ℝ) ^ 36 = ((1 : ℝ) / 16384) ^ 2 := by norm_num
    rw [hpow, Real.sqrt_sq (by positivity)]
    norm_num
  exact (PMF.dist_map_le _ _ (f ∘ pkPair)).trans (hdist.trans_eq (by norm_num))

private theorem concreteIBE_badSet_le :
    (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).toOuterMeasure
      {A | ¬ concreteIBEGoodMatrix A} ≤ ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
  let μM := PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))
  let badSet : Set (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :=
    {A | ¬ concreteIBEGoodMatrix A}
  let E : Set (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)) × (Fin 1 → ZMod (2 ^ 8))) :=
    {p | gpvSyndromeDist concreteIBED p.1 p.2 = 0}
  have hsyn0 :
      (μM.bind fun A => (gpvSyndromeDist concreteIBED A).map (A, ·)).toOuterMeasure E = 0 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun p => ?_
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp, PMF.bind_apply, PMF.map_apply, tsum_eq_zero_iff,
        mul_eq_zero, ite_eq_right_iff]
      intro A
      right
      intro u hpu
      subst hpu
      exact hp
    · simp [Set.indicator_of_notMem hp]
  have hleft :
      μM.toOuterMeasure badSet * (256 : ℝ≥0∞)⁻¹ ≤
        (μM.bind fun A =>
          (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure E := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : A ∈ badSet
    · rw [Set.indicator_of_mem hA]
      gcongr
      have hex : ∃ u, gpvSyndromeDist concreteIBED A u = 0 := by
        obtain ⟨u, hu⟩ := not_forall.mp hA
        refine ⟨u, ?_⟩
        simp only [gpvSyndromeDist, gpvJointDist, concreteIBED, PMF.map_comp,
          Function.comp_def, PMF.map_apply]
        exact tsum_eq_zero_iff.mpr fun b => ite_eq_right fun heq => hu ⟨b, heq.symm⟩
      obtain ⟨u, hu⟩ := hex
      have hsing : ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)) (A, u) =
          (256 : ℝ≥0∞)⁻¹ := by
        simp [PMF.map_apply, Prod.mk.injEq, PMF.uniformOfFintype_apply]
      calc (256 : ℝ≥0∞)⁻¹
          = ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure
              {(A, u)} :=
            by rw [PMF.toOuterMeasure_apply_singleton, hsing]
        _ ≤ ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure E :=
            ((PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 8))).map (A, ·)).toOuterMeasure.mono
              (Set.singleton_subset_iff.mpr hu)
    · simp [Set.indicator_of_notMem hA]
  have hmul := (hleft.trans (concreteIBE_hsyn E)).trans_eq (by rw [hsyn0, zero_add])
  have hrhs : ((1 / 32768 : ℝ≥0) : ℝ≥0∞) =
      ((1 / 128 : ℝ≥0) : ℝ≥0∞) * (256 : ℝ≥0∞)⁻¹ := by
    rw [show (256 : ℝ≥0∞) = ((256 : ℝ≥0) : ℝ≥0∞) by norm_cast, ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_mul, ENNReal.coe_inj]
    norm_num
  rw [hrhs, mul_comm (μM.toOuterMeasure badSet),
    mul_comm ((1 / 128 : ℝ≥0) : ℝ≥0∞)] at hmul
  exact (ENNReal.mul_le_mul_iff_right (a := (256 : ℝ≥0∞)⁻¹) (by simp) (by simp)).mp hmul

private theorem concreteIBE_hkey :
    CloseTo ((ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))))
      ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
  let μM := PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))
  let badSet : Set (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8))) :=
    {A | ¬ concreteIBEGoodMatrix A}
  have hsymm : CloseTo μM ((ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst)
      ((1 / 128 : ℝ≥0) : ℝ≥0∞) := by
    rw [closeTo_iff_tsum_tsub_le]
    have hfst : (ProbComp.eval concreteIBETrapdoor.trapGen).map Prod.fst =
        μM.map concreteIBERepair := by
      simp only [concreteIBETrapdoor, ProbComp.eval_bind, ProbComp.eval_pure,
        LWE.eval_sampleMatrix, PMF.map_bind, PMF.pure_map, Function.comp_def, μM]
      rfl
    rw [hfst]
    calc ∑' A, (μM A - (μM.map concreteIBERepair) A)
        ≤ ∑' A, Set.indicator badSet μM A := by
          refine tsum_le_tsum fun A => ?_
          by_cases hA : A ∈ badSet
          · rw [Set.indicator_of_mem hA]
            exact tsub_le_self
          · rw [Set.indicator_of_notMem hA]
            have hgood : concreteIBEGoodMatrix A := by
              simpa [badSet] using hA
            have hrep : concreteIBERepair A = A := by classical simp [concreteIBERepair, hgood]
            have hle : μM A ≤ (μM.map concreteIBERepair) A := by
              simpa [hrep] using PMF.le_map_apply μM concreteIBERepair A
            exact (tsub_eq_zero_of_le hle).le
      _ = μM.toOuterMeasure badSet := (PMF.toOuterMeasure_apply μM badSet).symm
      _ ≤ ((1 / 128 : ℝ≥0) : ℝ≥0∞) := concreteIBE_badSet_le
  exact hsymm.symm

private theorem concreteIBE_noise_ne_uniform :
    LWE.noiseLaw 8 1 ≠ PMF.uniformOfFintype (ZMod (2 ^ 8)) := by
  intro heq
  have h2 := congrArg (fun p : PMF (ZMod (2 ^ 8)) => p (2 : ZMod (2 ^ 8))) heq
  have h0 : LWE.noiseLaw 8 1 (2 : ZMod (2 ^ 8)) = 0 := by
    simp only [LWE.noiseLaw, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun z => ?_
    by_cases hz : z ∈ (ProbComp.eval (ProbComp.sampleCenteredBinomial 1)).support
    · have habs : z.natAbs ≤ 1 :=
        (ProbComp.mem_support_sampleCenteredBinomial_iff 1 z).mp hz
      have hne : (2 : ZMod (2 ^ 8)) ≠ (z : ZMod (2 ^ 8)) := by
        have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      simp [hne]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]
  rw [h0, PMF.uniformOfFintype_apply] at h2
  exact absurd h2.symm (by simp [ENNReal.inv_eq_zero])

private noncomputable def sampleConcreteIBEAdv :
    GPVIBEAdversary 1 36 8 (Fin 2) where
  choose A := do
    let u₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inr 0)
    return ⟨1, false, true, [decide (A 0 0 = 0) != decide (u₀ 0 = 0)]⟩
  guess st ct := do
    let sk₀ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
    return DualRegev.decrypt sk₀ ct != (st.headD false && decide (ct.vector 0 = 0))

private theorem sampleConcreteIBEAdv_queryBounded :
    sampleConcreteIBEAdv.QueryBounded 1 1 := by
  refine ⟨fun _ => ?_, fun _ _ => ?_⟩
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inr (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (Sum.inl (0 : Fin 2))).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- **Simultaneously Decryptable, Non-Uniform-Noise Concrete Adaptive ROM IND-ID-CPA Witness**:
at `n = 1, m = 36, w = 8, bound = 1, η = 1`, `concreteIBETrapdoor` simultaneously satisfies
`SamplesShortPreimages 1`, `(gpvIBE concreteIBETrapdoor 1 H).Correct` (margin `148 < 256`),
non-uniform `LWE.noiseLaw 8 1`, and the idealized adaptive ROM IND-ID-CPA bound
`gpvIBE_ideal_ind_id_cpa_advantage_le` against input-reading `sampleConcreteIBEAdv` with total
additive statistical slack `261 / 16384 < 1`. -/
private theorem witness_gpvIBE_ind_id_cpa :
    concreteIBETrapdoor.SamplesShortPreimages 1 ∧
      (∀ {ID : Type} (H : ID → Fin 1 → ZMod (2 ^ 8)), (gpvIBE concreteIBETrapdoor 1 H).Correct) ∧
      LWE.noiseLaw 8 1 ≠ PMF.uniformOfFintype (ZMod (2 ^ 8)) ∧
      Game.advantage (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv false)
          (gpvIBEGame concreteIBETrapdoor 1 sampleConcreteIBEAdv true) ≤
        (261 / 16384 : ℝ≥0) + 4 * gpvIBELWEProb 1 1 concreteIBED sampleConcreteIBEAdv ∧
      (261 / 16384 : ℝ≥0) < 1 := by
  have hcorr : ∀ {ID : Type} (H : ID → Fin 1 → ZMod (2 ^ 8)),
      (gpvIBE concreteIBETrapdoor 1 H).Correct := fun H =>
    gpvIBE_correct concreteIBETrapdoor H (by decide) concreteIBETrapdoor_short (by decide)
  have hbound :=
    gpvIBE_ideal_ind_id_cpa_advantage_le (η := 1) concreteIBETrapdoor concreteIBED
      sampleConcreteIBEAdv sampleConcreteIBEAdv_queryBounded concreteIBE_hkey concreteIBE_hpre
      concreteIBE_hsyn
  refine ⟨concreteIBETrapdoor_short, hcorr, concreteIBE_noise_ne_uniform, hbound.trans_eq ?_, by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num⟩
  rw [← NNReal.coe_inj]
  push_cast
  ring

/-- Ordinary-import unfolding witness confirming `@[expose]` transparency for `gpvIBELWEProb`,
`gpvIBELWEAdv`, `gpvIBEGame3`, and `gpvIBEGame4a` outside `Cslib.Crypto.GPVIBE`. -/
private theorem witness_gpvIBE_exposed_unfold
    (M : _root_.Matrix (Fin 37) (Fin 2) (ZMod (2 ^ 8))) :
    let zeroAdv : GPVIBEAdversary 1 36 8 (Fin 2) :=
      { choose := fun _ => pure ⟨(0 : Fin 2), false, true, []⟩
        guess := fun _ _ => pure false }
    gpvIBELWEProb 1 1 concreteIBED sampleConcreteIBEAdv =
      Game.advantage
        ((LWE.publicMatrixLaw 1 37 (LWE.noiseLaw 8 1)).bind
          (gpvIBELWEAdv 1 concreteIBED sampleConcreteIBEAdv))
        ((PMF.uniformOfFintype (_root_.Matrix (Fin 37) (Fin 2) (ZMod (2 ^ 8)))).bind
          (gpvIBELWEAdv 1 concreteIBED sampleConcreteIBEAdv)) ∧
      gpvIBELWEAdv 1 concreteIBED zeroAdv M = PMF.uniformOfFintype Bool ∧
      (gpvIBEGame3 (n := 1) (m := 36) (w := 8) (ID := Fin 2) concreteIBED 1
        sampleConcreteIBEAdv false =
        (PMF.uniformOfFintype (_root_.Matrix (Fin 36) (Fin 1) (ZMod (2 ^ 8)))).bind fun A =>
          gpvIBEGameCore 1 A (gpvSyndromeDist concreteIBED A)
            (gpvCondPre concreteIBED A) sampleConcreteIBEAdv false) ∧
      gpvIBEGame4a (n := 1) (m := 36) (w := 8) (ID := Fin 2) concreteIBED 1 1 zeroAdv false =
        PMF.pure false := by
  intro zeroAdv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gpvIBELWEProb
    rfl
  · simp only [gpvIBELWEAdv, zeroAdv, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.bind_const, ite_self, Bool.false_xor, PMF.bind_pure]
  · unfold gpvIBEGame3
    rfl
  · simp only [gpvIBEGame4a, zeroAdv, ProbOracleComp.runWith_pure, PMF.pure_map,
      PMF.bind_const, ite_self]

/-- **ROM `Extract(id)` Memoization Boundary Witness**: repeated `Extract(0)` queries through
`gpvIBEHandler` always return identical cached preimages (never resampling `gpvIBE.keyGen`). -/
private theorem witness_gpvIBE_extract_memoized
    (hDist : PMF (Fin 1 → ZMod (2 ^ 8)))
    (kSampler : (Fin 1 → ZMod (2 ^ 8)) → PMF (Fin 36 → ℤ)) :
    let prog : ProbOracleComp (GPVIBEOracleSpec 1 36 8 (Fin 2)) Bool := do
      let k₁ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      let k₂ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 0)
      return decide (k₁ = k₂)
    (ProbOracleComp.runWith (gpvIBEHandler hDist kSampler) prog ⟨[], []⟩).map Prod.fst =
      PMF.pure true := by
  simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    gpvIBEHandler, memoize, PMF.map_bind, PMF.bind_map, PMF.bind_const]

/-- **ROM `Extract(idStar)` Disqualification Boundary Witness**: an adversary querying
`Extract(idStar)` in Phase 2 is disqualified (`false`) for either `bit`, giving zero advantage. -/
private theorem witness_gpvIBE_extract_idStar_disqualified :
    let adv : GPVIBEAdversary 1 36 8 (Fin 2) :=
      { choose := fun _ => pure ⟨1, false, true, []⟩
        guess := fun _ _ => do
          let _ ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 36 8 (Fin 2)) (Sum.inl 1)
          return true }
    Game.advantage (gpvIBEGame concreteIBETrapdoor 1 adv false)
        (gpvIBEGame concreteIBETrapdoor 1 adv true) = 0 := by
  intro adv
  have hfalse (bit : Bool) : gpvIBEGame concreteIBETrapdoor 1 adv bit = PMF.pure false := by
    simp [gpvIBEGame, gpvIBEGameCore, adv, gpvIBEHandler, memoize, Function.comp_def,
      PMF.map, PMF.bind_const]
  rw [hfalse false, hfalse true, Game.advantage_self]

/-- **Phase-1-Queried Target Slot Boundary Witness**: exercises `gpvTargetSlot` and
`gpvIsTargetKey` both when `idStar` is queried in Phase 1 (reverse-chronological index `< q_1`)
and when `idStar` is unqueried (fallback slot `q_1`). -/
private theorem witness_gpvIBE_phase1_target_slot :
    gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 1 = ⟨0, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 0 = ⟨1, by decide⟩ ∧
      gpvTargetSlot 2 ([0, 1] : List (Fin 3)) 2 = ⟨2, by decide⟩ ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨0, by decide⟩ : Fin 3) 0 = true ∧
      gpvIsTargetKey [((1 : Fin 3), (0 : Fin 1 → ZMod (2 ^ 8))), ((0 : Fin 3), 0)]
        (⟨1, by decide⟩ : Fin 3) 1 = true := by
  decide

end CslibFrontierTests.GPVIBE
