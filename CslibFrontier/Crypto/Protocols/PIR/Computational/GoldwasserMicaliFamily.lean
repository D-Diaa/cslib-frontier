/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Family
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali
public import CslibFrontier.Foundations.Data.BitString.Block

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.Nat.Size

/-!
# Growing Goldwasser–Micali Matrix cPIR Families

The [KushilevitzOstrovsky1997] 2D matrix single-server cPIR protocol over Goldwasser–Micali
encryption ([KatzLindell2020], Section 15.4.4) as a growing family, tracked under #12909: at
security parameter `n` the database is a flat bit string of `N n = s n ^ 2` bits, viewed as an
`s n × s n` matrix in row-major order.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixFamily`: the growing flat-database family
  built from `gmMatrixCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixEncodeWord`: the polynomial-time plaintext
  encoder (one-hot column selector of the encoded flat index).
* `Cslib.Crypto.Protocols.PIR.Computational.gmHomDotFold`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixAnswerWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixReconstructWord`: word-level fold, server
  answer, and client reconstruction algorithms.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixFamily_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmMatrixFamily_textbook`: correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.indcpaOn_validBoundedWords_blumGoldwasserMicali`,
  `Cslib.Crypto.Protocols.PIR.Computational.indcpaOn_validBoundedWords_textbookGoldwasserMicali`:
  length-bounded bitwise Goldwasser–Micali `INDCPAOn` bridges without prime-size upper bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixFamily_textbook`:
  adaptive chosen-index privacy over the growing index types `Fin (s n ^ 2)` from
  `QuadraticResiduosityHard` without any prime-size upper bound.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixFamily_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixFamily_comm_lt_dbSize`: `O(√(N n) · K n)`
  communication, strictly below `N n` once `8 * K n + 4 ≤ s n`.
* `Cslib.Crypto.Protocols.PIR.Computational.isEfficient_gmMatrixFamily`: honest-party efficiency
  (strict-PPT query generation, polynomial-time answer and reconstruction).
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixFamily_blum_secure_sublinear_efficient`:
  simultaneous correctness, privacy, sublinear communication, and honest-party efficiency.

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373, Section 3.1.
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- **Growing Goldwasser–Micali matrix cPIR family**: at security parameter `n`, the database is a
flat bit string `Fin (s n ^ 2) → Bool`, viewed as an `s n × s n` matrix in row-major order and
served by `gmMatrixCPIR keyGen (s n) (s n)`. -/
@[expose] noncomputable def gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) : SingleServerCPIRFamily (fun n => Fin (s n ^ 2)) :=
  SingleServerCPIRFamily.ofSeq fun n =>
    (gmMatrixCPIR keyGen (s n) (s n)).comap
      (fun i => finProdFinEquiv.symm (i.cast (sq (s n))))
      (fun x p => BitString.block (x ∘ Fin.cast (sq (s n)).symm) p.1 p.2) id

/-- Plaintext encoder of `gmMatrixFamily`: the one-hot column selector `oneHotNat (s n) (j % s n)`
of the binary-encoded flat index `j`. -/
@[expose] def gmMatrixEncodeWord (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  oneHotNat (s n) (ofBits w % s n)

/-- The plaintext encoder of `gmMatrixFamily` is polynomial-time whenever `s` is computable in
unary polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_gmMatrixEncodeWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => gmMatrixEncodeWord s p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [gmMatrixEncodeWord]

/-- The server query of `gmMatrixFamily` is the public-key ciphertext query on the encoded flat
index. -/
theorem eval_serverQuery_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (s : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) :
    ProbComp.eval ((gmMatrixFamily keyGen s).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (gmMatrixEncodeWord s n (encFinNat (s n ^ 2) i))) := by
  rw [gmMatrixFamily, SingleServerCPIRFamily.serverQuery_ofSeq, SingleServerCPIR.serverQuery_comap,
    eval_serverQuery_gmMatrixCPIR]
  simp only [gmMatrixEncodeWord, encFinNat_apply, ofBits_encNat, oneHotBits_eq_oneHotNat,
    finProdFinEquiv_symm_apply, Fin.modNat, Fin.val_cast]

/-! ### Correctness -/

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixFamily_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (s : ℕ → ℕ) : (gmMatrixFamily (GoldwasserMicali.keyGen gen) s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmMatrixCPIR_keyGen gen (s n) (s n)).comap fun x i => by
      simp only [BitString.block, Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply,
        Fin.cast_cast, Fin.cast_refl, id_eq]

/-- **Perfect correctness of `gmMatrixFamily` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmMatrixCPIR_blum hblum (s n) (s n)).comap fun x i => by
      simp only [BitString.block, Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply,
        Fin.cast_cast, Fin.cast_refl, id_eq]

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixFamily` under
`GoldwasserMicali.textbookKeyGen`**. -/
theorem isStatCorrect_gmMatrixFamily_textbook (gen : ℕ → ProbComp ModulusDesc) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  SingleServerCPIRFamily.isStatCorrect_ofSeq (δs := fun _ n => 1 / 2 ^ n) fun n =>
    (isStatCorrect_gmMatrixCPIR_textbook gen (s n) (s n)).comap fun x i => by
      simp only [BitString.block, Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply,
        Fin.cast_cast, Fin.cast_refl, id_eq]

/-! ### Adaptive Chosen-Index Privacy over Growing Index Types -/

/-- Length-bounded bitwise `INDCPAOn` for `GoldwasserMicali.blumKeyGen` for any unary
polynomial-time length cap `maxLen`, without any prime-size upper bound. -/
theorem indcpaOn_validBoundedWords_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (GoldwasserMicali.blumKeyGen gen) GoldwasserMicali.encryptWord :=
  (GoldwasserMicali.indcpa_blumGoldwasserMicali hblum hsize hQR).indcpaOn_bitwiseEncrypt
    (Encryption.computableInPolyTime_validBoundedWords hmax)
    GoldwasserMicali.isPPTOn_encrypt hmax fun _ _ _ _ _ hv => by
      simpa only [Encryption.validBoundedWords, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] using hv

/-- Length-bounded bitwise `INDCPAOn` for `GoldwasserMicali.textbookKeyGen` for any unary
polynomial-time length cap `maxLen`, without any Blum restriction or prime-size upper bound. -/
theorem indcpaOn_validBoundedWords_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (GoldwasserMicali.textbookKeyGen gen) GoldwasserMicali.encryptWord := by
  intro adversary hadversary
  have hD := hQR (GoldwasserMicali.qrWordDistinguisher maxLen adversary)
    (GoldwasserMicali.isPPTOn_qrWordDistinguisher hmax hadversary)
  negligible using fun n =>
    GoldwasserMicali.advantage_textbookWordGame_le_qr maxLen (hsize n) adversary

/-- **Adaptive chosen-index privacy of `gmMatrixFamily` under `blumKeyGen`**: over the growing flat
index types `Fin (s n ^ 2)` (binary-encoded), from `QuadraticResiduosityHard` on Blum moduli
without any prime-size upper bound. -/
theorem isChosenIndexPrivate_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hsize hQR hs)
    (computableInPolyTime_gmMatrixEncodeWord hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, gmMatrixEncodeWord])
    (eval_serverQuery_gmMatrixFamily _ s)

/-- **Adaptive chosen-index privacy of `gmMatrixFamily` under `textbookKeyGen`**: from
`QuadraticResiduosityHard` without any Blum restriction or prime-size upper bound. -/
theorem isChosenIndexPrivate_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ 2)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR hs)
    (computableInPolyTime_gmMatrixEncodeWord hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, gmMatrixEncodeWord])
    (eval_serverQuery_gmMatrixFamily _ s)

/-! ### Communication -/

/-- **Communication of `gmMatrixFamily` under `blumKeyGen`**: at most
`gmMatrixWireBound (s n) (s n) (sizeBound n) = (12 K + 3) + 2 s (4 K + 1)` bits, i.e.
`O(√(N n) · K n)` for `N n = s n ^ 2` and prime bit-length cap `K n = sizeBound n`. -/
theorem hasCommBound_gmMatrixFamily_blum {gen : ℕ → ProbComp ModulusDesc} {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmMatrixWireBound (s n) (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmMatrixCPIR_blum hupper (s n) (s n)).comap

/-- **Communication of `gmMatrixFamily` under `textbookKeyGen`**. -/
theorem hasCommBound_gmMatrixFamily_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (s : ℕ → ℕ) :
    (gmMatrixFamily (GoldwasserMicali.textbookKeyGen gen) s).HasCommBound
      (fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmMatrixWireBound (s n) (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmMatrixCPIR_textbook hupper (s n) (s n)).comap

/-- The matrix wire bound is `O(√N · K)`: at most `20 * s * (K + 1)` for an `s × s` matrix with
prime bit-length cap `K`, whenever `s ≥ 1`. -/
theorem gmMatrixWireBound_le_sqrt_mul (s K : ℕ) (hs : 1 ≤ s) :
    gmMatrixWireBound s s K ≤ 20 * s * (K + 1) := by
  simp only [gmMatrixWireBound]
  nlinarith

/-- **Sublinear communication of `gmMatrixFamily`**: whenever `8 * K n + 4 ≤ s n`, the wire bound
is strictly below the database size `N n = s n ^ 2`. -/
theorem gmMatrixFamily_comm_lt_dbSize {s K : ℕ → ℕ} {n : ℕ} (h : 8 * K n + 4 ≤ s n) :
    gmMatrixWireBound (s n) (s n) (K n) < s n ^ 2 := by
  rw [sq]
  exact gmMatrixWireBound_lt_sq h

/-! ### Honest-Party Efficiency -/

/-- **Strict-PPT query generation of `gmMatrixFamily`**, given strict-PPT key generation and a
unary polynomial-time side length `s`. -/
theorem isPPTOn_query_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encBits encBits)
      (fun ⟨n, i⟩ => (gmMatrixFamily keyGen s).query n i) := by
  have hprog : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun (⟨n, w⟩ : ℕ × List Bool) => do
        let keys ← keyGen n
        let ct ← GoldwasserMicali.encryptWord n keys.1 (gmMatrixEncodeWord s n w)
        return (keys.2, encProd encBits encBits (keys.1, ct))) := by
    have hbit := GoldwasserMicali.isPPTOn_encryptWord
    change IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, pk, bits⟩ => GoldwasserMicali.encryptWord n pk bits) at hbit
    realize_ppt
  have hview : ComputableInPolyTime (fun (x : Σ n, Fin (s n ^ 2)) => (x.1, encNat x.2.val))
      (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encUnary encBits) :=
    ComputableInPolyTime.sigmaView encUnary encBits (enc := fun n => encFinNat (s n ^ 2))
      (fun _ (i : Fin _) => encNat i.val) fun _ _ => rfl
  refine (hprog.preprocess hview).congr fun ⟨n, i⟩ => ?_
  dsimp only [gmMatrixFamily]
  simp only [SingleServerCPIRFamily.query_ofSeq, SingleServerCPIR.query_comap, gmMatrixCPIR,
    gmMatrixEncodeWord, ofBits_encNat, oneHotBits_eq_oneHotNat, finProdFinEquiv_symm_apply,
    Fin.modNat, Fin.val_cast]

/-- Left-fold form of the homomorphic XOR dot product over zipped `(bit, ciphertext)` pairs. -/
@[expose] def gmHomDotFold (N : ℕ) (l : List (Bool × ℕ)) : ℕ :=
  l.foldl (fun acc bc => if bc.1 then bc.2 * acc % N else acc) (1 % N)

/-- `gmHomDotNat` is the left fold `gmHomDotFold` over the reversed zipped list. -/
theorem gmHomDotNat_eq_gmHomDotFold (N : ℕ) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts = gmHomDotFold N (bits.zip cts).reverse := by
  rw [gmHomDotFold, List.foldl_reverse]
  induction bits generalizing cts with
  | nil => rfl
  | cons b bs ih =>
    cases cts with
    | nil => rfl
    | cons c cs =>
      simp only [gmHomDotNat, List.zip_cons_cons, List.foldr_cons, ih cs,
        GoldwasserMicali.mulCiphertextsNat]

/-- `gmHomDotFold` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_gmHomDotFold :
    ComputableInPolyTime (fun p : ℕ × List (Bool × ℕ) => gmHomDotFold p.1 p.2)
      (encProd encNat (encList (encProd encBool encNat))) encNat := by
  let E := encProd encNat (encList (encProd encBool encNat))
  have hstep : ComputableInPolyTime
      (fun (((N, acc), (b, c)) : (ℕ × ℕ) × (Bool × ℕ)) => if b then c * acc % N else acc)
      (encProd (encProd encNat encNat) (encProd encBool encNat)) encNat := by
    realize_ppt
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth (encIn := E)
    (encL := encList (encProd encBool encNat)) (encB := encNat)
    (par := fun p : ℕ × List (Bool × ℕ) => p.1) (list := fun p => p.2)
    (init := fun p => 1 % p.1)
    (step := fun N acc bc => if bc.1 then bc.2 * acc % N else acc)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hstep (growth := fun p => (E p).length) .self
    (fun p acc bc hbc => by
      have hmem := SizedListEncoding.length_elem_le (encA := encProd encBool encNat)
        (encL := encList (encProd encBool encNat)) p.2 bc hbc
      have hpair : (encNat bc.2).length ≤ (encProd encBool encNat bc).length := by enc_len
      have hlist : (encList (encProd encBool encNat) p.2).length ≤ (E p).length := by enc_len [E]
      split_ifs
      · simp only [encNat_apply, Nat.size_eq_bits_len] at hpair ⊢
        have h1 : (bc.2 * acc % p.1).size ≤ (bc.2 * acc).size :=
          Nat.size_le_size (Nat.mod_le _ _)
        have h2 := Nat.size_mul_le bc.2 acc
        omega
      · omega)
  simpa only [gmHomDotFold] using h

/-- Word-level server answer of `gmMatrixFamily` on side length `s`, flattened database `db`, and
query `q`: for each row `a < s`, homomorphically select from the `s`-bit row slice of `db`. -/
@[expose] def gmMatrixAnswerWord (s : ℕ) (db q : List Bool) : List Bool :=
  encList encBits ((List.range s).map fun a =>
    encNat (gmHomDotFold (ofBits (undelimit (undelimit q)))
      ((((db.drop (a * s)).take s).zip ((frames (dropDelimited q)).map ofBits)).reverse)))

/-- The server answer of `gmMatrixFamily` is the word-level algorithm `gmMatrixAnswerWord` on the
flattened database `List.ofFn x`. -/
theorem answer_gmMatrixFamily (keyGen : ℕ → ProbComp (List Bool × List Bool)) (s : ℕ → ℕ)
    (n : ℕ) (x : Fin (s n ^ 2) → Bool) (q : List Bool) :
    (gmMatrixFamily keyGen s).answer n x q = gmMatrixAnswerWord (s n) (List.ofFn x) q := by
  simp only [gmMatrixFamily, SingleServerCPIRFamily.answer_ofSeq, SingleServerCPIR.answer_comap,
    gmMatrixCPIR, gmMatrixAnswerWord]
  congr 1
  apply List.ext_getElem (by simp)
  intro a h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hof : List.ofFn (x ∘ Fin.cast (sq (s n)).symm) = List.ofFn x :=
    List.ext_getElem (by simp [sq]) fun _ _ _ => by simp
  have hrow : List.ofFn (BitString.block (x ∘ Fin.cast (sq (s n)).symm) ⟨a, by simpa using h₁⟩) =
      ((List.ofFn x).drop (a * s n)).take (s n) := by
    rw [← BitString.listBlock_ofFn, BitString.listBlock, hof]
  rw [hrow, gmHomDotNat_eq_gmHomDotFold]

/-- `gmMatrixAnswerWord` is polynomial-time on `(1ⁿ, db, q)` whenever the side length `s` is
unary polynomial-time. -/
theorem computableInPolyTime_gmMatrixAnswerWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (⟨n, db, q⟩ : ℕ × List Bool × List Bool) => gmMatrixAnswerWord (s n) db q)
      (encProd encUnary (encProd (encList encBool) encBits)) encBits := by
  let E := encProd encUnary (encProd (encList encBool) encBits)
  have hframes : ComputableInPolyTime (fun w : List Bool => (frames (dropDelimited w)).map ofBits)
      encBits (encList encNat) := by
    realize_ppt
  have hN : ComputableInPolyTime
      (fun (⟨_, _, q⟩, _) => ofBits (undelimit (undelimit q))) (encProd E encUnary) encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.undelimit.comp (by realize_ppt)))
  have hcts : ComputableInPolyTime
      (fun (⟨_, _, q⟩, _) => (frames (dropDelimited q)).map ofBits)
      (encProd E encUnary) (encList encNat) :=
    hframes.comp (by realize_ppt)
  have hrow : ComputableInPolyTime
      (fun (⟨n, db, _⟩, a) => (db.drop (a * s n)).take (s n))
      (encProd E encUnary) (encList encBool) :=
    ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput (by realize_ppt) (by realize_ppt)) (by realize_ppt)
  have hzip : ComputableInPolyTime
      (fun (⟨n, db, q⟩, a) =>
        (((db.drop (a * s n)).take (s n)).zip ((frames (dropDelimited q)).map ofBits)).reverse)
      (encProd E encUnary) (encList (encProd encBool encNat)) :=
    (ComputableInPolyTime.listReverse _).comp
      ((ComputableInPolyTime.zip encBool encNat).comp (hrow.prod hcts))
  have hf : ComputableInPolyTime
      (fun (⟨n, db, q⟩, a) =>
        encNat (gmHomDotFold (ofBits (undelimit (undelimit q)))
          ((((db.drop (a * s n)).take (s n)).zip
            ((frames (dropDelimited q)).map ofBits)).reverse)))
      (encProd E encUnary) encBits :=
    (computableInPolyTime_gmHomDotFold.comp (hN.prod hzip)).encoding_comp
  have hrange : ComputableInPolyTime (fun ⟨n, _, _⟩ => List.range (s n)) E (encList encUnary) := by
    realize_ppt
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (⟨n, db, q⟩ : ℕ × List Bool × List Bool) (a : ℕ) =>
      encNat (gmHomDotFold (ofBits (undelimit (undelimit q)))
        ((((db.drop (a * s n)).take (s n)).zip
          ((frames (dropDelimited q)).map ofBits)).reverse)))
    hrange hf
  exact hmap.encoding_comp

/-- **Polynomial-time server answer of `gmMatrixFamily`** on `(1ⁿ, database, query)`, with the
database encoded in canonical index order by `encFinFn`. -/
theorem computableInPolyTime_answer_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ n, (Fin (s n ^ 2) → Bool) × List Bool) =>
        (gmMatrixFamily keyGen s).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun n => encProd (encFinFn (s n ^ 2) encBool) encBits) encBits := by
  have hview := ComputableInPolyTime.sigmaView (β := fun n => (Fin (s n ^ 2) → Bool) × List Bool)
    (enc := fun n => encProd (encFinFn (s n ^ 2) encBool) encBits) encUnary
    (encProd (encList encBool) encBits) (fun _ p => (List.ofFn p.1, p.2)) fun _ _ => rfl
  have h := (computableInPolyTime_gmMatrixAnswerWord hs).comp hview
  simpa only [Function.comp_def, answer_gmMatrixFamily] using h

/-- Word-level reconstruction of `gmMatrixFamily`: decrypt the answer ciphertext of row
`j / s` of the binary-encoded flat index `j`. -/
@[expose] def gmMatrixReconstructWord (s j : ℕ) (sk ans : List Bool) : Bool :=
  GoldwasserMicali.decrypt sk ((frames ans).getD (j / s) [])

/-- `gmMatrixReconstructWord` is polynomial-time on `(1ⁿ, j, sk, ans)`. -/
theorem computableInPolyTime_gmMatrixReconstructWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (⟨n, j, sk, ans⟩ : ℕ × ℕ × List Bool × List Bool) =>
        gmMatrixReconstructWord (s n) j sk ans)
      (encProd encUnary (encProd encNat (encProd encBits encBits))) encBool := by
  let E := encProd encUnary (encProd encNat (encProd encBits encBits))
  have hget : ComputableInPolyTime
      (fun ⟨n, j, _, ans⟩ => (frames ans).getD (j / s n) []) E encBits :=
    ComputableInPolyTime.listGetD_binary [] (by realize_ppt) (by realize_ppt)
  have hsk : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ => sk) E encBits := by realize_ppt
  exact GoldwasserMicali.computableInPolyTime_decrypt.comp (hsk.prod hget)

/-- **Polynomial-time reconstruction of `gmMatrixFamily`** on `(1ⁿ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_gmMatrixFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ n, Fin (s n ^ 2) × List Bool × List Bool) =>
        let (i, sk, ans) := x.2
        encBool ((gmMatrixFamily keyGen s).reconstruct x.1 i sk ans))
      (encSigma encUnary fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits))
      encBits := by
  have hview := ComputableInPolyTime.sigmaView
    (β := fun n => Fin (s n ^ 2) × List Bool × List Bool)
    (enc := fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits)) encUnary
    (encProd encNat (encProd encBits encBits)) (fun _ (i, sk, ans) => (i.val, sk, ans))
    fun _ _ => rfl
  have h := ((computableInPolyTime_gmMatrixReconstructWord hs).comp hview).encoding_comp
  convert h using 2 with ⟨n, i, sk, ans⟩
  simp [gmMatrixFamily, SingleServerCPIRFamily.reconstruct_ofSeq,
    SingleServerCPIR.reconstruct_comap, gmMatrixCPIR, gmMatrixReconstructWord,
    finProdFinEquiv_symm_apply, Fin.divNat]

/-- **Honest-party efficiency of `gmMatrixFamily`**: strict-PPT query generation (given strict-PPT
key generation), and polynomial-time answer and reconstruction, for every unary polynomial-time
side length `s`. -/
theorem isEfficient_gmMatrixFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmMatrixFamily keyGen s).IsEfficient (fun n => encFinNat (s n ^ 2))
      (fun n => encFinFn (s n ^ 2) encBool) (fun _ => encBool) where
  query_isPPT := isPPTOn_query_gmMatrixFamily hkey hs
  answer_polyTime := computableInPolyTime_answer_gmMatrixFamily keyGen hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_gmMatrixFamily keyGen hs

/-! ### Simultaneous Headline Theorem -/

/-- **Simultaneous security, sublinearity, and efficiency of the growing Goldwasser–Micali matrix
family** (Blum moduli): perfect correctness, adaptive chosen-index privacy over `Fin (s n ^ 2)`
from `QuadraticResiduosityHard`, `O(√(N n) · K n)` communication (strictly below `N n` once
`8 * K n + 4 ≤ s n`), and honest-party efficiency, for every unary polynomial-time side length
`s` and strict-PPT modulus sampler `gen`. -/
theorem gmMatrixFamily_blum_secure_sublinear_efficient {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    let P := gmMatrixFamily (GoldwasserMicali.blumKeyGen gen) s
    let B := fun n => gmMatrixWireBound (s n) (s n) (sizeBound n)
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun n => encFinNat (s n ^ 2)) ∧ P.HasCommBound B ∧
      (∀ n, 1 ≤ s n → B n ≤ 20 * s n * (sizeBound n + 1)) ∧
      (∀ n, 8 * sizeBound n + 4 ≤ s n → B n < s n ^ 2) ∧
      P.IsEfficient (fun n => encFinNat (s n ^ 2)) (fun n => encFinFn (s n ^ 2) encBool)
        (fun _ => encBool) :=
  ⟨isCorrect_gmMatrixFamily_blum hblum s,
    isChosenIndexPrivate_gmMatrixFamily_blum hblum hsize hQR hs,
    hasCommBound_gmMatrixFamily_blum hupper s,
    fun n hn => gmMatrixWireBound_le_sqrt_mul (s n) (sizeBound n) hn,
    fun _ h => gmMatrixFamily_comm_lt_dbSize h,
    isEfficient_gmMatrixFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) hs⟩

end Cslib.Crypto.Protocols.PIR.Computational
