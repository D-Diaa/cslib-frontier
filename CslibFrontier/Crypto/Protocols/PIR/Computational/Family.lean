/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Crypto.Game
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Growing Families of Single-Server Computational PIR Protocols

Asymptotic single-server computational Private Information Retrieval (cPIR) motivated by
[KushilevitzOstrovsky1997]: the database index type `ι n` and entry type `β n` may grow with the
security parameter `n`, so that communication can be compared against the database size `N(n)` as
`n → ∞` while privacy holds against uniform strict-PPT adversaries.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily`: security-parameter-indexed
  family of one-round single-server cPIR protocols over databases `ι n → β n`.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.ofSeq`: family running the
  `n`-th member of a sequence of fixed-shape protocols at security parameter `n`.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsCorrect`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsStatCorrect`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.HasCommBound`: pointwise
  correctness and worst-case communication.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsCompPrivate`: computational
  indistinguishability of server queries along every pair of polynomial-time index sequences.
* `Cslib.Crypto.Protocols.PIR.Computational.ChosenIndexAdversaryFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsChosenIndexPrivate`: adaptive
  chosen-index privacy over growing index types against uniform strict-PPT adversaries.
* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.IsEfficient`: honest-party
  efficiency (strict-PPT query generation, polynomial-time answer and reconstruction).
* `Cslib.Crypto.Protocols.PIR.Computational.encFinNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.oneHotNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.flatToMatrixIdx`,
  `Cslib.Crypto.Protocols.PIR.Computational.flatToMatrixDb`,
  `Cslib.Crypto.Protocols.PIR.Computational.pkQueryProgram`: shared wire encodings and matrix /
  public-key query helpers used by concrete growing cPIR families.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.isCorrect_ofSeq`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.isStatCorrect_ofSeq`,
  `Cslib.Crypto.Protocols.PIR.Computational.SingleServerCPIRFamily.hasCommBound_ofSeq`: lifting
  pointwise guarantees.
* `SingleServerCPIRFamily.IsChosenIndexPrivate.isCompPrivate`: adaptive chosen-index privacy
  implies query privacy along polynomial-time index sequences.
* `SingleServerCPIRFamily.isChosenIndexPrivate_of_serverQuery`: transfer of fixed-type chosen-index
  privacy over index words to a family.
* `SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family`: `Encryption.WordINDCPA` implies
  adaptive chosen-index privacy for every family whose server query matches `pkCiphertextQuery` on
  a polynomial-time equal-length encoding of the encoded index.
* `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_oneHotNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_pkQueryProgram`,
  `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_sigma_finNat`: uniform complexity certificates.

## Scope and modeling boundaries

* **Uniform model**: `IsCompPrivate` quantifies only over index sequences whose encodings are
  computable in polynomial time from `1ⁿ`, matching `ComputationallyIndistinguishable`.
* **Non-collapsing chosen-index privacy**: Because `ι n` may grow with `n`, the `WordINDCPA` bridge
  requires a genuine polynomial-time index-to-plaintext encoder `encodeWord`, rather than finite
  case dispatch as in `wordINDCPA_chosenIndexPrivate_of_finite`.

## References

This module is an **original** asymptotic family interface complementing
`CslibFrontier.Crypto.Protocols.PIR.Computational.Basic` (no internal theorem numbers from
[KushilevitzOstrovsky1997] are claimed).

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- A security-parameter-indexed family of one-round single-server computational PIR protocols
over databases `ι n → β n` (entries default to `Bool`). -/
structure SingleServerCPIRFamily (ι : ℕ → Type) (β : ℕ → Type := fun _ => Bool) where
  /-- Randomized query generation on security parameter `n` and index `i : ι n`, returning
  `(state, serverQuery)`. -/
  query : (n : ℕ) → ι n → ProbComp (List Bool × List Bool)
  /-- Deterministic server answer on security parameter `n`, database `x`, and query `q`. -/
  answer : (n : ℕ) → (ι n → β n) → List Bool → List Bool
  /-- Deterministic reconstruction on security parameter `n`, index `i`, state, and answer. -/
  reconstruct : (n : ℕ) → ι n → List Bool → List Bool → β n

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

/-- The family whose member at security parameter `n` is the `n`-th fixed-shape protocol `P n`,
run at security parameter `n`. -/
@[expose] def ofSeq (P : ∀ n, SingleServerCPIR (ι n) (β n)) : SingleServerCPIRFamily ι β where
  query n := (P n).query n
  answer n := (P n).answer n
  reconstruct n := (P n).reconstruct n

/-- One-round execution at security parameter `n` on database `x` and index `i`. -/
@[expose] def run (P : SingleServerCPIRFamily ι β) (n : ℕ) (x : ι n → β n) (i : ι n) :
    ProbComp (β n) := do
  let (st, q) ← P.query n i
  return P.reconstruct n i st (P.answer n x q)

/-- Marginal distribution of the query word sent to the server. -/
@[expose] def serverQuery (P : SingleServerCPIRFamily ι β) (n : ℕ) (i : ι n) :
    ProbComp (List Bool) :=
  Prod.snd <$> P.query n i

/-- Perfect correctness at every security parameter, database, and index. -/
@[expose] def IsCorrect (P : SingleServerCPIRFamily ι β) : Prop :=
  ∀ n x i, ProbComp.eval (P.run n x i) = PMF.pure (x i)

/-- `δ`-statistical correctness: at security parameter `n` the output is within statistical
distance `δ n` of the requested entry. -/
@[expose] def IsStatCorrect (P : SingleServerCPIRFamily ι β) (δ : ℕ → ℝ≥0) : Prop :=
  ∀ n x i, CloseTo (ProbComp.eval (P.run n x i)) (PMF.pure (x i)) (δ n)

/-- Worst-case communication bound `B n` on query plus answer wire length. -/
@[expose] def HasCommBound (P : SingleServerCPIRFamily ι β) (B : ℕ → ℕ) : Prop :=
  ∀ n x i r q, (r, q) ∈ (ProbComp.eval (P.query n i)).support →
    q.length + (P.answer n x q).length ≤ B n

/-- Uniform asymptotic query privacy: along every pair of index sequences whose encodings are
polynomial-time computable from `1ⁿ`, the server-query ensembles are computationally
indistinguishable. -/
@[expose] def IsCompPrivate (P : SingleServerCPIRFamily ι β) (encIdx : ∀ n, ι n ↪ List Bool) :
    Prop :=
  ∀ i₀ i₁ : ∀ n, ι n,
    ComputableInPolyTime (fun n => encIdx n (i₀ n)) encUnary encBits →
    ComputableInPolyTime (fun n => encIdx n (i₁ n)) encUnary encBits →
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (P.serverQuery n (i₀ n)))
      (fun n => ProbComp.eval (P.serverQuery n (i₁ n)))

section OfSeq

variable {P : ∀ n, SingleServerCPIR (ι n) (β n)}

/-- The server query of `ofSeq P` at `n` is the server query of `P n` at `n`. -/
theorem serverQuery_ofSeq (n : ℕ) (i : ι n) :
    (ofSeq P).serverQuery n i = (P n).serverQuery n i :=
  rfl

/-- Pointwise perfect correctness lifts to the family. -/
theorem isCorrect_ofSeq (h : ∀ n, (P n).IsCorrect) : (ofSeq P).IsCorrect :=
  fun n x i => h n n x i

/-- Pointwise statistical correctness lifts to the family: if member `n` is `δs n`-correct, then
the family is correct with error `δs n n` at security parameter `n`. -/
theorem isStatCorrect_ofSeq {δs : ℕ → ℕ → ℝ≥0} (h : ∀ n, (P n).IsStatCorrect (δs n)) :
    (ofSeq P).IsStatCorrect fun n => δs n n :=
  fun n x i => h n n x i

/-- Pointwise communication bounds lift to the family: if member `n` has bound `Bs n`, then the
family has bound `Bs n n` at security parameter `n`. -/
theorem hasCommBound_ofSeq {Bs : ℕ → ℕ → ℕ} (h : ∀ n, (P n).HasCommBound (Bs n)) :
    (ofSeq P).HasCommBound fun n => Bs n n :=
  fun n x i r q hsupp => h n n x i r q hsupp

end OfSeq

/-- Enlarging the communication bound preserves `HasCommBound`. -/
theorem HasCommBound.mono {P : SingleServerCPIRFamily ι β} {B B' : ℕ → ℕ}
    (h : P.HasCommBound B) (hle : ∀ n, B n ≤ B' n) : P.HasCommBound B' :=
  fun n x i r q hsupp => (h n x i r q hsupp).trans (hle n)

end SingleServerCPIRFamily

/-! ### Adaptive Chosen-Index Privacy over Growing Index Types -/

/-- An adaptive chosen-index adversary against a family over index types `ι n`: it first chooses
two challenge indices in `ι n` and a state word, then receives a server query and outputs a bit. -/
structure ChosenIndexAdversaryFamily (ι : ℕ → Type) where
  /-- Choose two challenge indices `(i₀, i₁) : ι n × ι n` and save a state word. -/
  choose : (n : ℕ) → ProbComp ((ι n × ι n) × List Bool)
  /-- Receive the saved state and the server query, then output a distinguishing bit. -/
  guess : ℕ → List Bool → List Bool → ProbComp Bool

/-- Uniform strict-PPT admissibility: the encoded choice phase (replacing chosen indices by their
`encIdx n` images) and the guess phase are uniform strict PPT under unary `n`. -/
@[expose] def ChosenIndexAdversaryFamily.IsPPT {ι : ℕ → Type} (encIdx : ∀ n, ι n ↪ List Bool)
    (A : ChosenIndexAdversaryFamily ι) : Prop :=
  IsPPTOn encUnary (Encryption.encChoiceOut encBits)
      (fun n => (fun ((i₀, i₁), st) => ((encIdx n i₀, encIdx n i₁), st)) <$> A.choose n) ∧
    IsPPTOn Encryption.encGuessInput encBool (fun ⟨n, st, q⟩ => A.guess n st q)

namespace SingleServerCPIRFamily

variable {ι β : ℕ → Type}

/-- The adaptive chosen-index privacy experiment for a family `P`. -/
@[expose] def chosenIndexGame (P : SingleServerCPIRFamily ι β) (A : ChosenIndexAdversaryFamily ι)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let ((i₀, i₁), st) ← A.choose n
  let q ← P.serverQuery n (if bit then i₁ else i₀)
  A.guess n st q

/-- Adaptive chosen-index computational privacy for a growing family: every admissible adversary
has negligible advantage. -/
@[expose] def IsChosenIndexPrivate (P : SingleServerCPIRFamily ι β)
    (encIdx : ∀ n, ι n ↪ List Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (P.chosenIndexGame A false n))
    (fun A n => ProbComp.eval (P.chosenIndexGame A true n))
    (ChosenIndexAdversaryFamily.IsPPT encIdx)

/-- Adaptive chosen-index privacy implies query privacy along every pair of polynomial-time index
sequences. -/
theorem IsChosenIndexPrivate.isCompPrivate {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} (h : P.IsChosenIndexPrivate encIdx) :
    P.IsCompPrivate encIdx := by
  intro i₀ i₁ h₀ h₁ D hD
  let A : ChosenIndexAdversaryFamily ι :=
    { choose := fun n => pure ((i₀ n, i₁ n), [])
      guess := fun n _ q => D n q }
  have hA : A.IsPPT encIdx := by
    refine ⟨?_, ?_⟩
    · unfold Encryption.encChoiceOut
      dsimp only [A]
      have hpure : ∀ n, ((fun ((a, b), st) => ((encIdx n a, encIdx n b), st)) <$>
          (pure ((i₀ n, i₁ n), []) : ProbComp ((ι n × ι n) × List Bool))) =
          pure ((encIdx n (i₀ n), encIdx n (i₁ n)), []) := fun _ => rfl
      simp only [hpure]
      realize_ppt
    · unfold Encryption.encGuessInput
      dsimp only [A]
      realize_ppt
  refine Eq.mp ?_ (h A hA)
  congr 1
  funext n
  simp [A, chosenIndexGame, distinguishingGame_eq_bind, pmf_norm]

/-- Transfer of chosen-index privacy: if a fixed-type protocol `Q` over index *words* is
chosen-index private, and the family's server query at `i` agrees in law with `Q`'s server query
at the encoded index `encIdx n i`, then the family is chosen-index private. -/
theorem isChosenIndexPrivate_of_serverQuery {γ : Type} {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool} {Q : SingleServerCPIR (List Bool) γ}
    (hQ : Q.IsChosenIndexPrivate encBits)
    (hq : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (Q.serverQuery n (encIdx n i))) :
    P.IsChosenIndexPrivate encIdx := by
  intro A hA
  let A' : ChosenIndexAdversary (List Bool) :=
    { choose := fun n => (fun ((i₀, i₁), st) => ((encIdx n i₀, encIdx n i₁), st)) <$> A.choose n
      guess := A.guess }
  have hA' : A'.IsPPT encBits := hA
  refine Eq.mp ?_ (hQ A' hA')
  congr 1
  funext n
  have hgame : ∀ bit, ProbComp.eval (Q.chosenIndexGame A' bit n) =
      ProbComp.eval (P.chosenIndexGame A bit n) := by
    intro bit
    simp only [SingleServerCPIR.chosenIndexGame, chosenIndexGame, A', ProbComp.eval_bind,
      ProbComp.eval_map, PMF.bind_map]
    congr 1
    funext ⟨⟨i₀, i₁⟩, st⟩
    cases bit <;> simp [hq]
  exact congrArg₂ Game.advantage (hgame false) (hgame true)

/-- `Encryption.WordINDCPA` implies family chosen-index privacy: if `(keyGen, encryptWord)` is
`WordINDCPA`-secure and the family's server query at `i : ι n` is the public-key ciphertext query
on `encodeWord n (encIdx n i)`, for a polynomial-time encoder `encodeWord` producing equal-length
plaintexts at every security parameter, then the family is adaptively chosen-index private. -/
theorem wordINDCPA_chosenIndexPrivate_family {P : SingleServerCPIRFamily ι β}
    {encIdx : ∀ n, ι n ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeWord : ℕ → List Bool → List Bool}
    (hIND : Encryption.WordINDCPA keyGen encryptWord)
    (henc : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlen : ∀ n w₀ w₁, (encodeWord n w₀).length = (encodeWord n w₁).length)
    (hquery : ∀ n i, ProbComp.eval (P.serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord (fun _ => encodeWord n (encIdx n i)) n)) :
    P.IsChosenIndexPrivate encIdx := by
  let Q : SingleServerCPIR (List Bool) Unit :=
    { query := fun n w => (fun ct => ([], ct)) <$>
        pkCiphertextQuery keyGen encryptWord (fun k => encodeWord k w) n
      answer := fun _ _ _ => []
      reconstruct := fun _ _ _ _ => () }
  have hQq : ∀ n w, ProbComp.eval (Q.serverQuery n w) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord (fun k => encodeWord k w) n) := by
    intro n w
    simp [Q, SingleServerCPIR.serverQuery]
  have hQ : Q.IsChosenIndexPrivate encBits :=
    wordINDCPA_chosenIndexPrivate hIND (encodeIdx := encodeWord) henc hlen hQq
  exact isChosenIndexPrivate_of_serverQuery hQ fun n i => (hquery n i).trans (hQq n _).symm

/-! ### Honest-Party Efficiency -/

/-- Honest-party efficiency of a family with respect to index, database, and entry encodings:
query generation is uniform strict PPT on `(1ⁿ, i)` (`encSigma encUnary encIdx`, framing `n` in
unary and leaving `i` unframed), and server answer and client reconstruction are polynomial-time on
their framed `encSigma` / `encProd` inputs. -/
structure IsEfficient (P : SingleServerCPIRFamily ι β) (encIdx : ∀ n, ι n ↪ List Bool)
    (encDb : ∀ n, (ι n → β n) ↪ List Bool) (encβ : ∀ n, β n ↪ List Bool) : Prop where
  /-- Query generation is uniform strict PPT. -/
  query_isPPT :
    IsPPTOn (encSigma encUnary encIdx) (encProd encBits encBits) (fun ⟨n, i⟩ => P.query n i)
  /-- The server answer is polynomial-time on `(1ⁿ, database, query)`. -/
  answer_polyTime :
    ComputableInPolyTime
      (fun ⟨n, x, q⟩ => P.answer n x q)
      (encSigma encUnary (fun n => encProd (encDb n) encBits)) encBits
  /-- Client reconstruction is polynomial-time on `(1ⁿ, index, state, answer)`. -/
  reconstruct_polyTime :
    ComputableInPolyTime
      (fun ⟨n, i, st, ans⟩ => encβ n (P.reconstruct n i st ans))
      (encSigma encUnary (fun n => encProd (encIdx n) (encProd encBits encBits))) encBits

end SingleServerCPIRFamily

/-! ### Flat Index Encodings and Polynomial-Time Wire Helpers -/

/-- Binary encoding of a flat database index `i : Fin N` as the unframed binary word `encNat i.val`
(`Fin.valEmbedding.trans encNat`). -/
@[expose] def encFinNat (N : ℕ) : Fin N ↪ List Bool :=
  Fin.valEmbedding.trans encNat

/-- Unfolding lemma for `encFinNat`. -/
@[simp] theorem encFinNat_apply (N : ℕ) (i : Fin N) : encFinNat N i = encNat i.val :=
  rfl

/-- One-hot Boolean list of length `len` with `true` exactly at position `j` (all `false` when
`len ≤ j`), indexed by a natural number. -/
@[expose] def oneHotNat (len j : ℕ) : List Bool :=
  (List.range len).map fun t => decide (t = j)

/-- `oneHotBits` agrees with `oneHotNat` at the index value. -/
theorem oneHotBits_eq_oneHotNat (len : ℕ) (idx : Fin len) :
    oneHotBits len idx = oneHotNat len idx.val := by
  apply List.ext_getElem (by simp [oneHotNat])
  intro j h₁ h₂
  simp [oneHotNat]

/-- The one-hot builder is polynomial-time from a unary length and a binary position. -/
@[fun_prop] theorem computableInPolyTime_oneHotNat {γ : Type} {encIn : γ ↪ List Bool}
    {len j : γ → ℕ} (hlen : ComputableInPolyTime len encIn encUnary)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => oneHotNat (len x) (j x)) encIn encBits := by
  have heq : (fun x => oneHotNat (len x) (j x)) =
      fun x => (List.range (len x)).map fun t => decide (j x = t) := by
    funext x
    simp [oneHotNat, eq_comm]
  rw [heq]
  have hmap : ComputableInPolyTime
      (fun x => (List.range (len x)).map fun t => decide (j x = t)) encIn (encList encBool) := by
    realize_ppt
  exact (bits_encList_polyTime encBool).2.comp hmap

/-- Dependent pairs `(n, i)` with `i : Fin (N n)` under `encFinNat` are encoded as the plain pair
`(n, i.val)` under `encProd encUnary encNat`. -/
theorem computableInPolyTime_sigma_finNat (N : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Σ n, Fin (N n) => (x.1, x.2.val))
      (encSigma encUnary fun n => encFinNat (N n)) (encProd encUnary encNat) :=
  ComputableInPolyTime.sigmaView encUnary encNat (fun _ (i : Fin _) => i.val) fun _ _ => rfl

/-- Split a flat index `i : Fin (s ^ 2)` into row `i / s` and column `i % s` of an `s × s`
matrix. -/
@[expose] def flatToMatrixIdx (s : ℕ) (i : Fin (s ^ 2)) : Fin s × Fin s :=
  finProdFinEquiv.symm (Fin.cast (sq s) i)

/-- View a flat database `x : Fin (s ^ 2) → α` as an `s × s` matrix in row-major order. -/
@[expose] def flatToMatrixDb {α : Type} (s : ℕ) (x : Fin (s ^ 2) → α) : Fin s × Fin s → α :=
  fun p => x (Fin.cast (sq s).symm (finProdFinEquiv p))

/-- Reading `flatToMatrixDb` at `flatToMatrixIdx s i` recovers `x i`. -/
@[simp] theorem flatToMatrixDb_flatToMatrixIdx {α : Type} (s : ℕ) (x : Fin (s ^ 2) → α)
    (i : Fin (s ^ 2)) : flatToMatrixDb s x (flatToMatrixIdx s i) = x i := by
  simp only [flatToMatrixDb, flatToMatrixIdx, Equiv.apply_symm_apply]
  rfl

/-- Row coordinate of `flatToMatrixIdx s i` is `i.val / s`. -/
@[simp] theorem val_flatToMatrixIdx_fst (s : ℕ) (i : Fin (s ^ 2)) :
    (flatToMatrixIdx s i).1.val = i.val / s := by
  simp [flatToMatrixIdx, finProdFinEquiv_symm_apply, Fin.divNat]

/-- Column coordinate of `flatToMatrixIdx s i` is `i.val % s`. -/
@[simp] theorem val_flatToMatrixIdx_snd (s : ℕ) (i : Fin (s ^ 2)) :
    (flatToMatrixIdx s i).2.val = i.val % s := by
  simp [flatToMatrixIdx, finProdFinEquiv_symm_apply, Fin.modNat]

/-- Row `a` of the row-major matrix view of a flat database is the corresponding slice of
`List.ofFn x`. -/
theorem ofFn_flatToMatrixDb_row {α : Type} (s : ℕ) (x : Fin (s ^ 2) → α) (a : Fin s) :
    List.ofFn (fun j : Fin s => flatToMatrixDb s x (a, j)) =
      ((List.ofFn x).drop (a.val * s)).take s := by
  apply List.ext_getElem
  · have ha := a.isLt
    have : a.val * s + s ≤ s ^ 2 := by rw [sq]; nlinarith
    simp only [List.length_ofFn, List.length_take, List.length_drop]
    omega
  · intro j h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, flatToMatrixDb]
    congr 1
    ext
    simp [finProdFinEquiv_apply_val]
    ring

/-- The honest public-key query program on an index word `w`: sample `(pk, sk) ← keyGen n`, encrypt
the plaintext `encodeWord n w`, and return `(sk, encProd encBits encBits (pk, ct))`. -/
@[expose] def pkQueryProgram (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (encodeWord : ℕ → List Bool → List Bool) (n : ℕ) (w : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let (pk, sk) ← keyGen n
  let ct ← encryptWord n pk (encodeWord n w)
  return (sk, encProd encBits encBits (pk, ct))

/-- The server-query marginal of `pkQueryProgram` is `pkCiphertextQuery`. -/
theorem eval_map_snd_pkQueryProgram (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (encodeWord : ℕ → List Bool → List Bool) (n : ℕ) (w : List Bool) :
    ProbComp.eval (Prod.snd <$> pkQueryProgram keyGen encryptWord encodeWord n w) =
      ProbComp.eval (pkCiphertextQuery keyGen encryptWord (fun _ => encodeWord n w) n) := by
  simp [pkQueryProgram, pkCiphertextQuery, ProbComp.eval_map, ProbComp.eval_bind]

/-- `pkQueryProgram` is uniform strict PPT whenever key generation and word encryption are, and
the plaintext encoder is polynomial-time. -/
theorem isPPTOn_pkQueryProgram {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encryptWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {encodeWord : ℕ → List Bool → List Bool}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (henc : IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, pk, m⟩ => encryptWord n pk m))
    (hword : ComputableInPolyTime (fun p : ℕ × List Bool => encodeWord p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => pkQueryProgram keyGen encryptWord encodeWord p.1 p.2) := by
  unfold encKeyedInput at henc
  realize_ppt [pkQueryProgram]

/-- Query generation for a family over flat indices `Fin (N n)` is uniform strict PPT whenever it
factors through a uniform strict-PPT program on `(1ⁿ, i.val)`. -/
theorem isPPTOn_sigma_finNat {N : ℕ → ℕ} {α : Type} {out : α ↪ List Bool}
    {query : (n : ℕ) → Fin (N n) → ProbComp α} {g : ℕ × ℕ → ProbComp α}
    (hg : IsPPTOn (encProd encUnary encNat) out g) (hq : ∀ n i, query n i = g (n, i.val)) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (N n)) out (fun x => query x.1 x.2) := by
  simp only [hq]
  exact hg.preprocess (computableInPolyTime_sigma_finNat N)

end Cslib.Crypto.Protocols.PIR.Computational
