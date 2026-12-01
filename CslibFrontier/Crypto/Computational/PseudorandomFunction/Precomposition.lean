/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Coins
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Pseudorandom functions under injective precomposition

An efficiently computable injection into the valid query domain of a secure word PRF preserves
pseudorandomness. The reduction forwards valid queries and rejects malformed requests. Its
ideal oracle rekeys the memo table, preserving the answers to repeated queries.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOn.precompose_injective`: security over a general word domain.
* `Cslib.Crypto.PseudorandomFunctionOver.precompose_injective`: the fixed-width specialization.
* `Cslib.Crypto.PseudorandomFunctionOn.toBitwise`: Theorem 6.10 ([BonehShoup2023], Version 0.6,
  §6.8, printed pp. 239–240) in the word model with bit blocks.

The key and output widths may differ from the block width. The security parameter is the key
length. Block sequences are represented by their concatenated bits, with a positive block width
and at most the prescribed number of blocks. The source's example padding adds a `true` bit and
enough `false` bits to reach the next block boundary.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM

private abbrev Cache := List (List Bool × List Bool)

private def rekey (encode : List Bool → List Bool) : Cache → Cache :=
  List.map (fun entry => (encode entry.1, entry.2))

private theorem lookup_rekey (encode : List Bool → List Bool) (valid : List Bool → Bool)
    (hi : Set.InjOn encode {q | valid q = true}) (query : List Bool) (hq : valid query = true)
    (cache : Cache) (hc : ∀ entry ∈ cache, valid entry.1 = true) :
    (rekey encode cache).lookup (encode query) = cache.lookup query := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    have he := hc (key, value) (List.mem_cons_self ..)
    have hr := ih fun e hem => hc e (List.mem_cons_of_mem _ hem)
    have hmatch : encode query = encode key ↔ query = key :=
      ⟨hi hq he, congrArg encode⟩
    simp only [rekey, List.map_cons, List.lookup_cons_eq_ite, hmatch] at hr ⊢
    rw [hr]

private theorem cachedDistOracle_rekey (encode : List Bool → List Bool)
    (valid targetValid : List Bool → Bool) (dist : PMF (List Bool))
    (hi : Set.InjOn encode {q | valid q = true})
    (ht : ∀ query, valid query = true → targetValid (encode query) = true)
    (query : List Bool) (cache : Cache) (hc : ∀ entry ∈ cache, valid entry.1 = true) :
    (cachedDistOracle valid dist query cache).map
        (fun (answer, next) => (answer, rekey encode next)) =
      if valid query then cachedDistOracle targetValid dist (encode query) (rekey encode cache)
      else PMF.pure ([], rekey encode cache) := by
  by_cases hq : valid query = true
  · simp only [cachedDistOracle, hq, ht query hq, ite_true]
    have hl := lookup_rekey encode valid hi query hq cache hc
    unfold memoize
    rw [hl]
    cases cache.lookup query <;>
      simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, rekey]
  · simp [cachedDistOracle, hq, PMF.pure_map]

private theorem cachedDistOracle_support_invariant (valid : List Bool → Bool)
    (dist : PMF (List Bool)) (width : ℕ)
    (hsample : ∀ reply ∈ dist.support, reply.length = width)
    (query : List Bool) (cache : Cache)
    (hc : ∀ entry ∈ cache, valid entry.1 = true ∧ entry.2.length = width)
    (result : List Bool × Cache)
    (hresult : result ∈ (cachedDistOracle valid dist query cache).support) :
    result.1.length ≤ width ∧
      ∀ entry ∈ result.2, valid entry.1 = true ∧ entry.2.length = width := by
  by_cases hq : valid query = true
  · simp only [cachedDistOracle, hq, ite_true] at hresult
    obtain ⟨hanswer, hcache⟩ := RandomOracle.memoize_invariant _
      (fun key reply => valid key = true ∧ reply.length = width) query cache hc
      (fun reply hreply => ⟨hq, hsample reply hreply⟩) result hresult
    exact ⟨hanswer.2.le, hcache⟩
  · simp only [cachedDistOracle, ite_eq_right hq, PMF.mem_support_pure_iff] at hresult
    rw [hresult]
    exact ⟨Nat.zero_le _, hc⟩

private def forward (valid : List Bool → Bool) (encode : List Bool → List Bool)
    (width : ℕ) (request : Unit × List Bool) : WordOracleComp Unit (List Bool) :=
  if valid request.2 then List.take width <$> ProbOracleComp.query ((), encode request.2)
  else pure []

private theorem runWith_injective_cachedDistOracle_take {α : Type}
    (encode : List Bool → List Bool) (valid targetValid : List Bool → Bool)
    (dist : PMF (List Bool)) (width : ℕ)
    (hsample : ∀ reply ∈ dist.support, reply.length = width)
    (hi : Set.InjOn encode {q | valid q = true})
    (ht : ∀ query, valid query = true → targetValid (encode query) = true)
    (program : ProbOracleComp (fun _ : Unit × List Bool => List Bool) α) :
    (ProbOracleComp.runWith (fun req => cachedDistOracle valid dist req.2) program []).map
        Prod.fst =
      (ProbOracleComp.runWith (fun req : Unit × List Bool =>
        cachedDistOracle targetValid dist req.2)
        (ProbOracleComp.simulate (forward valid encode width) program) []).map Prod.fst := by
  rw [ProbOracleComp.runWith_simulate]
  change _ = (ProbOracleComp.runWith _ program (rekey encode [])).map Prod.fst
  apply ProbOracleComp.runWith_map_fst_of_invariant
    _ _ (rekey encode) (fun cache => ∀ entry ∈ cache, valid entry.1 = true ∧ entry.2.length = width)
  · exact fun req cache hc answer next hnext =>
      (cachedDistOracle_support_invariant valid dist width hsample req.2 cache hc
        (answer, next) hnext).2
  · intro request cache hc
    have hstep := cachedDistOracle_rekey encode valid targetValid dist hi ht request.2 cache
      (fun entry he => (hc entry he).1)
    by_cases hq : valid request.2 = true
    · simp only [forward, hq, ite_true, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query] at hstep ⊢
      rw [← hstep, PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun result hr => ?_
      have hlen :=
        (cachedDistOracle_support_invariant valid dist width hsample request.2 cache hc result hr).1
      simp [List.take_of_length_le hlen]
    · simpa only [forward, ite_eq_right hq, ProbOracleComp.runWith_pure] using hstep
  · simp


private def reduction (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (forward (valid n) (encode n) (outLen n)) (A n aux)

private theorem eval_prfIdealGameOn_runWith (valid : ℕ → List Bool → Bool) (outLen : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn valid outLen A n) =
      (ProbOracleComp.runWith
        (fun req => cachedDistOracle (valid n) (BitString.uniformList (outLen n)) req.2)
        (A n []) []).map Prod.fst := by
  rw [prfIdealGameOn, ProbComp.eval_map]
  change (ProbComp.eval (((A n []).runState
    fun req => cachedRandomFunctionOracle (valid n) (outLen n) req.2).run [])).map Prod.fst = _
  simp only [ProbOracleComp.eval_runState, cachedRandomFunctionOracle,
    eval_cachedSamplerOracle, BitString.eval_sampleList]

private theorem ideal_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ)
    (hi : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn valid outLen A n) =
      ProbComp.eval (prfIdealGameOn targetValid outLen (reduction valid encode outLen A) n) := by
  simp only [eval_prfIdealGameOn_runWith, reduction]
  exact runWith_injective_cachedDistOracle_take (encode n) (valid n) (targetValid n)
    (BitString.uniformList (outLen n)) (outLen n)
    (fun _ h => BitString.length_of_mem_support_uniformList h) (hi n) (ht n) (A n [])

private theorem real_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (F : List Bool → List Bool → List Bool)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hF : ∀ key query, targetValid key.length query = true →
      (F key query).length = outLen key.length)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGameOn valid (fun key q => F key (encode key.length q)) A n) =
      ProbComp.eval (prfRealGameOn targetValid F (reduction valid encode outLen A) n) := by
  simp only [prfRealGameOn, reduction, ProbOracleComp.run_simulate, ProbComp.eval_bind,
    BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkeyMem => ?_
  have hkey := BitString.length_of_mem_support_uniformList hkeyMem
  refine congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_)
  by_cases hq : valid n req.2 = true
  · have htarget := ht n req.2 hq
    have htarget' : targetValid key.length (encode n req.2) = true := by
      rwa [hkey]
    have hwidth := (hF key _ htarget').trans (congrArg outLen hkey)
    simp only [prfOracleOn, forward, hq, htarget, hkey, ite_true, ProbOracleComp.run_map,
      ProbOracleComp.run_query, map_pure, List.take_of_length_le hwidth.le]
  · simp only [prfOracleOn, forward, ite_eq_right hq, ProbOracleComp.run_pure]


private theorem isOraclePPT_reduction {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encPair encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encPair encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (reduction valid encode outLen A) := by
  let E := encPair encUnary encBits
  let ERequest := encPair (encFinEnum Unit) encBits
  let en := (ComputableInPolyTime.fst E ERequest).fst'
  let emsg := (ComputableInPolyTime.snd E ERequest).snd'
  have hhandler : IsOraclePPTOn (encPair E ERequest) encBits
      (fun p => forward (valid p.1.1) (encode p.1.1) (outLen p.1.1) p.2) := by
    unfold forward
    exact IsOraclePPTOn.ite (hvalid.comp (en.prod emsg))
      (IsOraclePPTOn.query_take () (hencode.comp (en.prod emsg)) (houtLen.comp en))
      (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.isOraclePPTOn
  apply IsOraclePPTOn.isOraclePPT
  simp only [reduction, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact IsOraclePPTOn.interpret_preprocess_open' (operationEncoding := encFinEnum Unit)
    (prepare := id) (resources := fun (p : ℕ × List Bool) _ => outLen p.1)
    hA.on .id' hhandler
    (houtLen.comp (ComputableInPolyTime.fst E encBits).fst') (by
      intro p request reply hreply
      unfold forward at hreply
      split_ifs at hreply
      · obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
        exact List.length_take_le _ raw
      · rw [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hreply
        simp [hreply])

private theorem isQueryBounded_reduction (valid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ)
    {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool} (hQ : (A n aux).IsQueryBounded Q) :
    (reduction valid encode outLen A n aux).IsQueryBounded Q := by
  refine hQ.simulate fun request => ?_
  unfold forward
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ 1

/-- An efficient injection from a recognized word domain to the valid query domain of a PRF
preserves pseudorandomness. The strict oracle-PPT reduction forwards at most one query per
input query. Invalid queries receive empty replies and repeat queries get the cached reply. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.precompose_injective
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encPair encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encPair encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hi : ∀ n, Set.InjOn (encode n) {query | valid n query = true}) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) where
  polyTime := hF.polyTime.comp
    ((ComputableInPolyTime.fst encBits encBits).prod (hencode.comp
      ((ComputableInPolyTime.fst encBits encBits).length_bits_comp.prod
        (ComputableInPolyTime.snd encBits encBits))))
  length_eq key query hquery := hF.length_eq key _ (ht key.length query hquery)
  secure := by
    intro A hA
    have hB := isOraclePPT_reduction hvalid hencode houtLen hA
    refine negligible_of_le (hF.secure _ hB) fun n => ?_
    simp only [real_reduction valid targetValid encode outLen F ht hF.length_eq A n,
      ideal_reduction valid targetValid encode outLen hi ht A n, le_refl]

/-- Test whether the bit length is at most the block width times the block limit. -/
def boundedBitWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ) (word : List Bool) : Bool :=
  decide (word.length ≤ blockWidth n * maxBlocks n)

/-- Test whether a word consists of at most the prescribed number of complete blocks. -/
def boundedBlockWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ) (word : List Bool) : Bool :=
  decide (blockWidth n ∣ word.length ∧ word.length ≤ blockWidth n * maxBlocks n)

/-- Append a `true` bit, then pad with `false` bits up to the next block boundary.
Width zero returns the empty word. -/
@[expose] def padToNextBlock (width : ℕ) (word : List Bool) : List Bool :=
  padRequest (width * (word.length / width + 1)) word

private theorem padToNextBlock_injective {width : ℕ} (hpos : 0 < width) :
    Function.Injective (padToNextBlock width) := by
  intro x y h
  unfold padToNextBlock at h
  rw [← unpadRequest_padRequest (Nat.lt_mul_div_succ x.length hpos), h,
    unpadRequest_padRequest (Nat.lt_mul_div_succ y.length hpos)]

private theorem boundedBlockWordValid_padToNextBlock {blockWidth maxBlocks : ℕ → ℕ} {n : ℕ}
    {word : List Bool} (hword : boundedBitWordValid blockWidth maxBlocks n word = true) :
    boundedBlockWordValid blockWidth (fun n => maxBlocks n + 1) n
      (padToNextBlock (blockWidth n) word) = true := by
  have hlen : word.length ≤ blockWidth n * maxBlocks n := by
    simpa only [boundedBitWordValid, decide_eq_true_eq] using hword
  simp only [boundedBlockWordValid, decide_eq_true_eq, padToNextBlock, length_padRequest]
  exact ⟨⟨_, rfl⟩, Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.div_le_of_le_mul hlen))⟩

/-- Theorem 6.10 ([BonehShoup2023], v0.6, §6.8, printed pp. 239–240) for concatenated bit
blocks. With positive block width, a secure PRF on aligned words of up to `maxBlocks n + 1`
blocks yields a secure PRF on arbitrary bit words of length at most `blockWidth n * maxBlocks n`.
The block width and limit use unary inputs and outputs. The encoding uses the delimiter
padding from the source. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.toBitwise {blockWidth maxBlocks outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn
      (boundedBlockWordValid blockWidth (fun n => maxBlocks n + 1)) outLen F)
    (hblock : ComputableInPolyTime blockWidth encUnary encUnary)
    (hblocks : ComputableInPolyTime maxBlocks encUnary encUnary)
    (hpos : ∀ n, 0 < blockWidth n) :
    PseudorandomFunctionOn (boundedBitWordValid blockWidth maxBlocks) outLen
      (fun key word => F key (padToNextBlock (blockWidth key.length) word)) := by
  have heval := hF.polyTime.comp ((ComputableInPolyTime.bitsReplicate false).prod
    (ComputableInPolyTime.const ([] : List Bool)))
  have hout : ComputableInPolyTime outLen encUnary encUnary := by
    refine (ComputableInPolyTime.length_bits.comp heval).of_enc_eq fun n => ?_
    have hwidth := hF.length_eq (List.replicate n false) [] (by simp [boundedBlockWordValid])
    simpa only [List.length_replicate, Function.comp_def] using congrArg encUnary hwidth.symm
  refine hF.precompose_injective ?_ ?_ hout
    (fun _ _ hword => boundedBlockWordValid_padToNextBlock hword)
    (fun n => (padToNextBlock_injective (hpos n)).injOn)
  · unfold boundedBitWordValid
    polytime
  · unfold padToNextBlock padRequest
    polytime

/-- A polynomial-time injection into a fixed-width PRF query domain preserves pseudorandomness.
This specializes domain-restricted injective precomposition. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOver.precompose_injective {inLen outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver inLen outLen F)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encPair encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encPair encUnary encBits) encBits)
    (hwidth : ∀ n msg, valid n msg = true → (encode n msg).length = inLen n)
    (hinjective : ∀ n, Set.InjOn (encode n) {msg | valid n msg = true}) :
    PseudorandomFunctionOn valid outLen (fun k msg => F k (encode k.length msg)) := by
  let validTarget := fun n (word : List Bool) => word.length == inLen n
  have hTarget : PseudorandomFunctionOn validTarget outLen F := by
    refine ⟨hF.polyTime, fun key word h => hF.length_eq key word (beq_iff_eq.mp h), ?_⟩
    simpa only [validTarget, eval_prfRealGameOn_length_eq, eval_prfIdealGameOn_length_eq]
      using hF.secure
  exact hTarget.precompose_injective hvalid hencode (hF.outLen_polyTime hinLen)
    (fun n word h => beq_iff_eq.mpr (hwidth n word h)) hinjective

end Cslib.Crypto.PRF
