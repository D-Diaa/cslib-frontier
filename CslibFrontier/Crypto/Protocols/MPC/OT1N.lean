/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# 1-out-of-`N` Oblivious Transfer from 1-out-of-2 Oblivious Transfer

**Standalone concrete reduction** (relates to #1212; motivated by [BrassardCrepeauRobert1987],
not claiming a primary-source-checked internal theorem locator): implements 1-out-of-`N`
oblivious transfer (`ot1NFunctionality (k + 2) M`) over any finite additive abelian group `M`
from `k + 1` sequential invocations of 1-out-of-2 oblivious transfer (`otSpec M`, via
`seqBatchOTSchedule (k + 1) M`), `k` uniform sender masks, and zero extra communication rounds,
with exact zero-error semi-honest privacy against all four static coalitions `I : Finset (Fin 2)`
and unrestricted `ProbComp` simulators (no `IsPPTOn` witness).

At `N = 4` and `M = Bool`, `ot1NSpec 4 Bool`, `ot1NAnswer`, `ot1NWorld 4 Bool`, and
`ot1NFunctionality 4 Bool` are definitionally equal to `ot14Spec`, `ot14Answer`, `ot14World`, and
`ot14World ()` from `CslibFrontier.Crypto.Protocols.MPC.SharedMul`, giving a zero-cast plug-in
realization (`bcrOT14Protocol`, `bcrOT14Sim`, `perfectSemiHonestPrivate_bcrOT14`) using `3` calls
to `otSpec Bool`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ot1NSpec`, `Cslib.Crypto.Protocols.MPC.ot1NAnswer`,
  `Cslib.Crypto.Protocols.MPC.ot1NWorld`, `Cslib.Crypto.Protocols.MPC.ot1NFunctionality`
* `Cslib.Crypto.Protocols.MPC.BCRCoins`, `Cslib.Crypto.Protocols.MPC.bcrOT1NProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NSim`
* `Cslib.Crypto.Protocols.MPC.bcrOT14Protocol`, `Cslib.Crypto.Protocols.MPC.bcrOT14Sim`

## Main results

* `Cslib.Crypto.Protocols.MPC.evalWith_bcrOT1NProtocol`: exact execution characterization.
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_bcrOT1N`: exact zero-error semi-honest
  privacy for all four static coalitions `I : Finset (Fin 2)` (use `.semiHonestAdvantage_eq_zero`
  for distinguishing advantage, and `oracleRounds_seqBatchOTSchedule` for the round count `k + 1`).
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_bcrOT14`: zero-cast `ot14World ()`
  specialization.

## References

* [G. Brassard, C. Crépeau, and J.-M. Robert, *All-or-Nothing Disclosure of
  Secrets*][BrassardCrepeauRobert1987].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability

/-! ### General 1-out-of-`N` Oblivious Transfer Specification -/

/-- Two-party 1-out-of-`N` oblivious transfer oracle specification over message type `M`:
slot `0` (sender) submits an `N`-tuple `Fin N → M` and receives `Unit`; slot `1` (receiver)
submits an index `Fin N` and receives the selected message `M`. -/
@[expose, reducible] def ot1NSpec (N : ℕ) (M : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases (Fin N → M) (fun _ => Fin N)
  Answer _ := Fin.cases Unit (fun _ => M)

/-- Deterministic answer tuple for `ot1NSpec N M`: `()` to the sender (slot `0`) and
`q 0 (q 1)` to the receiver (slot `1`). -/
@[expose] def ot1NAnswer {N : ℕ} {M : Type}
    (q : (s : Fin 2) → (ot1NSpec N M).Query () s) (s : Fin 2) :
    (ot1NSpec N M).Answer () s :=
  Fin.cases () (fun _ => q 0 (q 1)) s

/-- Ideal memoryless oracle world for `ot1NSpec N M`. -/
@[expose] def ot1NWorld (N : ℕ) (M : Type) : MultiOracleWorld (ot1NSpec N M) :=
  fun _ q => pure (ot1NAnswer q)

/-- Ideal two-party 1-out-of-`N` oblivious transfer functionality over `M`. -/
@[expose] def ot1NFunctionality (N : ℕ) (M : Type) :
    Functionality 2 ((ot1NSpec N M).Query ()) ((ot1NSpec N M).Answer ()) :=
  Functionality.ofDeterministic ot1NAnswer

/-! ### Linear-Masking Reduction from 1-out-of-2 OT -/

/-- Private randomness types for `bcrOT1NProtocol k M`: the sender (party `0`) draws `k` uniform
masks `Fin k → M`, and the receiver (party `1`) uses no coins. -/
abbrev BCRCoins (k : ℕ) (M : Type) : Fin 2 → Type :=
  Fin.cases (Fin k → M) (fun _ => Unit)

private def bcrCoins {k : ℕ} {M : Type} (r : Fin k → M) (i : Fin 2) : BCRCoins k M i :=
  Fin.cases r (fun _ => ()) i

/-- Independent local coin samplers: party `0` samples `Fin k → M` uniformly, party `1` returns
`()`. -/
@[expose] noncomputable def bcrSampleCoins (k : ℕ) (M : Type) [Fintype M] [Nonempty M]
    (i : Fin 2) : ProbComp (BCRCoins k M i) :=
  Fin.cases (ProbComp.uniform (Fin k → M)) (fun _ => pure ()) i

/-- Cumulative sum of the first `j` sender masks: `∑_{u < j} r u`. -/
@[expose] def bcrPrefixMask {k : ℕ} {M : Type} [AddCommGroup M]
    (r : Fin k → M) (j : Fin (k + 1)) : M :=
  ∑ u : Fin k with u.val < j.val, r u

/-- Sender's pair of inputs to the `j`-th `otSpec M` call: for `j < k`,
`(m j + ∑_{u < j} r u, r j)`; for `j = k`, `(m k + ∑_{u < k} r u, m (k + 1) + ∑_{u < k} r u)`. -/
@[expose] def bcrSenderQuery {k : ℕ} {M : Type} [AddCommGroup M]
    (j : Fin (k + 1)) (m : Fin (k + 2) → M) (r : Fin k → M) : M × M :=
  (m j.castSucc + bcrPrefixMask r j,
    if h : j.val < k then r ⟨j.val, h⟩ else m ⟨k + 1, by omega⟩ + bcrPrefixMask r j)

/-- Receiver's choice bit in the `j`-th `otSpec M` call: `decide (j < idx)`. -/
@[expose] def bcrReceiverQuery {k : ℕ} (j : Fin (k + 1)) (idx : Fin (k + 2)) : Bool :=
  decide (j.val < idx.val)

/-- Combined per-party query for round `j : Fin (k + 1)`. -/
@[expose] def bcrQuery {k : ℕ} {M : Type} [AddCommGroup M]
    (j : Fin (k + 1)) (s : Fin 2) :
    (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s → OTIn M s :=
  Fin.cases
    (motive := fun s => (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s → OTIn M s)
    (fun st => bcrSenderQuery j st.1 st.2)
    (fun _ st => bcrReceiverQuery j st.1) s

/-- Receiver's output reconstruction: at `j* = min idx k`, subtract the sum of earlier OT answers
from `ans j*`. -/
@[expose] def bcrReceiverOutput {k : ℕ} {M : Type} [AddCommGroup M]
    (idx : Fin (k + 2)) (ans : Fin (k + 1) → M) : M :=
  let jStar : Fin (k + 1) := ⟨min idx.val k, by omega⟩
  ans jStar - ∑ u : Fin (k + 1) with u.val < jStar.val, ans u

/-- Combined per-party output extraction. -/
@[expose] def bcrOutput {k : ℕ} {M : Type} [AddCommGroup M] (s : Fin 2) :
    (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s →
      (Fin (k + 1) → OTOut M s) → (ot1NSpec (k + 2) M).Answer () s :=
  Fin.cases
    (motive := fun s => (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s →
      (Fin (k + 1) → OTOut M s) → (ot1NSpec (k + 2) M).Answer () s)
    (fun _ _ => ())
    (fun _ st ans => bcrReceiverOutput (M := M) st.1 ans) s

/-- Linear-masking protocol realizing `ot1NFunctionality (k + 2) M` over any finite additive
abelian group `M` from `k + 1` sequential invocations of `otSpec M` and zero extra messages. -/
@[expose] noncomputable def bcrOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    Protocol 2 (otSpec M) (seqBatchOTSchedule (k + 1) M)
      ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) where
  sampleCoins := bcrSampleCoins k M
  steps := seqOTSteps (k + 1) bcrQuery bcrOutput

/-! ### Exact Execution Characterization and Correctness -/

/-- The receiver's actual sequence of `k + 1` OT answers on inputs `(m, idx)` and masks `r`. -/
@[expose] def bcrReceiverRealAns {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) (j : Fin (k + 1)) : M :=
  if j.val < idx.val then
    if h : j.val < k then r ⟨j.val, h⟩ else m ⟨k + 1, by omega⟩ + bcrPrefixMask r j
  else
    m j.castSucc + bcrPrefixMask r j

private theorem otOutputs_bcrQuery_one {k : ℕ} {M : Type} [AddCommGroup M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i)
    (r : Fin k → M) (j : Fin (k + 1)) :
    otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1 =
      bcrReceiverRealAns (x 0) (x 1) r j := by
  change (if decide (j.val < (x 1).val) then (bcrSenderQuery j (x 0) r).2
    else (bcrSenderQuery j (x 0) r).1) = bcrReceiverRealAns (x 0) (x 1) r j
  by_cases hlt : j.val < (x 1).val <;> simp [bcrSenderQuery, bcrReceiverRealAns, hlt]

private theorem bcrReceiverRealAns_at_jStar {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverRealAns m idx r ⟨min idx.val k, by omega⟩ =
      m idx + bcrPrefixMask r ⟨min idx.val k, by omega⟩ := by
  by_cases hle : idx.val ≤ k
  · have hmin : min idx.val k = idx.val := min_eq_left hle
    simp [bcrReceiverRealAns, hmin]
  · have hidx_eq : idx.val = k + 1 := by omega
    have hidx : (⟨k + 1, by omega⟩ : Fin (k + 2)) = idx := by ext; dsimp; omega
    simp [bcrReceiverRealAns, hidx_eq, hidx]

private theorem bcrReceiverRealAns_of_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M)
    (j : Fin (k + 1)) (hj : j.val < min idx.val k) :
    bcrReceiverRealAns m idx r j = r ⟨j.val, by omega⟩ := by
  have h1 : j.val < idx.val := by omega
  have h2 : j.val < k := by omega
  simp [bcrReceiverRealAns, h1, h2]

private theorem bcrReceiverOutput_realAns {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverOutput idx (bcrReceiverRealAns m idx r) = m idx := by
  unfold bcrReceiverOutput
  dsimp only
  rw [bcrReceiverRealAns_at_jStar]
  have hsum : (∑ u : Fin (k + 1) with u.val < min idx.val k, bcrReceiverRealAns m idx r u) =
      bcrPrefixMask r ⟨min idx.val k, by omega⟩ := by
    unfold bcrPrefixMask
    refine Finset.sum_bij (fun u hu => ⟨u.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩) ?_ ?_ ?_ ?_
    · intro u hu
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hu
    · intro u₁ _ u₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v.val, by omega⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and], rfl⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact bcrReceiverRealAns_of_lt m idx r u hu
  rw [hsum, add_sub_cancel_right]

/-- Honest view of party `i` in `bcrOT1NProtocol k M` on inputs `x` and sender masks `r`. -/
@[expose] def bcrView (k : ℕ) (M : Type) [AddCommGroup M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i)
    (r : Fin k → M) (i : Fin 2) :
    PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) (seqBatchOTSchedule (k + 1) M) i :=
  Fin.cases
    (motive := fun i => PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
      (seqBatchOTSchedule (k + 1) M) i)
    ⟨x 0, r, seqOTReceived (k + 1) 0 (fun _ => ())⟩
    (fun | ⟨0, _⟩ => ⟨x 1, (), seqOTReceived (k + 1) 1
      (bcrReceiverRealAns (M := M) (x 0) (x 1) r)⟩) i

private theorem eval_pi_bcrSampleCoins (k : ℕ) (M : Type) [Fintype M] [Nonempty M] :
    ProbComp.eval (OracleComp.pi (bcrSampleCoins k M)) =
      (PMF.uniformOfFintype (Fin k → M)).map bcrCoins := by
  have : ∀ i : Fin 2, Fintype (BCRCoins k M i) := fun i =>
    Fin.cases (inferInstanceAs (Fintype (Fin k → M))) (fun _ => inferInstanceAs (Fintype Unit)) i
  ext c
  rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
  let r0 : Fin k → M := c 0
  have hc : c = bcrCoins r0 := by
    ext i
    fin_cases i <;> rfl
  rw [tsum_eq_single r0]
  · have h0 : ProbComp.eval (bcrSampleCoins k M 0) (c 0) =
        PMF.uniformOfFintype (Fin k → M) r0 :=
      congrFun (congrArg DFunLike.coe (ProbComp.eval_uniform (α := Fin k → M))) r0
    have h1 : ProbComp.eval (bcrSampleCoins k M 1) (c 1) = 1 :=
      PMF.pure_apply_self ()
    rw [h0, h1, mul_one]
    simp [hc]
  · intro r hr
    have hne : c ≠ bcrCoins r := fun h => hr (congrFun h 0).symm
    simp [hne]

/-- Exact characterization of `bcrOT1NProtocol k M` in `otWorld M`: sampling `r : Fin k → M`
uniformly determines both parties' views (`bcrView k M x r`) and yields `ot1NAnswer x`. -/
theorem evalWith_bcrOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i) :
    (bcrOT1NProtocol k M).evalWith (otWorld M) x =
      (PMF.uniformOfFintype (Fin k → M)).map fun r => (bcrView k M x r, ot1NAnswer x) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (bcrSampleCoins k M))).bind _ = _
  rw [eval_pi_bcrSampleCoins, PMF.bind_map, PMF.map]
  congr 1
  funext r
  dsimp only [Function.comp_def, bcrOT1NProtocol]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  have hview : (fun i =>
      (⟨x i, bcrCoins r i,
        seqOTReceived (k + 1) i fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) i⟩ :
        PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
          (seqBatchOTSchedule (k + 1) M) i)) =
      bcrView k M x r := by
    funext i
    fin_cases i
    · rfl
    · simp only [bcrView, bcrCoins]
      congr 1
      exact congrArg (seqOTReceived (k + 1) 1) (funext (otOutputs_bcrQuery_one x r))
  refine Prod.ext hview ?_
  funext i
  dsimp only [Protocol.outputOfView]
  rw [outputAt_seqOTSteps]
  fin_cases i
  · rfl
  · change bcrReceiverOutput (M := M) (x 1)
        (fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1) = x 0 (x 1)
    rw [show (fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1) =
        bcrReceiverRealAns (x 0) (x 1) r from funext (otOutputs_bcrQuery_one x r)]
    exact bcrReceiverOutput_realAns (x 0) (x 1) r

/-! ### Closed-Form Lower-Unitriangular Affine Bijection on Sender Masks -/

private def bcrMaskForward {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) (t : Fin k) : M :=
  if t.val < min idx.val k then
    r t
  else
    m ⟨t.val + 1, by omega⟩ + ∑ u : Fin k with u.val ≤ t.val, r u

private def bcrMaskInv {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (z : Fin k → M) (t : Fin k) : M :=
  let jStar := min idx.val k
  if t.val < jStar then
    z t
  else if t.val = jStar then
    z t - m ⟨t.val + 1, by omega⟩ - ∑ u : Fin k with u.val < jStar, z u
  else
    (z t - m ⟨t.val + 1, by omega⟩) - (z ⟨t.val - 1, by omega⟩ - m ⟨t.val, by omega⟩)

private theorem sum_le_eq_add_sum_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (f : Fin k → M) (t : Fin k) :
    (∑ u : Fin k with u.val ≤ t.val, f u) = f t + ∑ u : Fin k with u.val < t.val, f u := by
  have hfilter : (Finset.univ.filter fun u : Fin k => u.val ≤ t.val) =
      insert t (Finset.univ.filter fun u : Fin k => u.val < t.val) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  simp

private theorem sum_le_sub_one_eq_sum_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (f : Fin k → M) (t : Fin k) (ht : 0 < t.val) :
    (∑ u : Fin k with u.val ≤ t.val - 1, f u) = ∑ u : Fin k with u.val < t.val, f u := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem bcrMaskInv_leftInverse {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) :
    Function.LeftInverse (bcrMaskInv m idx) (bcrMaskForward m idx) := by
  intro r
  funext t
  unfold bcrMaskInv
  dsimp only
  split_ifs with hlt heq
  · simp [bcrMaskForward, hlt]
  · have hsum : (∑ u : Fin k with u.val < min idx.val k, bcrMaskForward m idx r u) =
        ∑ u : Fin k with u.val < t.val, r u := by
      rw [← heq]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu' : u.val < min idx.val k := by omega
      simp [bcrMaskForward, hu']
    have hnot : ¬ t.val < min idx.val k := by omega
    rw [hsum]
    simp only [bcrMaskForward, hnot, ↓reduceIte, add_sub_cancel_left]
    rw [sum_le_eq_add_sum_lt, add_sub_cancel_right]
  · have hnot1 : ¬ t.val < min idx.val k := by omega
    have hnot2 : ¬ (t.val - 1) < min idx.val k := by omega
    have hprev : (⟨(t.val - 1) + 1, by omega⟩ : Fin (k + 2)) = ⟨t.val, by omega⟩ := by
      ext; dsimp; omega
    simp only [bcrMaskForward, hnot1, hnot2, ↓reduceIte, hprev, add_sub_cancel_left]
    rw [sum_le_eq_add_sum_lt, sum_le_sub_one_eq_sum_lt r t (by omega), add_sub_cancel_right]

private theorem sum_bcrMaskInv_le {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (z : Fin k → M) :
    ∀ n : ℕ, (hn1 : min idx.val k ≤ n) → (hn2 : n < k) →
      (∑ u : Fin k with u.val ≤ n, bcrMaskInv m idx z u) =
        z ⟨n, hn2⟩ - m ⟨n + 1, by omega⟩ := by
  intro n
  induction n with
  | zero =>
    intro hn1 hn2
    have hj0 : min idx.val k = 0 := by omega
    have hsum : (∑ u : Fin k with u.val ≤ 0, bcrMaskInv m idx z u) =
        bcrMaskInv m idx z ⟨0, hn2⟩ := by
      rw [sum_le_eq_add_sum_lt (t := ⟨0, hn2⟩)]
      simp
    rw [hsum]
    simp [bcrMaskInv, hj0]
  | succ n ih =>
    intro hn1 hn2
    by_cases hbase : n + 1 = min idx.val k
    · rw [sum_le_eq_add_sum_lt (t := ⟨n + 1, hn2⟩)]
      have hlt_sum : (∑ u : Fin k with u.val < n + 1, bcrMaskInv m idx z u) =
          ∑ u : Fin k with u.val < min idx.val k, z u := by
        rw [← hbase]
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hu' : u.val < min idx.val k := by omega
        simp [bcrMaskInv, hu']
      rw [hlt_sum]
      simp only [bcrMaskInv, hbase, lt_self_iff_false, ↓reduceIte]
      abel
    · have hstep := ih (by omega) (by omega)
      rw [sum_le_eq_add_sum_lt (t := ⟨n + 1, hn2⟩)]
      have hlt_eq : (∑ u : Fin k with u.val < n + 1, bcrMaskInv m idx z u) =
          ∑ u : Fin k with u.val ≤ n, bcrMaskInv m idx z u := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hlt_eq, hstep]
      have hnot1 : ¬ (n + 1 < min idx.val k) := by omega
      simp only [bcrMaskInv, hnot1, hbase, ↓reduceIte, Nat.add_sub_cancel]
      abel

private theorem bcrMaskInv_rightInverse {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) :
    Function.RightInverse (bcrMaskInv m idx) (bcrMaskForward m idx) := by
  intro z
  funext t
  unfold bcrMaskForward
  split_ifs with hlt
  · simp [bcrMaskInv, hlt]
  · rw [sum_bcrMaskInv_le m idx z t.val (by omega) t.isLt]
    simp

private def bcrMaskEquiv {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) : (Fin k → M) ≃ (Fin k → M) where
  toFun := bcrMaskForward m idx
  invFun := bcrMaskInv m idx
  left_inv := bcrMaskInv_leftInverse m idx
  right_inv := bcrMaskInv_rightInverse m idx

/-! ### All-Coalition Simulator and Perfect Semi-Honest Privacy -/

/-- Simulated receiver OT answers built solely from receiver input `idx`, ideal output `y`, and
`k` uniform group elements `z : Fin k → M`. -/
@[expose] def bcrReceiverSimAns {k : ℕ} {M : Type} [AddCommGroup M]
    (idx : Fin (k + 2)) (y : M) (z : Fin k → M) (j : Fin (k + 1)) : M :=
  if hlt : j.val < min idx.val k then
    z ⟨j.val, by omega⟩
  else if heq : j.val = min idx.val k then
    y + ∑ u : Fin k with u.val < min idx.val k, z u
  else
    z ⟨j.val - 1, by omega⟩

private theorem bcrReceiverSimAns_bcrMaskForward {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverSimAns idx (m idx) (bcrMaskForward m idx r) =
      bcrReceiverRealAns m idx r := by
  funext j
  unfold bcrReceiverSimAns
  split_ifs with hlt heq
  · rw [bcrReceiverRealAns_of_lt m idx r j hlt]
    simp [bcrMaskForward, hlt]
  · rw [show j = ⟨min idx.val k, by omega⟩ from Fin.ext heq, bcrReceiverRealAns_at_jStar]
    unfold bcrPrefixMask
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [bcrMaskForward, hu]
  · have hnot_idx : ¬ j.val < idx.val := by omega
    have hnot_prev : ¬ (j.val - 1) < min idx.val k := by omega
    have hidx_eq : (⟨(j.val - 1) + 1, by omega⟩ : Fin (k + 2)) = j.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    simp only [bcrMaskForward, hnot_prev, ↓reduceIte, hidx_eq, bcrReceiverRealAns, hnot_idx]
    unfold bcrPrefixMask
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Sender-only view constructed from sender input `m` and masks `r`. -/
@[expose] def bcrSenderView (k : ℕ) (M : Type)
    (m : Fin (k + 2) → M) (r : Fin k → M) :
    PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) (seqBatchOTSchedule (k + 1) M) 0 :=
  ⟨m, r, seqOTReceived (k + 1) 0 (fun _ => ())⟩

/-- Simulated receiver-only view constructed from receiver input `idx`, ideal output `y`, and
uniform vector `z : Fin k → M`. -/
@[expose] def bcrReceiverSimView (k : ℕ) (M : Type) [AddCommGroup M]
    (idx : Fin (k + 2)) (y : M) (z : Fin k → M) :
    PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) (seqBatchOTSchedule (k + 1) M) 1 :=
  ⟨idx, (), seqOTReceived (k + 1) 1 (bcrReceiverSimAns (M := M) idx y z)⟩

/-- All-coalition simulator for `bcrOT1NProtocol k M` covering every static `I : Finset (Fin 2)`. -/
@[expose] noncomputable def bcrOT1NSim (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule (k + 1) M)
      ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.uniform (Fin k → M)
        return fun i => bcrView k M (Fin.cases (xI ⟨0, h0⟩) (fun _ => xI ⟨1, h1⟩)) r i.val
      else do
        let r ← ProbComp.uniform (Fin k → M)
        return fun ⟨i, hi⟩ =>
          have h : i = 0 := by
            fin_cases i
            · rfl
            · exact absurd hi h1
          h ▸ bcrSenderView k M (xI ⟨0, h0⟩) r
    else if h1 : (1 : Fin 2) ∈ I then do
      let z ← ProbComp.uniform (Fin k → M)
      return fun ⟨i, hi⟩ =>
        have h : i = 1 := by
          fin_cases i
          · exact absurd hi h0
          · rfl
        h ▸ bcrReceiverSimView k M (xI ⟨1, h1⟩) (yI ⟨1, h1⟩) z
    else
      pure fun ⟨i, hi⟩ => False.elim (by
        fin_cases i
        · exact h0 hi
        · exact h1 hi)

/-- Perfect semi-honest privacy of `bcrOT1NProtocol k M` realizing `ot1NFunctionality (k + 2) M`
in `otWorld M` against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_bcrOT1N (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    PerfectSemiHonestPrivate (bcrOT1NProtocol k M) (otWorld M)
      (ot1NFunctionality (k + 2) M) (bcrOT1NSim k M) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    rw [evalWith_bcrOT1NProtocol, PMF.map_comp]
    unfold bcrOT1NSim
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [h0, h1, ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      congr 1
    · simp only [h0, h1, ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      refine congrArg _ (funext fun r => congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_))
      fin_cases i
      · rfl
      · exact absurd hi h1
    · simp only [h0, h1, ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      relabel_uniform (bcrMaskEquiv (x 0) (x 1)).symm with r
      refine congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact absurd hi h0
      · exact congrArg
          (fun ans => (⟨x 1, (), seqOTReceived (k + 1) 1 ans⟩ :
            PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
              (seqBatchOTSchedule (k + 1) M) 1))
          (by
            have h := bcrReceiverSimAns_bcrMaskForward (x 0) (x 1) (bcrMaskInv (x 0) (x 1) r)
            rw [bcrMaskInv_rightInverse (x 0) (x 1) r] at h
            exact h)
    · simp only [h0, h1, ↓reduceDIte, ProbComp.eval_pure]
      refine (PMF.map_const (PMF.uniformOfFintype (Fin k → M)) _).symm.trans ?_
      refine congrArg (fun f => PMF.map f _) (funext fun _ => funext fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact absurd hi h0
      · exact absurd hi h1
  · intro x r hr
    rw [evalWith_bcrOT1NProtocol] at hr
    rcases (PMF.mem_support_map_iff _ _ _).mp hr with ⟨_, _, hEq⟩
    exact (congrArg Prod.snd hEq).symm

/-! ### Zero-Cast Specialization to `ot14Spec` / `ot14World` -/

/-- Zero-cast BCR protocol realizing `ot14Spec` / `ot14World ()` using `3` sequential calls to
`otSpec Bool` and `2` uniform sender mask bits. -/
@[expose] noncomputable def bcrOT14Protocol :
    Protocol 2 (otSpec Bool) (seqBatchOTSchedule 3 Bool)
      (ot14Spec.Query ()) (BCRCoins 2 Bool) (ot14Spec.Answer ()) :=
  bcrOT1NProtocol 2 Bool

/-- All-coalition simulator for `bcrOT14Protocol`. -/
@[expose] noncomputable def bcrOT14Sim (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 3 Bool)
      (ot14Spec.Query ()) (BCRCoins 2 Bool) (ot14Spec.Answer ()) I :=
  bcrOT1NSim 2 Bool I

/-- Zero-cast perfect semi-honest privacy of `bcrOT14Protocol` for `ot14World ()` in the
`otWorld Bool` hybrid model. -/
theorem perfectSemiHonestPrivate_bcrOT14 :
    PerfectSemiHonestPrivate bcrOT14Protocol (otWorld Bool) (ot14World ()) bcrOT14Sim :=
  perfectSemiHonestPrivate_bcrOT1N 2 Bool

end Cslib.Crypto.Protocols.MPC
