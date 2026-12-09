/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PPT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Partitioned Batch Single-Server cPIR: Interface & Parallel Privacy

Generic `P`-color partitioned batch single-server computational Private Information Retrieval
(cPIR) (relates to #12909). A flat database `K → β` is partitioned into `P` disjoint color tables
`colorFiber color c := {x : K // color x = c}` and queried in parallel via independent
`SingleServerCPIR` instances (`OracleComp.pi`), yielding:

* Exact zero-error (and additive `∑ c, δ c n` statistical) batch retrieval with zero placement
  failures.
* Exact 1× total database scan (`∑ c, |colorFiber color c| = |K|`) and additive communication.
* Concrete `P`-fold parallel hybrid privacy (`≤ ∑ c, Adv_c` and `≤ P * ε`) and asymptotic uniform
  strict-PPT privacy of prefix-free framed batch queries (`encList encBits`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.encodeWordVec`,
  `Cslib.Crypto.Protocols.PIR.Computational.decodeWordVec`: framed wire serialization and
  totalized decoding between `Fin P → List Bool` and `List Bool` via `encList encBits`.
* `Cslib.Crypto.Protocols.PIR.Computational.PartitionedDB`,
  `Cslib.Crypto.Protocols.PIR.Computational.PartitionedDB.toBatchFn`: `P`-color partitioned
  database type and its lifting to a separable batch-indexed function.
* `Cslib.Crypto.Protocols.PIR.Computational.PartitionedCPIR`: bundle of `P` independent
  single-server cPIR protocols, one per color.
* `Cslib.Crypto.Protocols.PIR.Computational.batchQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchReconstruct`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchRun`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchServerQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchServerQueryWord`: independent parallel batch
  algorithms built on `OracleComp.pi`.
* `Cslib.Crypto.Protocols.PIR.Computational.PartitionedCPIR.toSingleServerCPIR`: wraps a
  `PartitionedCPIR` into `SingleServerCPIR` via `encList encBits` framing.
* `Cslib.Crypto.Protocols.PIR.Computational.colorFiber`,
  `Cslib.Crypto.Protocols.PIR.Computational.partitionDB`: flat-database partition along
  `color : K → Fin P`.
* `Cslib.Crypto.Protocols.PIR.Computational.hybridQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.slotDistinguisher`: intermediate hybrid query tuple
  and single-slot reduction for `P`-fold parallel composition.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrectOn_toSingleServerCPIR`: exact zero-error
  batch retrieval.
* `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrectOn_toSingleServerCPIR`: statistical batch
  correctness with additive error `∑ c, δ c n`.
* `Cslib.Crypto.Protocols.PIR.Computational.partitionedDB_oneScan_work_eq`: exact 1× total
  database scan `∑ c, |colorFiber color c| = |K|`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_toSingleServerCPIR`: additive raw and
  framed wire communication bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.partitionedCPIR_parallel_advantage_le_sum`,
  `Cslib.Crypto.Protocols.PIR.Computational.partitionedCPIR_parallel_advantage_le_mul`: concrete
  `P`-fold parallel hybrid bounds (`≤ ∑ c, Adv_c` and `≤ P * ε`).
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_batchServerQueryWord`: uniform strict-PPT
  sampling of framed parallel queries.
* `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_toSingleServerCPIR`: asymptotic uniform
  strict-PPT privacy of framed parallel batch queries.

## Scope and modeling boundaries

* **Separable databases in `toSingleServerCPIR`**: `PartitionedCPIR` answers each color `c` using
  only its per-color database `D c : ι c → β`. To match `SingleServerCPIR`, `toSingleServerCPIR`
  extracts a `PartitionedDB` by fixing an arbitrary default tuple on off-diagonal coordinates (and
  returns `[]` if the index product is empty). Exact correctness (`isCorrectOn_toSingleServerCPIR`)
  holds on all lifted databases `D.toBatchFn`, while `IsCompPrivate` and `HasCommBound` hold
  unconditionally.
* **Fixed partition count `P`**: The number of colors `P : ℕ` is fixed outside the security
  parameter `n : ℕ`, matching `SingleServerCPIR`. The concrete hybrid bounds hold for all `P`, and
  the asymptotic PPT theorems apply for every fixed `P` via finite summation of negligible bounds.
  Two-hop adaptive sequential composition and concrete LWE/SimplePIR instantiations follow in a
  subsequent module (#12909).

## References

This module is an **original** partitioned batch-cPIR formalization built atop
`CslibFrontier.Crypto.Protocols.PIR.Computational.Basic`, extending the single-server cPIR
framework of [KushilevitzOstrovsky1997].

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Framed Vector Encoding Helpers -/

/-- Encode a fixed-length vector of bit strings `ws : Fin P → List Bool` by prefix-free framing
via `encList encBits (List.ofFn ws)`. -/
@[expose] def encodeWordVec {P : ℕ} (ws : Fin P → List Bool) : List Bool :=
  encList encBits (List.ofFn ws)

/-- Decode a fixed-length vector of `P` bit strings from a framed word by repeatedly applying
`undelimit` and `dropDelimited`. Totalized by returning `[]` on truncated or malformed inputs. -/
@[expose] def decodeWordVec : (P : ℕ) → List Bool → (Fin P → List Bool)
  | 0, _ => Fin.elim0
  | P + 1, w => Fin.cons (undelimit w) (decodeWordVec P (dropDelimited w))

/-- Exact round-trip decoding for `encodeWordVec`. -/
@[simp] theorem decodeWordVec_encodeWordVec {P : ℕ} (ws : Fin P → List Bool) :
    decodeWordVec P (encodeWordVec ws) = ws := by
  induction P with
  | zero =>
    funext c
    exact c.elim0
  | succ P ih =>
    simp only [encodeWordVec, List.ofFn_succ, encList_cons, encBits_apply, decodeWordVec,
      undelimit_delimit_append, dropDelimited_delimit_append]
    have htail : decodeWordVec P (encList encBits (List.ofFn fun i : Fin P => ws i.succ)) =
        fun i : Fin P => ws i.succ := ih (fun i => ws i.succ)
    rw [htail]
    exact Fin.cons_self_tail ws

/-- Exact bit length of `encodeWordVec ws`: each coordinate `ws c` contributes `2 * |ws c| + 1`
bits under `Turing.MultiTapeTM.delimit`. -/
theorem length_encodeWordVec {P : ℕ} (ws : Fin P → List Bool) :
    (encodeWordVec ws).length = ∑ c : Fin P, (2 * (ws c).length + 1) := by
  induction P with
  | zero => simp [encodeWordVec]
  | succ P ih =>
    simp only [encodeWordVec, List.ofFn_succ, encList_cons, encBits_apply, List.length_append,
      length_delimit, Fin.sum_univ_succ]
    congr 1
    exact ih (fun i => ws i.succ)

/-! ### `PartitionedCPIR` Interface and Exact 1-Scan DB Work -/

/-- A `P`-color partitioned database storing an independent table `ι c → β` for each color
`c : Fin P`. -/
abbrev PartitionedDB (P : ℕ) (ι : Fin P → Type) (β : Type := Bool) : Type :=
  (c : Fin P) → (ι c → β)

/-- Lift a partitioned database `D : PartitionedDB P ι β` to a separable batch-lookup function
mapping a batch index tuple `idx` to the retrieved tuple `fun c => D c (idx c)`. -/
@[expose] def PartitionedDB.toBatchFn {P : ℕ} {ι : Fin P → Type} {β : Type}
    (D : PartitionedDB P ι β) : ((c : Fin P) → ι c) → (Fin P → β) :=
  fun idx c => D c (idx c)

/-- A partitioned batch single-server cPIR scheme across `P` colors, bundling one
`SingleServerCPIR` instance per color `c : Fin P`. -/
structure PartitionedCPIR (P : ℕ) (ι : Fin P → Type) (β : Type := Bool) where
  /-- Per-color single-server cPIR protocol. -/
  proto : (c : Fin P) → SingleServerCPIR (ι c) β

section Layer1

variable {P : ℕ} {ι : Fin P → Type} {β : Type}

/-- Independent parallel batch query generation: samples `(proto c).query n (idx c)`
independently across all colors `c : Fin P` via `OracleComp.pi`. -/
@[expose] def batchQuery (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c) :
    ProbComp (((c : Fin P) → List Bool) × ((c : Fin P) → List Bool)) :=
  (fun r => (fun c => (r c).1, fun c => (r c).2)) <$>
    OracleComp.pi fun c => (S.proto c).query n (idx c)

/-- Independent parallel batch server answer: runs `(proto c).answer n (D c) (qs c)` on each
color table `D c`. -/
@[expose] def batchAnswer (S : PartitionedCPIR P ι β) (n : ℕ) (D : PartitionedDB P ι β)
    (qs : (c : Fin P) → List Bool) : (c : Fin P) → List Bool :=
  fun c => (S.proto c).answer n (D c) (qs c)

/-- Independent parallel batch client reconstruction: runs `(proto c).reconstruct` at each color
`c : Fin P`. -/
@[expose] def batchReconstruct (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c)
    (st ans : (c : Fin P) → List Bool) : (c : Fin P) → β :=
  fun c => (S.proto c).reconstruct n (idx c) (st c) (ans c)

/-- End-to-end one-round execution of a `PartitionedCPIR` scheme. -/
@[expose] def batchRun (S : PartitionedCPIR P ι β) (n : ℕ) (D : PartitionedDB P ι β)
    (idx : (c : Fin P) → ι c) : ProbComp ((c : Fin P) → β) := do
  let stq ← batchQuery S n idx
  return batchReconstruct S n idx stq.1 (batchAnswer S n D stq.2)

/-- Tuple of server queries emitted by `batchQuery`. -/
@[expose] def batchServerQuery (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c) :
    ProbComp ((c : Fin P) → List Bool) :=
  Prod.snd <$> batchQuery S n idx

/-- Prefix-free wire-encoded batch server query `encList encBits (List.ofFn qs)`. -/
@[expose] def batchServerQueryWord (S : PartitionedCPIR P ι β) (n : ℕ)
    (idx : (c : Fin P) → ι c) : ProbComp (List Bool) :=
  (fun qs => encList encBits (List.ofFn qs)) <$> batchServerQuery S n idx

/-- Evaluating `batchServerQuery` agrees with independent `OracleComp.pi` sampling of per-color
`serverQuery` programs. -/
theorem eval_batchServerQuery (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c) :
    ProbComp.eval (batchServerQuery S n idx) =
      ProbComp.eval (OracleComp.pi fun c => (S.proto c).serverQuery n (idx c)) := by
  simp only [batchServerQuery, batchQuery, Functor.map_map, ProbComp.eval_map]
  have hsq : (fun c => (S.proto c).serverQuery n (idx c)) =
      fun c => Prod.snd <$> (S.proto c).query n (idx c) :=
    funext fun c => SingleServerCPIR.serverQuery_eq _ _ _
  rw [hsq]
  exact (ProbComp.eval_pi_map (fun c => (S.proto c).query n (idx c)) (fun _ => Prod.snd)).symm

/-- Evaluating `batchRun` agrees with independent `OracleComp.pi` execution of per-color `run`
programs. -/
theorem eval_batchRun (S : PartitionedCPIR P ι β) (n : ℕ) (D : PartitionedDB P ι β)
    (idx : (c : Fin P) → ι c) :
    ProbComp.eval (batchRun S n D idx) =
      ProbComp.eval (OracleComp.pi fun c => (S.proto c).run n (D c) (idx c)) := by
  have hrun : ∀ c, (S.proto c).run n (D c) (idx c) =
      (fun rq : List Bool × List Bool =>
        (S.proto c).reconstruct n (idx c) rq.1 ((S.proto c).answer n (D c) rq.2)) <$>
        (S.proto c).query n (idx c) := by
    intro c
    rw [SingleServerCPIR.run_eq, bind_pure_comp]
  simp only [hrun, ProbComp.eval_pi_map, batchRun, batchQuery, bind_pure_comp, Functor.map_map,
    ProbComp.eval_map]
  rfl

/-- Support characterization for `batchQuery`. -/
theorem mem_support_batchQuery_iff (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c)
    (st qs : (c : Fin P) → List Bool) :
    (st, qs) ∈ (ProbComp.eval (batchQuery S n idx)).support ↔
      ∀ c, (st c, qs c) ∈ (ProbComp.eval ((S.proto c).query n (idx c))).support := by
  simp only [batchQuery, ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.mem_support_pi_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, rfl, rfl⟩ c
    exact hr c
  · intro h
    exact ⟨fun c => (st c, qs c), h, rfl, rfl⟩

open Classical in
/-- Wrap a `PartitionedCPIR` into a `SingleServerCPIR` using prefix-free `encList encBits` framing
for client state, queries, and answers. On a database `F : ((c : Fin P) → ι c) → (Fin P → β)`,
`answer` extracts a separable `PartitionedDB` by fixing an arbitrary default index tuple on
off-diagonal coordinates (and returns `[]` if `(c : Fin P) → ι c` is empty). On every lifted
database `D.toBatchFn`, this recovers `batchAnswer S n D` identically. -/
@[expose] noncomputable def PartitionedCPIR.toSingleServerCPIR (S : PartitionedCPIR P ι β) :
    SingleServerCPIR ((c : Fin P) → ι c) (Fin P → β) where
  query n idx :=
    (fun p => (encodeWordVec p.1, encodeWordVec p.2)) <$> batchQuery S n idx
  answer n F qWord :=
    if h : Nonempty ((c : Fin P) → ι c) then
      let dflt := Classical.choice h
      let D : PartitionedDB P ι β := fun c x => F (Function.update dflt c x) c
      encodeWordVec (batchAnswer S n D (decodeWordVec P qWord))
    else
      []
  reconstruct n idx stWord ansWord :=
    batchReconstruct S n idx (decodeWordVec P stWord) (decodeWordVec P ansWord)

/-- The server query marginal of `S.toSingleServerCPIR` is `batchServerQueryWord S`. -/
theorem eval_serverQuery_toSingleServerCPIR (S : PartitionedCPIR P ι β) (n : ℕ)
    (idx : (c : Fin P) → ι c) :
    ProbComp.eval (S.toSingleServerCPIR.serverQuery n idx) =
      ProbComp.eval (batchServerQueryWord S n idx) := by
  rw [SingleServerCPIR.serverQuery_eq]
  simp only [PartitionedCPIR.toSingleServerCPIR, batchServerQueryWord, batchServerQuery,
    encodeWordVec, Functor.map_map]

/-- Executing `S.toSingleServerCPIR` on a lifted partitioned database `D.toBatchFn` has the exact
same output distribution as `batchRun S n D idx`. -/
theorem eval_run_toSingleServerCPIR (S : PartitionedCPIR P ι β) (n : ℕ)
    (D : PartitionedDB P ι β) (idx : (c : Fin P) → ι c) :
    ProbComp.eval (S.toSingleServerCPIR.run n D.toBatchFn idx) =
      ProbComp.eval (batchRun S n D idx) := by
  have hne : Nonempty ((c : Fin P) → ι c) := ⟨idx⟩
  rw [SingleServerCPIR.run_eq]
  simp only [PartitionedCPIR.toSingleServerCPIR, hne, ↓reduceDIte, batchRun, pmf_norm]
  congr 1 with stq
  have hdb : (fun (c : Fin P) (x : ι c) =>
      D.toBatchFn (Function.update (Classical.choice hne) c x) c) = D := by
    funext c x
    simp [PartitionedDB.toBatchFn]
  simp only [decodeWordVec_encodeWordVec, hdb]

/-- Fiber of flat database keys assigned color `c : Fin P`. -/
abbrev colorFiber {K : Type} (color : K → Fin P) (c : Fin P) : Type :=
  {x : K // color x = c}

/-- Partition a flat database `D : K → β` across `P` color tables along `color : K → Fin P`. -/
@[expose] def partitionDB {K : Type} (color : K → Fin P) (D : K → β) :
    PartitionedDB P (colorFiber color) β :=
  fun _ x => D x.val

/-- Exact zero-error batch correctness: if every per-color protocol is perfectly correct,
`batchRun` deterministically outputs `fun c => D c (idx c)` with zero placement or retrieval
failures. -/
theorem isCorrect_partitionedCPIR (S : PartitionedCPIR P ι β)
    (h : ∀ c, (S.proto c).IsCorrect) :
    ∀ n D idx, ProbComp.eval (batchRun S n D idx) = PMF.pure (fun c => D c (idx c)) := by
  intro n D idx
  rw [eval_batchRun]
  have hcongr : ProbComp.eval (OracleComp.pi fun c => (S.proto c).run n (D c) (idx c)) =
      ProbComp.eval (OracleComp.pi fun c => (pure (D c (idx c)) : ProbComp β)) :=
    ProbComp.eval_pi_congr fun c => by rw [h c n (D c) (idx c), ProbComp.eval_pure]
  rw [hcongr, ProbComp.eval_pi_pure]

/-- `S.toSingleServerCPIR` is perfectly correct on every lifted partitioned database `D.toBatchFn`
whenever every per-color protocol is perfectly correct. -/
theorem isCorrectOn_toSingleServerCPIR (S : PartitionedCPIR P ι β)
    (h : ∀ c, (S.proto c).IsCorrect) (D : PartitionedDB P ι β) :
    S.toSingleServerCPIR.IsCorrectOn D.toBatchFn := fun n idx => by
  rw [eval_run_toSingleServerCPIR, isCorrect_partitionedCPIR S h n D idx]
  rfl

private theorem closeTo_eval_pi :
    ∀ {m : ℕ} {α : Fin m → Type} {p q : (c : Fin m) → ProbComp (α c)} {δ : Fin m → ℝ≥0∞},
      (∀ c, CloseTo (ProbComp.eval (p c)) (ProbComp.eval (q c)) (δ c)) →
      CloseTo (ProbComp.eval (OracleComp.pi p)) (ProbComp.eval (OracleComp.pi q)) (∑ c, δ c)
  | 0, _, _, _, _, _ => by
    simp only [OracleComp.pi_zero, ProbComp.eval_pure, Finset.univ_eq_empty, Finset.sum_empty]
    exact CloseTo.refl _
  | _ + 1, _, _, _, _, h => by
    simp only [OracleComp.pi_succ, ProbComp.eval_bind, ProbComp.eval_map, Fin.sum_univ_succ]
    exact (h 0).bind fun a _ => (closeTo_eval_pi fun c => h c.succ).map (Fin.cons a)

/-- Statistical batch correctness: if each per-color protocol has retrieval error at most `δ c n`,
the joint batch output is within statistical distance `∑ c, δ c n` of
`PMF.pure (fun c => D c (idx c))`. -/
theorem isStatCorrect_partitionedCPIR (S : PartitionedCPIR P ι β) {δ : Fin P → ℕ → ℝ≥0}
    (h : ∀ c, (S.proto c).IsStatCorrect (δ c)) :
    ∀ n D idx,
      CloseTo (ProbComp.eval (batchRun S n D idx)) (PMF.pure (fun c => D c (idx c)))
        ((∑ c : Fin P, δ c n : ℝ≥0) : ℝ≥0∞) := by
  intro n D idx
  rw [eval_batchRun, ← ProbComp.eval_pi_pure (fun c => D c (idx c))]
  have hsum : ((∑ c : Fin P, δ c n : ℝ≥0) : ℝ≥0∞) = ∑ c : Fin P, (δ c n : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hsum]
  exact closeTo_eval_pi fun c => by simpa only [ProbComp.eval_pure] using h c n (D c) (idx c)

/-- `S.toSingleServerCPIR` is statistically correct with error `∑ c, δ c n` on every lifted
partitioned database `D.toBatchFn`. -/
theorem isStatCorrectOn_toSingleServerCPIR (S : PartitionedCPIR P ι β) {δ : Fin P → ℕ → ℝ≥0}
    (h : ∀ c, (S.proto c).IsStatCorrect (δ c)) (D : PartitionedDB P ι β) :
    S.toSingleServerCPIR.IsStatCorrectOn D.toBatchFn (fun n => ∑ c : Fin P, δ c n) :=
  fun n idx => by
    rw [eval_run_toSingleServerCPIR]
    exact isStatCorrect_partitionedCPIR S h n D idx

/-- Exact 1-scan total database work: partitioning a finite key space `K` along any coloring
`color : K → Fin P` gives per-color fiber sizes summing to `Fintype.card K` (1× total scan,
zero replication overhead). -/
theorem partitionedDB_oneScan_work_eq {K : Type} [Fintype K] (color : K → Fin P) :
    ∑ c : Fin P, Fintype.card (colorFiber color c) = Fintype.card K := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv color)

/-- Additive batch communication bound: the sum of unframed query and answer bit lengths across
all `P` colors is at most `∑ c, B c n`. -/
theorem hasCommBound_partitionedCPIR (S : PartitionedCPIR P ι β) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) (n : ℕ) (D : PartitionedDB P ι β)
    (idx : (c : Fin P) → ι c) (st qs : (c : Fin P) → List Bool)
    (hsupp : (st, qs) ∈ (ProbComp.eval (batchQuery S n idx)).support) :
    ∑ c : Fin P, ((qs c).length + (batchAnswer S n D qs c).length) ≤ ∑ c : Fin P, B c n := by
  rw [mem_support_batchQuery_iff] at hsupp
  exact Finset.sum_le_sum fun c _ => hB c n (D c) (idx c) (st c) (qs c) (hsupp c)

/-- Framed worst-case communication bound for `S.toSingleServerCPIR` (holding on all databases `F`,
not only separable ones). -/
theorem hasCommBound_toSingleServerCPIR (S : PartitionedCPIR P ι β) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) :
    S.toSingleServerCPIR.HasCommBound (fun n => ∑ c : Fin P, (2 * B c n + 2)) := by
  intro n F idx stWord qWord hsupp
  have hne : Nonempty ((c : Fin P) → ι c) := ⟨idx⟩
  simp only [PartitionedCPIR.toSingleServerCPIR, ProbComp.eval_map, PMF.mem_support_map_iff,
    Prod.mk.injEq] at hsupp
  obtain ⟨⟨st, qs⟩, hstq, rfl, rfl⟩ := hsupp
  simp only [PartitionedCPIR.toSingleServerCPIR, hne, ↓reduceDIte, decodeWordVec_encodeWordVec,
    length_encodeWordVec, ← Finset.sum_add_distrib]
  let D : PartitionedDB P ι β := fun c x => F (Function.update (Classical.choice hne) c x) c
  rw [mem_support_batchQuery_iff] at hstq
  refine Finset.sum_le_sum fun c _ => ?_
  have hc := hB c n (D c) (idx c) (st c) (qs c) (hstq c)
  change 2 * (qs c).length + 1 + (2 * ((S.proto c).answer n (D c) (qs c)).length + 1) ≤
    2 * B c n + 2
  omega

end Layer1

/-! ### `P`-Fold Parallel Privacy (`≤ P · Adv_cPIR`) -/

section Layer2

variable {P : ℕ} {ι : Fin P → Type} {β : Type}

/-- Intermediate hybrid query distribution `k`: uses `idx₁ c` on coordinates `c.val < k` and
`idx₀ c` on coordinates `k ≤ c.val`. -/
@[expose] def hybridQuery (S : PartitionedCPIR P ι β) (idx₀ idx₁ : (c : Fin P) → ι c)
    (n k : ℕ) : ProbComp ((c : Fin P) → List Bool) :=
  OracleComp.pi fun c => (S.proto c).serverQuery n (if c.val < k then idx₁ c else idx₀ c)

/-- Single-slot distinguisher for color `c : Fin P`: samples the `c`-th hybrid query tuple,
replaces coordinate `c` with the challenge query `q`, and invokes `D`. -/
@[expose] def slotDistinguisher (S : PartitionedCPIR P ι β) (idx₀ idx₁ : (c : Fin P) → ι c)
    (D : ((c : Fin P) → List Bool) → Experiment) (n : ℕ) (c : Fin P) (q : List Bool) :
    Experiment := do
  let qs ← hybridQuery S idx₀ idx₁ n c.val
  D (Function.update qs c q)

private theorem eval_map_update_pi_update :
    ∀ {m : ℕ} {α : Fin m → Type} (programs : (i : Fin m) → ProbComp (α i))
      (j : Fin m) (p' : ProbComp (α j)) (t : α j),
      (ProbComp.eval (OracleComp.pi (Function.update programs j p'))).map
          (fun r => Function.update r j t) =
        (ProbComp.eval (OracleComp.pi programs)).map (fun r => Function.update r j t)
  | 0, _, _, j, _, _ => j.elim0
  | m + 1, _, programs, j, p', t => by
    cases j using Fin.cases with
    | zero =>
      simp only [OracleComp.pi_succ, Function.update_self, ProbComp.eval_bind, ProbComp.eval_map,
        PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.update_cons_zero, PMF.bind_const]
      refine congrArg (PMF.map _) (ProbComp.eval_pi_congr fun i : Fin m => ?_)
      rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    | succ k =>
      simp only [OracleComp.pi_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm,
        ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
        ← Fin.cons_update]
      refine congrArg (ProbComp.eval (programs 0)).bind (funext fun x => ?_)
      have hupd : (fun i : Fin m => Function.update programs k.succ p' i.succ) =
          Function.update (fun i : Fin m => programs i.succ) k p' := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik, Fin.succ_inj]
      rw [hupd]
      simpa only [PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map (Fin.cons x))
          (eval_map_update_pi_update (fun i : Fin m => programs i.succ) k p' t)

private theorem eval_hybridQuery_zero (S : PartitionedCPIR P ι β) (idx₀ idx₁ : (c : Fin P) → ι c)
    (n : ℕ) :
    ProbComp.eval (hybridQuery S idx₀ idx₁ n 0) = ProbComp.eval (batchServerQuery S n idx₀) := by
  rw [eval_batchServerQuery]
  exact ProbComp.eval_pi_congr fun c => by simp

private theorem eval_hybridQuery_self (S : PartitionedCPIR P ι β) (idx₀ idx₁ : (c : Fin P) → ι c)
    (n : ℕ) :
    ProbComp.eval (hybridQuery S idx₀ idx₁ n P) = ProbComp.eval (batchServerQuery S n idx₁) := by
  rw [eval_batchServerQuery]
  exact ProbComp.eval_pi_congr fun c => by simp [c.isLt]

private theorem eval_slotDistinguisher_left (S : PartitionedCPIR P ι β)
    (idx₀ idx₁ : (c : Fin P) → ι c) (D : ((c : Fin P) → List Bool) → Experiment)
    (n : ℕ) (c : Fin P) :
    ProbComp.eval ((S.proto c).serverQuery n (idx₀ c) >>= slotDistinguisher S idx₀ idx₁ D n c) =
      ProbComp.eval (hybridQuery S idx₀ idx₁ n c.val >>= D) := by
  let progs : Fin P → ProbComp (List Bool) :=
    fun j => (S.proto j).serverQuery n (if j.val < c.val then idx₁ j else idx₀ j)
  have hc : progs c = (S.proto c).serverQuery n (idx₀ c) := by simp [progs]
  calc ProbComp.eval ((S.proto c).serverQuery n (idx₀ c) >>= slotDistinguisher S idx₀ idx₁ D n c)
      = ((ProbComp.eval (progs c)).bind fun q =>
          (ProbComp.eval (OracleComp.pi progs)).map fun qs => Function.update qs c q).bind
          (fun qs => ProbComp.eval (D qs)) := by
        simp only [slotDistinguisher, hybridQuery, progs, hc, pmf_norm]
    _ = ProbComp.eval (hybridQuery S idx₀ idx₁ n c.val >>= D) := by
        rw [ProbComp.eval_bind_pi_update progs c]
        exact (ProbComp.eval_bind _ _).symm

private theorem eval_slotDistinguisher_right (S : PartitionedCPIR P ι β)
    (idx₀ idx₁ : (c : Fin P) → ι c) (D : ((c : Fin P) → List Bool) → Experiment)
    (n : ℕ) (c : Fin P) :
    ProbComp.eval ((S.proto c).serverQuery n (idx₁ c) >>= slotDistinguisher S idx₀ idx₁ D n c) =
      ProbComp.eval (hybridQuery S idx₀ idx₁ n (c.val + 1) >>= D) := by
  let progs₀ : Fin P → ProbComp (List Bool) :=
    fun j => (S.proto j).serverQuery n (if j.val < c.val then idx₁ j else idx₀ j)
  let progs₁ : Fin P → ProbComp (List Bool) :=
    fun j => (S.proto j).serverQuery n (if j.val < c.val + 1 then idx₁ j else idx₀ j)
  have hupd : progs₁ = Function.update progs₀ c ((S.proto c).serverQuery n (idx₁ c)) := by
    funext j
    by_cases hj : j = c
    · subst hj; simp [progs₁]
    · simp [progs₀, progs₁, hj, le_iff_lt_or_eq, Fin.val_inj]
  have hstep : ∀ q,
      (ProbComp.eval (OracleComp.pi progs₀)).map (fun qs => Function.update qs c q) =
        (ProbComp.eval (OracleComp.pi progs₁)).map (fun qs => Function.update qs c q) := fun q => by
    rw [hupd, eval_map_update_pi_update progs₀ c]
  have hc : progs₁ c = (S.proto c).serverQuery n (idx₁ c) := by simp [progs₁]
  calc ProbComp.eval ((S.proto c).serverQuery n (idx₁ c) >>= slotDistinguisher S idx₀ idx₁ D n c)
      = ((ProbComp.eval (progs₁ c)).bind fun q =>
          (ProbComp.eval (OracleComp.pi progs₀)).map fun qs => Function.update qs c q).bind
          (fun qs => ProbComp.eval (D qs)) := by
        simp only [slotDistinguisher, hybridQuery, progs₀, hc, pmf_norm]
    _ = ((ProbComp.eval (progs₁ c)).bind fun q =>
          (ProbComp.eval (OracleComp.pi progs₁)).map fun qs => Function.update qs c q).bind
          (fun qs => ProbComp.eval (D qs)) :=
        congrArg (PMF.bind · _) (congrArg (PMF.bind _) (funext hstep))
    _ = ProbComp.eval (hybridQuery S idx₀ idx₁ n (c.val + 1) >>= D) := by
        rw [ProbComp.eval_bind_pi_update progs₁ c]
        exact (ProbComp.eval_bind _ _).symm

/-- Concrete `P`-fold parallel hybrid bound: the distinguishing advantage between batch server
queries for `idx₀` and `idx₁` is bounded by the sum of the `P` single-slot advantages via
`slotDistinguisher`. -/
theorem partitionedCPIR_parallel_advantage_le_sum (S : PartitionedCPIR P ι β)
    (idx₀ idx₁ : (c : Fin P) → ι c) (n : ℕ) (D : ((c : Fin P) → List Bool) → Experiment) :
    Game.advantage (ProbComp.eval (batchServerQuery S n idx₀ >>= D))
        (ProbComp.eval (batchServerQuery S n idx₁ >>= D)) ≤
      ∑ c : Fin P,
        Game.advantage
          (ProbComp.eval ((S.proto c).serverQuery n (idx₀ c) >>=
            slotDistinguisher S idx₀ idx₁ D n c))
          (ProbComp.eval ((S.proto c).serverQuery n (idx₁ c) >>=
            slotDistinguisher S idx₀ idx₁ D n c)) := by
  let games : ℕ → Game := fun k => ProbComp.eval (hybridQuery S idx₀ idx₁ n k >>= D)
  have h0 : games 0 = ProbComp.eval (batchServerQuery S n idx₀ >>= D) := by
    simp only [games, ProbComp.eval_bind, eval_hybridQuery_zero]
  have hP : games P = ProbComp.eval (batchServerQuery S n idx₁ >>= D) := by
    simp only [games, ProbComp.eval_bind, eval_hybridQuery_self]
  rw [← h0, ← hP]
  refine (Game.advantage_hybrid_le_sum games P).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval_slotDistinguisher_left, eval_slotDistinguisher_right]

/-- Uniform `P`-fold parallel hybrid corollary: if every single-slot distinguisher has advantage at
most `ε`, the batch advantage is at most `P * ε`. -/
theorem partitionedCPIR_parallel_advantage_le_mul (S : PartitionedCPIR P ι β)
    (idx₀ idx₁ : (c : Fin P) → ι c) (n : ℕ) (D : ((c : Fin P) → List Bool) → Experiment)
    {ε : ℝ≥0}
    (hslot : ∀ c : Fin P,
      Game.advantage
        (ProbComp.eval ((S.proto c).serverQuery n (idx₀ c) >>=
          slotDistinguisher S idx₀ idx₁ D n c))
        (ProbComp.eval ((S.proto c).serverQuery n (idx₁ c) >>=
          slotDistinguisher S idx₀ idx₁ D n c)) ≤ ε) :
    Game.advantage (ProbComp.eval (batchServerQuery S n idx₀ >>= D))
        (ProbComp.eval (batchServerQuery S n idx₁ >>= D)) ≤ P * ε :=
  (partitionedCPIR_parallel_advantage_le_sum S idx₀ idx₁ n D).trans <| by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) fun c _ => hslot c

private def sampleWordList :
    (m : ℕ) → (Fin m → ℕ → ProbComp (List Bool)) → ℕ → ProbComp (List Bool)
  | 0, _, _ => pure []
  | m + 1, f, n => do
    let hd ← f 0 n
    let tl ← sampleWordList m (fun j => f j.succ) n
    return delimit hd ++ tl

private theorem eval_sampleWordList :
    ∀ {m : ℕ} (f : Fin m → ℕ → ProbComp (List Bool)) (n : ℕ),
      ProbComp.eval (sampleWordList m f n) =
        (ProbComp.eval (OracleComp.pi fun j => f j n)).map encodeWordVec
  | 0, _, _ => by simp [sampleWordList, encodeWordVec]
  | _ + 1, f, n => by
    simp only [sampleWordList, OracleComp.pi_succ, eval_sampleWordList (fun j => f j.succ) n,
      pmf_norm]
    refine congrArg (PMF.bind _) (funext fun hd => ?_)
    refine congrArg (PMF.map · _) (funext fun tl => ?_)
    simp [encodeWordVec, List.ofFn_succ]

private theorem isPPTOn_sampleWordList :
    ∀ {m : ℕ} {f : Fin m → ℕ → ProbComp (List Bool)},
      (∀ j, IsPPTOn encUnary encBits (f j)) →
      IsPPTOn encUnary encBits (sampleWordList m f)
  | 0, _, _ => by
    change IsPPTOn encUnary encBits (fun _ => pure [])
    ppt
  | _ + 1, f, hf => by
    have hhd : IsPPTOn encUnary encBits (f 0) := hf 0
    have htl : IsPPTOn encUnary encBits (sampleWordList _ (fun j => f j.succ)) :=
      isPPTOn_sampleWordList fun j => hf j.succ
    change IsPPTOn encUnary encBits fun n => do
      let hd ← f 0 n
      let tl ← sampleWordList _ (fun j => f j.succ) n
      return delimit hd ++ tl
    ppt

private def slotWordBuilder :
    {m : ℕ} → (Fin m → ℕ → ProbComp (List Bool)) → Fin m → ℕ → List Bool → ProbComp (List Bool)
  | 0, _, c, _, _ => c.elim0
  | m + 1, f, c, n, q =>
    Fin.cases
      (do
        let tl ← sampleWordList m (fun j => f j.succ) n
        return delimit q ++ tl)
      (fun c' => do
        let hd ← f 0 n
        let tl ← slotWordBuilder (fun j => f j.succ) c' n q
        return delimit hd ++ tl)
      c

private theorem eval_slotWordBuilder :
    ∀ {m : ℕ} (f : Fin m → ℕ → ProbComp (List Bool)) (c : Fin m) (n : ℕ) (q : List Bool),
      ProbComp.eval (slotWordBuilder f c n q) =
        (ProbComp.eval (OracleComp.pi fun j => f j n)).map
          (fun qs => encodeWordVec (Function.update qs c q))
  | 0, _, c, _, _ => c.elim0
  | m + 1, f, c, n, q => by
    cases c using Fin.cases with
    | zero =>
      simp only [slotWordBuilder, Fin.cases_zero, eval_sampleWordList, OracleComp.pi_succ,
        pmf_norm, Fin.update_cons_zero, PMF.bind_const]
      refine congrArg (PMF.map · _) (funext fun tl => ?_)
      simp [encodeWordVec, List.ofFn_succ]
    | succ c' =>
      simp only [slotWordBuilder, Fin.cases_succ, eval_slotWordBuilder (fun j => f j.succ) c' n q,
        OracleComp.pi_succ, pmf_norm, ← Fin.cons_update]
      refine congrArg (PMF.bind _) (funext fun hd => ?_)
      refine congrArg (PMF.map · _) (funext fun tl => ?_)
      simp only [encodeWordVec, List.ofFn_succ, encList_cons, encBits_apply,
        Fin.cons_zero, Fin.cons_succ]

private theorem isPPT_slotWordBuilder :
    ∀ {m : ℕ} {f : Fin m → ℕ → ProbComp (List Bool)} (c : Fin m),
      (∀ j, j ≠ c → IsPPTOn encUnary encBits (f j)) →
      IsPPT encBits (slotWordBuilder f c)
  | 0, _, c, _ => c.elim0
  | m + 1, f, c, hf => by
    cases c using Fin.cases with
    | zero =>
      have htl : IsPPTOn encUnary encBits (sampleWordList m (fun j => f j.succ)) :=
        isPPTOn_sampleWordList fun j => hf j.succ (Fin.succ_ne_zero j)
      change IsPPT encBits fun n q => do
        let tl ← sampleWordList m (fun j => f j.succ) n
        return delimit q ++ tl
      ppt
    | succ c' =>
      have hhd : IsPPTOn encUnary encBits (f 0) := hf 0 (Fin.succ_ne_zero c').symm
      have htl : IsPPT encBits (slotWordBuilder (fun j => f j.succ) c') :=
        isPPT_slotWordBuilder c' fun j hj => hf j.succ (fun h => hj (Fin.succ_inj.mp h))
      change IsPPT encBits fun n q => do
        let hd ← f 0 n
        let tl ← slotWordBuilder (fun j => f j.succ) c' n q
        return delimit hd ++ tl
      ppt

/-- If every per-color server query sampler `fun n => (S.proto c).serverQuery n (idx c)` is uniform
strict-PPT, then the framed parallel query sampler `batchServerQueryWord S · idx` is uniform
strict-PPT. -/
theorem isPPTOn_batchServerQueryWord (S : PartitionedCPIR P ι β) (idx : (c : Fin P) → ι c)
    (hppt : ∀ c, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n (idx c))) :
    IsPPTOn encUnary encBits (fun n => batchServerQueryWord S n idx) := by
  refine (isPPTOn_sampleWordList hppt).congr fun n => ?_
  rw [eval_sampleWordList, batchServerQueryWord, ProbComp.eval_map, eval_batchServerQuery]
  rfl

/-- Asymptotic uniform strict-PPT parallel privacy: if every per-color protocol is `IsCompPrivate`
and the per-color query samplers for `idx₀` and `idx₁` are uniform strict-PPT, then the framed
batch server query ensembles for `idx₀` and `idx₁` are `ComputationallyIndistinguishable`. -/
theorem isCompPrivate_partitionedCPIR (S : PartitionedCPIR P ι β)
    (hpriv : ∀ c, (S.proto c).IsCompPrivate) (idx₀ idx₁ : (c : Fin P) → ι c)
    (hppt₀ : ∀ c, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n (idx₀ c)))
    (hppt₁ : ∀ c, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n (idx₁ c))) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (batchServerQueryWord S n idx₀))
      (fun n => ProbComp.eval (batchServerQueryWord S n idx₁)) := by
  intro D hD
  let f (c : Fin P) : Fin P → ℕ → ProbComp (List Bool) :=
    fun j n => (S.proto j).serverQuery n (if j.val < c.val then idx₁ j else idx₀ j)
  let Dslot (c : Fin P) : Distinguisher := fun n q => do
    let w ← slotWordBuilder (f c) c n q
    D n w
  have hDslotPPT (c : Fin P) : IsPPT encBool (Dslot c) := by
    have hbuilder : IsPPT encBits (slotWordBuilder (f c) c) :=
      isPPT_slotWordBuilder c fun j _ => by
        dsimp only [f]
        split_ifs
        · exact hppt₁ j
        · exact hppt₀ j
    dsimp only [Dslot]
    ppt
  have hslotEq (c : Fin P) (n : ℕ) (q : List Bool) :
      ProbComp.eval (Dslot c n q) =
        ProbComp.eval (slotDistinguisher S idx₀ idx₁ (fun qs => D n (encodeWordVec qs)) n c q) := by
    simp only [Dslot, slotDistinguisher, hybridQuery, f, eval_slotWordBuilder, pmf_norm]
  have hneg (c : Fin P) : Negligible fun n =>
      Game.advantage
        (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₀ c))) (Dslot c n))
        (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₁ c))) (Dslot c n)) :=
    hpriv c (idx₀ c) (idx₁ c) (Dslot c) (hDslotPPT c)
  have hsumNeg : Negligible fun n => ∑ c : Fin P,
      Game.advantage
        (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₀ c))) (Dslot c n))
        (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₁ c))) (Dslot c n)) := by
    have hs := Negligible.sum Finset.univ fun c _ => hneg c
    have heq : (∑ c : Fin P, fun n =>
        Game.advantage
          (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₀ c))) (Dslot c n))
          (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₁ c))) (Dslot c n))) =
        fun n => ∑ c : Fin P,
          Game.advantage
            (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₀ c))) (Dslot c n))
            (distinguishingGame (ProbComp.eval ((S.proto c).serverQuery n (idx₁ c))) (Dslot c n)) :=
      funext fun n => by simp [Finset.sum_apply]
    rwa [heq] at hs
  refine negligible_of_le hsumNeg fun n => ?_
  dsimp only
  have hle := partitionedCPIR_parallel_advantage_le_sum S idx₀ idx₁ n
    (fun qs => D n (encodeWordVec qs))
  have hL : distinguishingGame (ProbComp.eval (batchServerQueryWord S n idx₀)) (D n) =
      ProbComp.eval (batchServerQuery S n idx₀ >>= fun qs => D n (encodeWordVec qs)) := by
    simp only [distinguishingGame_eq_bind, batchServerQueryWord, encodeWordVec, pmf_norm]
  have hR : distinguishingGame (ProbComp.eval (batchServerQueryWord S n idx₁)) (D n) =
      ProbComp.eval (batchServerQuery S n idx₁ >>= fun qs => D n (encodeWordVec qs)) := by
    simp only [distinguishingGame_eq_bind, batchServerQueryWord, encodeWordVec, pmf_norm]
  rw [hL, hR]
  refine hle.trans_eq ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind, hslotEq c n]

/-- `S.toSingleServerCPIR` is `IsCompPrivate` whenever every per-color protocol is `IsCompPrivate`
and has uniform strict-PPT server query sampling for every index. -/
theorem isCompPrivate_toSingleServerCPIR (S : PartitionedCPIR P ι β)
    (hpriv : ∀ c, (S.proto c).IsCompPrivate)
    (hppt : ∀ c i, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n i)) :
    S.toSingleServerCPIR.IsCompPrivate := fun idx₀ idx₁ => by
  have h := isCompPrivate_partitionedCPIR S hpriv idx₀ idx₁
    (fun c => hppt c (idx₀ c)) (fun c => hppt c (idx₁ c))
  simpa only [eval_serverQuery_toSingleServerCPIR] using h

end Layer2

end Cslib.Crypto.Protocols.PIR.Computational
