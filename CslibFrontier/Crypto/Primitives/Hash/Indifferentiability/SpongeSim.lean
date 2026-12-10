/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeBasic

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Ring

/-!
# Sponge Indifferentiability: Two-Phase Coupling, Bad-Event Bound, and Invariants

This module defines the two-phase coupled execution (`spongeCoupledRun`) for the sponge
construction over a bidirectional primitive (`PermQuery (R × C)`), proves that its marginal
recovers the ideal game `(indiffLazyUniformRO, simSpongeRP)` (`spongeCoupledRun_map_fst`), proves
the exact `Q² / |C|` bad-event bound (`spongeCoupledRun_bad_le`), and establishes the structural
capacity-tree and partial-bijection invariants (`SpongeGoodInv`) preserved on good executions.

Because `SpongeGoodInv` tracks both domain uniqueness and range uniqueness without requiring
prefix-free padding, the single coupled engine supports both the random-transformation and
random-permutation sponge bounds in
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge` (after
[BertoniDaemenPeetersVanAssche2008]).

## Scope

* **Citation status (unregistered helper module):** `[BertoniDaemenPeetersVanAssche2008]` is
  cited as background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.SpongeCoupledState`, `Cslib.Crypto.spongePhase1Handler`,
  `Cslib.Crypto.spongePhase2All`, `Cslib.Crypto.spongeCoupledRun`: unified two-phase coupled
  execution.
* `Cslib.Crypto.SpongeGoodInv`, `Cslib.Crypto.spongePending`, `Cslib.Crypto.spongeConsistent`:
  structural invariants and consistency.

## Main results

* `Cslib.Crypto.spongeCoupledRun_map_fst`: coupled marginal equals
  `indiffIdealGame ... (simSpongeRP ...)`.
* `Cslib.Crypto.spongeCoupledRun_bad_le`: exact `Q² / |C|` bad-event probability bound.
* `Cslib.Crypto.spongeCoupledRun_good_inv_and_done`: good final states satisfy `SpongeGoodInv` and
  complete every cached block in `table`.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

/-! ### Coupled state and unified two-phase execution -/

/-- Two-phase coupled state for Sponge indifferentiability. -/
structure SpongeCoupledState (M R C : Type) (k : ℕ) where
  /-- Per-block lazy cache for the ideal random oracle `F`. -/
  cacheF : List ((M × Fin (k + 1)) × R)
  /-- Messages queried by `D` to `H`, completed in Phase 2. -/
  hQueries : List M
  /-- Recorded primitive input-output pairs `(x, y)`. -/
  table : List ((R × C) × (R × C))
  /-- Capacity tree mapping reachable capacity `c` to `(rate, absorbedBlocks)`. -/
  capTree : C → Option (R × List R)
  /-- Capacity-collision bad-event flag. -/
  bad : Bool

/-- Initial sponge coupled state with capacity `0` mapped to `(0, [])`. -/
@[expose] def spongeCoupledInit {M R C : Type} [Zero R] [Zero C] [DecidableEq C] {k : ℕ} :
    SpongeCoupledState M R C k :=
  ⟨[], [], [], fun c => if c = 0 then some (0, []) else none, false⟩

/-- Coupled state update after an `H(m)` query returning `d`. -/
@[expose] def spongeStepH {M R C : Type} [DecidableEq M] {k : ℕ}
    (st : SpongeCoupledState M R C k) (m : M) (d : Fin (k + 1) → R) : SpongeCoupledState M R C k :=
  { st with cacheF := spongeInsertMissing m d st.cacheF, hQueries := m :: st.hQueries }

/-- Coupled state update on a fresh `.forward x` decoding to uncached `(m, j)`. -/
@[expose] def spongeStepFwdDecodeMiss {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x : R × C) (blks : List R) (m : M) (j : Fin (k + 1))
    (y : R × C) : SpongeCoupledState M R C k :=
  { st with
    cacheF := ((m, j), y.1) :: st.cacheF
    table := (x, y) :: st.table
    capTree := spongeUpdateCapTree st.capTree y blks
    bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.forward x` from a node in `capTree` without adding to
`cacheF`. -/
@[expose] def spongeStepFwdOnTree {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x : R × C) (blks : List R) (y : R × C) :
    SpongeCoupledState M R C k :=
  { st with
    table := (x, y) :: st.table
    capTree := spongeUpdateCapTree st.capTree y blks
    bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.forward x` outside `capTree`. -/
@[expose] def spongeStepFwdOffTree {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x y : R × C) : SpongeCoupledState M R C k :=
  { st with table := (x, y) :: st.table, bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.inverse y` returning `x`. -/
@[expose] def spongeStepInv {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x y : R × C) : SpongeCoupledState M R C k :=
  { st with table := (x, y) :: st.table, bad := st.bad || spongeTouchedCapBool st.table x.2 }

/-- Single forward primitive transition in the coupled execution (shared by Phase 1 and Phase 2). -/
@[expose] noncomputable def spongeCoupledFwdStep {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) :
    StateT (SpongeCoupledState M R C k) PMF (R × C) := fun st =>
  match st.table.lookup x with
  | some y => PMF.pure (y, st)
  | none =>
    match st.capTree x.2 with
    | some (prevR, pref) =>
      let blks := pref ++ [-prevR + x.1]
      match spongeDecodePos k padInv blks with
      | some (m, j) =>
        match st.cacheF.lookup (m, j) with
        | some yr =>
          (PMF.uniformOfFintype C).map fun yc => ((yr, yc), spongeStepFwdOnTree st x blks (yr, yc))
        | none =>
          (PMF.uniformOfFintype R).bind fun yr =>
            (PMF.uniformOfFintype C).map fun yc =>
              ((yr, yc), spongeStepFwdDecodeMiss st x blks m j (yr, yc))
      | none =>
        (PMF.uniformOfFintype R).bind fun yr =>
          (PMF.uniformOfFintype C).map fun yc =>
            ((yr, yc), spongeStepFwdOnTree st x blks (yr, yc))
    | none =>
      (PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc =>
          ((yr, yc), spongeStepFwdOffTree st x (yr, yc))

/-- Phase 1 coupled handler for bidirectional Sponge queries. -/
@[expose] noncomputable def spongePhase1Handler {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) →
      StateT (SpongeCoupledState M R C k) PMF
        (probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st => (spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d)
  | .inr (.inr (.forward x)) => spongeCoupledFwdStep k padInv x
  | .inr (.inr (.inverse y)) => fun st =>
      match invLookup st.table y with
      | some x => PMF.pure (x, st)
      | none =>
        (PMF.uniformOfFintype R).bind fun xr =>
          (PMF.uniformOfFintype C).map fun xc => ((xr, xc), spongeStepInv st (xr, xc) y)

/-- Phase 2 completion of a block sequence starting from sponge state `cur`. -/
@[expose] noncomputable def spongePhase2Blocks {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    R × C → List R → StateT (SpongeCoupledState M R C k) PMF (R × C)
  | cur, [] => pure cur
  | cur, b :: bs => do
    let cur' ← spongeCoupledFwdStep k padInv (cur.1 + b, cur.2)
    spongePhase2Blocks k padInv cur' bs

/-- Phase 2 completion of all recorded `H`-queries `ms`, completing `pad m ++ List.replicate k 0`
(total `(pad m).length + k` steps per message `m`). -/
@[expose] noncomputable def spongePhase2All {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M) :
    List M → StateT (SpongeCoupledState M R C k) PMF Unit
  | [] => pure ()
  | m :: ms => do
    let _ ← spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)
    spongePhase2All pad k padInv ms

/-- Two-phase sponge coupled execution starting from state `st`. -/
@[expose] noncomputable def spongeCoupledFrom {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) : PMF (Bool × SpongeCoupledState M R C k) :=
  ((interpret (spongePhase1Handler k padInv) D).run st).bind fun (out, st₁) =>
    ((spongePhase2All pad k padInv st₁.hQueries).run st₁).map fun (_, st₂) => (out, st₂)

/-- Full two-phase sponge coupled execution from `spongeCoupledInit`. -/
@[expose] noncomputable def spongeCoupledRun {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) :
    PMF (Bool × SpongeCoupledState M R C k) :=
  spongeCoupledFrom pad k padInv D spongeCoupledInit

/-! ### Ideal marginal equivalence via `spongeCompleteCache` -/

private noncomputable abbrev spongeRO (M R : Type) [DecidableEq M] [Fintype R] [Nonempty R]
    (k : ℕ) : IndiffOracle M (Fin (k + 1) → R) :=
  { State := RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)
    init := PMF.pure (fun _ => none)
    answer := RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) }

private noncomputable abbrev spongeSim (M R C : Type) [AddGroup R] [Fintype R] [Nonempty R]
    [DecidableEq R] [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    IndiffSimulator M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C) :=
  { State := SpongeIndiffSimState R C
    init := ⟨[], fun c => if c = 0 then some (0, []) else none⟩
    sim := fun q st => match q with
      | .forward x => simSpongeForward k padInv x st
      | .inverse y => match invLookup st.table y with
        | some x => pure (x, st)
        | none => do
          let xr ← ProbOracleComp.sample (ProbComp.uniform R)
          let xc ← ProbOracleComp.sample (ProbComp.uniform C)
          pure ((xr, xc), ⟨((xr, xc), y) :: st.table, st.capTree⟩) }

private noncomputable def spongeRelate {M R C : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (st : SpongeCoupledState M R C k) :
    PMF (RandomOracle.Cache (fun _ : M => Fin (k + 1) → R) × SpongeIndiffSimState R C) :=
  (spongeCompleteCache st.cacheF).map fun f => (f, SpongeIndiffSimState.mk st.table st.capTree)

private theorem spongeRelate_bind {M R C : Type} [DecidableEq M] [AddGroup R] [Fintype R]
    [Nonempty R] [DecidableEq R] [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M)
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) (st : SpongeCoupledState M R C k) :
    (spongeRelate st).bind (indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv) q) =
      (spongeCompleteCache st.cacheF).bind fun f =>
        indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv) q
          (f, ⟨st.table, st.capTree⟩) :=
  PMF.bind_map _ _ _

private theorem spongeInterpret_sampleRC {M R C : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    [Fintype C] [Nonempty C] {k : ℕ}
    (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R))
    (g : R → C → (R × C) × SpongeIndiffSimState R C) :
    ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (RandomOracle.answer fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)))
      (do let a ← ProbOracleComp.sample (ProbComp.uniform R)
          let b ← ProbOracleComp.sample (ProbComp.uniform C)
          pure (g a b))).run f).map (fun ((r, s'), f') => (r, (f', s'))) =
      (PMF.uniformOfFintype R).bind fun a => (PMF.uniformOfFintype C).map fun b =>
        ((g a b).1, (f, (g a b).2)) := by
  rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
  congr 1; funext a
  rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
  simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem spongePhase1_sim_fwd_decode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeCoupledState M R C k)
    (prevR : R) (pref : List R) (m : M) (j : Fin (k + 1))
    (hl : st.table.lookup x = none) (hct : st.capTree x.2 = some (prevR, pref))
    (hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j)) :
    (spongeCoupledFwdStep k padInv x st).bind (fun (a, s') => (spongeRelate s').map (a, ·)) =
      (spongeRelate st).bind
        (indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv)
          (.inr (.inr (.forward x)))) := by
  let blks := pref ++ [-prevR + x.1]
  have hrhs (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
      indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv)
          (.inr (.inr (.forward x))) (f, ⟨st.table, st.capTree⟩) =
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m f).bind
          fun (d, f') => (PMF.uniformOfFintype C).map fun yc =>
            ((d j, yc), (f', ⟨(x, (d j, yc)) :: st.table,
              spongeUpdateCapTree st.capTree (d j, yc) blks⟩)) := by
    unfold indiffIdealHandler; dsimp only [sumHandler]
    unfold simSpongeForward; simp only [hl, hct, hdec]
    rw [run_interpret_bind, ProbOracleComp.query, run_interpret_query]
    dsimp only [sumHandler]; rw [PMF.monad_bind_eq_bind, PMF.map_bind]
    congr 1; funext ⟨d, f'⟩
    rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
    simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, blks]
  rw [spongeRelate_bind]; simp_rw [hrhs]
  have hrhs_pull :
      ((spongeCompleteCache st.cacheF).bind fun f =>
          (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m f).bind
            fun (d, f') => (PMF.uniformOfFintype C).map fun yc =>
              ((d j, yc), (f', SpongeIndiffSimState.mk ((x, (d j, yc)) :: st.table)
                (spongeUpdateCapTree st.capTree (d j, yc) blks)))) =
        ((spongeCompleteCache st.cacheF).bind fun f =>
          (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m f).map
            fun (d, f') => (d j, f')).bind fun (yr, f') =>
          (PMF.uniformOfFintype C).map fun yc =>
            ((yr, yc), (f', SpongeIndiffSimState.mk ((x, (yr, yc)) :: st.table)
              (spongeUpdateCapTree st.capTree (yr, yc) blks))) := by
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hrhs_pull]; unfold spongeCoupledFwdStep spongeRelate; simp only [hl, hct, hdec]
  cases hc : st.cacheF.lookup (m, j) with
  | some yr =>
    dsimp only; rw [← spongeCompleteCache_step_P_hit st.cacheF m j yr hc]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def, spongeStepFwdOnTree, blks]; rw [PMF.bind_comm]
  | none =>
    dsimp only; rw [← spongeCompleteCache_step_P_miss st.cacheF m j hc]
    simp only [PMF.bind_bind, PMF.map, PMF.pure_bind,
      Function.comp_def, spongeStepFwdDecodeMiss, blks]
    congr 1; funext yr; rw [PMF.bind_comm]

private theorem spongePhase1_sim_fwd {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeCoupledState M R C k) :
    (spongeCoupledFwdStep k padInv x st).bind (fun (a, s') => (spongeRelate s').map (a, ·)) =
      (spongeRelate st).bind
        (indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv)
          (.inr (.inr (.forward x)))) := by
  cases hl : st.table.lookup x with
  | some y =>
    unfold spongeCoupledFwdStep spongeRelate indiffIdealHandler
    dsimp only [sumHandler]; unfold simSpongeForward
    simp only [hl, run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.map, Function.comp_def, PMF.bind_bind]
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      rw [spongeRelate_bind]
      have hsim (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
          indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv)
              (.inr (.inr (.forward x))) (f, ⟨st.table, st.capTree⟩) =
            (PMF.uniformOfFintype R).bind fun yr => (PMF.uniformOfFintype C).map fun yc =>
              ((yr, yc), (f, SpongeIndiffSimState.mk ((x, (yr, yc)) :: st.table) st.capTree)) := by
        unfold indiffIdealHandler; dsimp only [sumHandler]; unfold simSpongeForward
        simp only [hl, hct]
        exact spongeInterpret_sampleRC f fun yr yc =>
          ((yr, yc), SpongeIndiffSimState.mk ((x, (yr, yc)) :: st.table) st.capTree)
      simp_rw [hsim]; unfold spongeCoupledFwdStep spongeRelate
      simp only [hl, hct, PMF.bind_bind, PMF.map, PMF.pure_bind, Function.comp_def,
        spongeStepFwdOffTree]
      simp_rw [PMF.bind_comm (PMF.uniformOfFintype C) (spongeCompleteCache st.cacheF)]
      rw [PMF.bind_comm]
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      cases hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | some mj =>
        exact spongePhase1_sim_fwd_decode k padInv x st prevR pref mj.1 mj.2 hl hct hdec
      | none =>
        rw [spongeRelate_bind]
        have hsim (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
            indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv)
                (.inr (.inr (.forward x))) (f, ⟨st.table, st.capTree⟩) =
              (PMF.uniformOfFintype R).bind fun yr => (PMF.uniformOfFintype C).map fun yc =>
                ((yr, yc), (f, SpongeIndiffSimState.mk ((x, (yr, yc)) :: st.table)
                  (spongeUpdateCapTree st.capTree (yr, yc) (pref ++ [-prevR + x.1])))) := by
          unfold indiffIdealHandler; dsimp only [sumHandler]; unfold simSpongeForward
          simp only [hl, hct, hdec]
          exact spongeInterpret_sampleRC f fun yr yc =>
            ((yr, yc), SpongeIndiffSimState.mk ((x, (yr, yc)) :: st.table)
              (spongeUpdateCapTree st.capTree (yr, yc) (pref ++ [-prevR + x.1])))
        simp_rw [hsim]; unfold spongeCoupledFwdStep spongeRelate
        simp only [hl, hct, hdec, PMF.bind_bind, PMF.map, PMF.pure_bind,
          Function.comp_def, spongeStepFwdOnTree]
        simp_rw [PMF.bind_comm (PMF.uniformOfFintype C) (spongeCompleteCache st.cacheF)]
        rw [PMF.bind_comm]

private theorem spongePhase1_sim_inv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (y : R × C) (st : SpongeCoupledState M R C k) :
    (spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st).bind
        (fun (a, s') => (spongeRelate s').map (a, ·)) =
      (spongeRelate st).bind
        (indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv)
          (.inr (.inr (.inverse y)))) := by
  cases hi : invLookup st.table y with
  | some x =>
    unfold spongePhase1Handler spongeRelate indiffIdealHandler; dsimp only [sumHandler]
    simp only [hi, run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.map, Function.comp_def, PMF.bind_bind]
  | none =>
    rw [spongeRelate_bind]
    have hsim (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
        indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv)
            (.inr (.inr (.inverse y))) (f, ⟨st.table, st.capTree⟩) =
          (PMF.uniformOfFintype R).bind fun xr => (PMF.uniformOfFintype C).map fun xc =>
            ((xr, xc), (f, SpongeIndiffSimState.mk (((xr, xc), y) :: st.table) st.capTree)) := by
      unfold indiffIdealHandler; dsimp only [sumHandler]; simp only [hi]
      exact spongeInterpret_sampleRC f fun xr xc =>
        ((xr, xc), SpongeIndiffSimState.mk (((xr, xc), y) :: st.table) st.capTree)
    simp_rw [hsim]; unfold spongePhase1Handler spongeRelate
    simp only [hi, PMF.bind_bind, PMF.map, PMF.pure_bind, Function.comp_def,
      spongeStepInv]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype C) (spongeCompleteCache st.cacheF)]
    rw [PMF.bind_comm]

/-- Marginalizing `spongeCoupledRun` recovers the ideal game with `simSpongeRP`. -/
theorem spongeCoupledRun_map_fst {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) :
    (spongeCoupledRun pad k padInv D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D := by
  change (spongeCoupledRun pad k padInv D).map Prod.fst =
    indiffIdealGame (spongeRO M R k) (spongeSim M R C k padInv) D
  unfold spongeCoupledRun spongeCoupledFrom indiffIdealGame
  rw [PMF.pure_bind, PMF.map_bind]
  have hconst : (fun x : Bool × SpongeCoupledState M R C k =>
      (((spongePhase2All pad k padInv x.2.hQueries).run x.2).map fun (_, st') => (x.1, st')).map
        Prod.fst) = fun x => PMF.pure x.1 := by
    funext x; rw [PMF.map_comp]; exact PMF.map_const _ _
  rw [hconst]
  have hsim := run_interpret_simulation_fst (spongePhase1Handler k padInv)
    (indiffIdealHandler (spongeRO M R k) (spongeSim M R C k padInv))
    spongeRelate (fun q st => ?_) D spongeCoupledInit
  · have hinit : spongeRelate (M := M) (R := R) (C := C) (k := k) spongeCoupledInit =
        PMF.pure (fun _ => none, (spongeSim M R C k padInv).init) := by
      simp [spongeRelate, spongeCoupledInit, spongeCompleteCache, spongeCompleteOn, PMF.pure_map]
    rw [hinit, PMF.pure_bind] at hsim
    exact hsim
  · rcases q with n | (m | (x | y))
    · unfold spongePhase1Handler indiffIdealHandler spongeRelate
      simp only [sumHandler, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
      rw [PMF.bind_comm]
    · unfold spongePhase1Handler indiffIdealHandler spongeRelate
      dsimp only [sumHandler, spongeStepH]
      have h := congrArg (PMF.map fun (d, f) =>
          (d, (f, SpongeIndiffSimState.mk st.table st.capTree)))
        (spongeCompleteCache_step_H st.cacheF m)
      simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] at h ⊢
      exact h
    · exact spongePhase1_sim_fwd k padInv x st
    · exact spongePhase1_sim_inv k padInv y st

/-! ### Exact `Q² / |C|` bad-event bound for Phase 1 + Phase 2 -/

private theorem spongeUniformC_bad_map_le {M R C : Type} [Zero C] [Fintype C] [Nonempty C]
    [DecidableEq C] {k : ℕ} (T : List ((R × C) × (R × C))) (yr : R)
    (F : C → SpongeCoupledState M R C k)
    (hF : ∀ yc, (F yc).bad = spongeTouchedCapBool T yc) :
    ((PMF.uniformOfFintype C).map fun yc => ((yr, yc), F yc)).toOuterMeasure {x | x.2.bad = true} ≤
      (2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun yc => ((yr, yc), F yc)) ⁻¹'
      {x : (R × C) × SpongeCoupledState M R C k | x.2.bad = true} =
      {yc | spongeTouchedCapBool T yc = true} := by ext yc; simp [hF yc]
  rw [hpre, Probability.PMF.toOuterMeasure_uniformOfFintype]
  gcongr
  have hfilt : (Finset.univ.filter fun x : C => x ∈ {yc | spongeTouchedCapBool T yc = true}) =
      Finset.univ.filter fun yc : C => spongeTouchedCapBool T yc = true := by ext yc; simp
  rw [hfilt]; exact Nat.cast_le.mpr (spongeCard_filter_touchedCap_le T)

private theorem spongeUniformRC_bad_bind_le {M R C : Type} [Fintype R] [Nonempty R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C] {k : ℕ} (T : List ((R × C) × (R × C)))
    (F : R × C → SpongeCoupledState M R C k)
    (hF : ∀ y, (F y).bad = spongeTouchedCapBool T y.2) :
    ((PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc))).toOuterMeasure
          {x | x.2.bad = true} ≤
      (2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have h := Probability.PMF.toOuterMeasure_bind_le_add (PMF.uniformOfFintype R)
    (fun yr => (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc)))
    ∅ {x | x.2.bad = true} ((2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹)
    fun yr _ _ => spongeUniformC_bad_map_le T yr (fun yc => F (yr, yc)) fun yc => hF (yr, yc)
  simpa using h

private theorem spongeFwdStep_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C)
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    (spongeCoupledFwdStep k padInv x st).toOuterMeasure {z | z.2.bad = true} ≤
      (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  unfold spongeCoupledFwdStep
  cases h1 : st.table.lookup x with
  | some y => dsimp only; simp [hs, PMF.toOuterMeasure_pure_apply]
  | none =>
    dsimp only
    cases h2 : st.capTree x.2 with
    | none =>
      dsimp only
      exact spongeUniformRC_bad_bind_le st.table _ fun y => by simp [spongeStepFwdOffTree, hs]
    | some pair =>
      rcases pair with ⟨prevR, pref⟩; dsimp only
      cases h3 : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | none =>
        dsimp only
        exact spongeUniformRC_bad_bind_le st.table _ fun y => by simp [spongeStepFwdOnTree, hs]
      | some mj =>
        dsimp only
        cases h4 : st.cacheF.lookup mj with
        | some yr =>
          dsimp only
          exact spongeUniformC_bad_map_le st.table yr _ fun yc => by simp [spongeStepFwdOnTree, hs]
        | none =>
          dsimp only
          exact spongeUniformRC_bad_bind_le st.table _ fun y => by
            simp [spongeStepFwdDecodeMiss, hs]

theorem spongeFwdStep_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C)
    (st : SpongeCoupledState M R C k) (z : (R × C) × SpongeCoupledState M R C k)
    (hz : z ∈ (spongeCoupledFwdStep k padInv x st).support) :
    z.2.table.length ≤ st.table.length + 1 ∧
      (st.bad = true → z.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ z.2.table) ∧
      (x, z.1) ∈ z.2.table ∧
      (∀ e ∈ st.cacheF, e ∈ z.2.cacheF) ∧ z.2.hQueries = st.hQueries := by
  unfold spongeCoupledFwdStep at hz
  cases h1 : st.table.lookup x <;> simp only [h1] at hz
  · cases h2 : st.capTree x.2 <;> simp only [h2] at hz
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
      obtain ⟨_, _, _, _, rfl⟩ := hz
      exact ⟨by simp [spongeStepFwdOffTree], fun h => by simp [spongeStepFwdOffTree, h],
        fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, fun _ h => h, rfl⟩
    · rename_i pair; rcases pair with ⟨prevR, pref⟩; dsimp only at hz
      cases h3 : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) <;> simp only [h3] at hz
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
        obtain ⟨_, _, _, _, rfl⟩ := hz
        exact ⟨by simp [spongeStepFwdOnTree], fun h => by simp [spongeStepFwdOnTree, h],
          fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, fun _ h => h, rfl⟩
      · rename_i mj; rcases mj with ⟨m, j⟩; dsimp only at hz
        cases h4 : st.cacheF.lookup (m, j) <;> simp only [h4] at hz
        · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
          obtain ⟨_, _, _, _, rfl⟩ := hz
          exact ⟨by simp [spongeStepFwdDecodeMiss], fun h => by simp [spongeStepFwdDecodeMiss, h],
            fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self,
            fun _ h => List.mem_cons_of_mem _ h, rfl⟩
        · simp only [PMF.mem_support_map_iff] at hz; obtain ⟨_, _, rfl⟩ := hz
          exact ⟨by simp [spongeStepFwdOnTree], fun h => by simp [spongeStepFwdOnTree, h],
            fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, fun _ h => h, rfl⟩
  · simp only [PMF.mem_support_pure_iff] at hz; subst hz
    exact ⟨by simp, id, fun _ h => h, List.mem_of_lookup_eq_some h1, fun _ h => h, rfl⟩

private theorem spongePhase2Blocks_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (cur : R × C) (bs : List R)
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    ((spongePhase2Blocks k padInv cur bs).run st).toOuterMeasure {z | z.2.bad = true} ≤
      (bs.length * (2 * st.table.length + bs.length) : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  induction bs generalizing cur st with
  | nil => simp [spongePhase2Blocks, hs, PMF.toOuterMeasure_pure_apply]
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind, List.length_cons]
    set M' : ℕ := bs.length * (2 * (st.table.length + 1) + bs.length)
    have halg : (2 * st.table.length + 1) + M' =
        (bs.length + 1) * (2 * st.table.length + (bs.length + 1)) := by dsimp [M']; ring
    calc _ ≤ (spongeCoupledFwdStep k padInv (cur.1 + b, cur.2) st).toOuterMeasure
                {z | z.2.bad = true} + (M' : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ :=
          Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
            (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans (by
              simp only [M']; gcongr
              exact (spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hmem).1)
      _ ≤ (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ +
            (M' : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ :=
          add_le_add (spongeFwdStep_bad_le k padInv (cur.1 + b, cur.2) st hs) le_rfl
      _ = ((bs.length + 1) * (2 * st.table.length + (bs.length + 1)) : ℕ) *
            (Fintype.card C : ℝ≥0∞)⁻¹ := by rw [← add_mul, ← Nat.cast_add, halg]

theorem spongePhase2Blocks_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (cur : R × C) (bs : List R)
    (st : SpongeCoupledState M R C k) (x : (R × C) × SpongeCoupledState M R C k)
    (hx : x ∈ ((spongePhase2Blocks k padInv cur bs).run st).support) :
    x.2.table.length ≤ st.table.length + bs.length ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction bs generalizing cur st with
  | nil =>
    simp only [spongePhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx; exact ⟨by simp, id, fun _ h => h, fun _ h => h, rfl⟩
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hrest⟩ := hx
    obtain ⟨hl1, hb1, ht1, _, hc1, hq1⟩ := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy
    obtain ⟨hl2, hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    exact ⟨by simp only [List.length_cons]; omega, fun h => hb2 (hb1 h),
      fun e he => ht2 e (ht1 e he), fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

private theorem spongePhase2All_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (ms : List M) (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    ((spongePhase2All pad k padInv ms).run st).toOuterMeasure {z | z.2.bad = true} ≤
      ((ms.map fun m => (pad m).length + k).sum *
        (2 * st.table.length + (ms.map fun m => (pad m).length + k).sum) : ℕ) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  induction ms generalizing st with
  | nil => simp [spongePhase2All, hs, PMF.toOuterMeasure_pure_apply]
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind,
      List.map_cons, List.sum_cons]
    set c : ℕ := (pad m).length + k
    set r : ℕ := (ms.map fun m => (pad m).length + k).sum
    have hlen : (pad m ++ List.replicate k 0).length = c := by simp [c]
    have halg : c * (2 * st.table.length + c) + r * (2 * (st.table.length + c) + r) =
        (c + r) * (2 * st.table.length + (c + r)) := by ring
    calc _ ≤ ((spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)).run
                st).toOuterMeasure {z | z.2.bad = true} +
              (r * (2 * (st.table.length + c) + r) : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ :=
          Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
            (ih y.2 (Bool.eq_false_iff.mpr hy)).trans (by
              gcongr
              have hg := (spongePhase2Blocks_grow k padInv (0, 0) _ st y hmem).1
              omega)
      _ ≤ (c * (2 * st.table.length + c) : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ +
            (r * (2 * (st.table.length + c) + r) : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ :=
          add_le_add (by
            have hb := spongePhase2Blocks_bad_le k padInv (0, 0) (pad m ++ List.replicate k 0) st hs
            rwa [hlen] at hb) le_rfl
      _ = ((c + r) * (2 * st.table.length + (c + r)) : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
          rw [← add_mul, ← Nat.cast_add, halg]

theorem spongePhase2All_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (ms : List M) (st : SpongeCoupledState M R C k) (x : Unit × SpongeCoupledState M R C k)
    (hx : x ∈ ((spongePhase2All pad k padInv ms).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction ms generalizing st with
  | nil =>
    simp only [spongePhase2All, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx; exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx
    obtain ⟨_, hb1, ht1, hc1, hq1⟩ := spongePhase2Blocks_grow k padInv (0, 0) _ st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

private theorem spongePhase1_P_bad_and_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (p : PermQuery (R × C))
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    (spongePhase1Handler k padInv (.inr (.inr p)) st).toOuterMeasure {z | z.2.bad = true} ≤
        (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ ∧
      ∀ z ∈ (spongePhase1Handler k padInv (.inr (.inr p)) st).support,
        z.2.table.length ≤ st.table.length + 1 ∧ z.2.hQueries = st.hQueries := by
  cases p with
  | forward x =>
    exact ⟨spongeFwdStep_bad_le k padInv x st hs, fun z hz =>
      ⟨(spongeFwdStep_grow k padInv x st z hz).1,
        (spongeFwdStep_grow k padInv x st z hz).2.2.2.2.2⟩⟩
  | inverse y =>
    refine ⟨?_, ?_⟩
    · unfold spongePhase1Handler
      cases hi : invLookup st.table y with
      | some x => simp only [hi]; simp [hs, PMF.toOuterMeasure_pure_apply]
      | none =>
        simp only [hi]
        exact spongeUniformRC_bad_bind_le st.table (fun x => spongeStepInv st x y)
          fun x => by simp [spongeStepInv, hs]
    · intro z hz; unfold spongePhase1Handler at hz
      cases hi : invLookup st.table y <;> simp only [hi] at hz
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
        obtain ⟨_, _, _, _, rfl⟩ := hz; simp [spongeStepInv]
      · simp only [PMF.mem_support_pure_iff] at hz; subst hz; simp

private theorem spongeCoupled_bad_le_aux {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)} {Q : ℕ}
    (hQ : D.CostBounded (spongeRPCost pad k) Q)
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    (spongeCoupledFrom pad k padInv D st).toOuterMeasure {z | z.2.bad = true} ≤
      ((Q + (st.hQueries.map fun m => (pad m).length + k).sum) *
        (2 * st.table.length + Q + (st.hQueries.map fun m => (pad m).length + k).sum) : ℕ) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  induction hQ generalizing st with
  | pure a Q =>
    simp only [spongeCoupledFrom, run_interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      PMF.toOuterMeasure_map_apply]
    exact (spongePhase2All_bad_le pad k padInv st.hQueries st hs).trans (by gcongr <;> omega)
  | liftBind q cont a _ ih =>
    let D1 : ProbOracleComp
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool := query q >>= cont
    have hstep : spongeCoupledFrom pad k padInv D1 st =
        (spongePhase1Handler k padInv q st).bind fun y =>
          spongeCoupledFrom pad k padInv (cont y.1) y.2 := by
      simp [D1, spongeCoupledFrom, PMF.monad_bind_eq_bind, PMF.bind_bind]; rfl
    change (spongeCoupledFrom pad k padInv D1 st).toOuterMeasure {z | z.2.bad = true} ≤ _
    rw [hstep]
    set L : ℕ := (st.hQueries.map fun m => (pad m).length + k).sum
    rcases q with n | (m | p)
    · simp only [spongePhase1Handler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Nat.add_zero]
      refine (Probability.PMF.toOuterMeasure_bind_le_add (ProbComp.unifOracle n) _ ∅ _ _
        fun i _ _ => ih i st hs).trans_eq (by simp [L])
    · simp only [spongeRPCost]
      have hbad0 : (spongePhase1Handler k padInv (.inr (.inl m)) st).toOuterMeasure
          {z | z.2.bad = true} = 0 := by
        unfold spongePhase1Handler; rw [PMF.toOuterMeasure_map_apply]
        have hpre : (fun d : Fin (k + 1) → R => (d, spongeStepH st m d)) ⁻¹'
            {z : (Fin (k + 1) → R) × SpongeCoupledState M R C k | z.2.bad = true} = ∅ := by
          ext d; simp [spongeStepH, hs]
        rw [hpre]; simp
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {z | z.2.bad = true} _ _
        fun y hmem hy => ?_).trans_eq (by rw [hbad0, zero_add])
      simp only [spongePhase1Handler, PMF.mem_support_map_iff] at hmem
      obtain ⟨d, _, rfl⟩ := hmem
      refine (ih d _ (Bool.eq_false_iff.mpr hy)).trans (le_of_eq ?_)
      simp only [spongeStepH, List.map_cons, List.sum_cons]
      congr 1; exact_mod_cast (show (a + ((pad m).length + k + L)) *
        (2 * st.table.length + a + ((pad m).length + k + L)) =
        (a + ((pad m).length + k) + L) *
          (2 * st.table.length + (a + ((pad m).length + k)) + L) by ring)
    · simp only [spongeRPCost]
      obtain ⟨hbad, hgrow⟩ := spongePhase1_P_bad_and_grow k padInv p st hs
      set M' : ℕ := (a + L) * (2 * (st.table.length + 1) + a + L)
      have halg : (2 * st.table.length + 1) + M' =
          (a + 1 + L) * (2 * st.table.length + (a + 1) + L) := by dsimp [M']; ring
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {z | z.2.bad = true} _
        ((M' : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹) fun y hmem hy => ?_).trans
          ((add_le_add hbad le_rfl).trans (by rw [← add_mul, ← Nat.cast_add, halg]))
      obtain ⟨ht, hq⟩ := hgrow y hmem
      exact (ih y.1 y.2 (Bool.eq_false_iff.mpr hy)).trans (by rw [hq]; simp only [M']; gcongr)

/-- Exact quadratic bad-event bound `Q² / |C|` for the two-phase sponge coupling. -/
theorem spongeCoupledRun_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)} {Q : ℕ}
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    (spongeCoupledRun pad k padInv D).toOuterMeasure {z | z.2.bad = true} ≤
      ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have h := spongeCoupled_bad_le_aux pad k padInv hQ spongeCoupledInit rfl
  simpa [spongeCoupledRun, spongeCoupledInit, sq] using h

/-! ### Structural invariants for sponge indifferentiability -/

/-- Structural invariant maintained on good sponge executions (`bad = false`). Tracks both domain
and range uniqueness so that `table` is always a partial bijection. -/
structure SpongeGoodInv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ}
    (pad : M → List R) (st : SpongeCoupledState M R C k) : Prop where
  /-- Recorded table has no duplicate inputs. -/
  table_nodup_dom : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Recorded table has no duplicate outputs (partial bijection). -/
  table_nodup_rng : st.table.Pairwise (fun a b => a.2 ≠ b.2)
  /-- Per-block `F`-cache has no duplicate `(m, j)` keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Initial capacity `0` maps to `(0, [])`. -/
  capTree_zero : st.capTree 0 = some (0, [])
  /-- Every capacity in `capTree` is `0` or a table output capacity. -/
  capTree_dom : ∀ c, (st.capTree c).isSome →
    c = 0 ∨ ∃ p ∈ st.table, let (_, (_, outC)) := p; outC = c
  /-- Every `capTree` entry walks from `(0, 0)` in `table`. -/
  capTree_walk : ∀ c r blks, st.capTree c = some (r, blks) →
    spongeWalk st.table (0, 0) blks = some (r, c)
  /-- Every table transition from a `capTree` node extends `capTree`. -/
  capTree_step : ∀ c r blks b y, st.capTree c = some (r, blks) →
    st.table.lookup (r + b, c) = some y → st.capTree y.2 = some (y.1, blks ++ [b])
  /-- Every completed `(m, j)` sponge position matches `cacheF`. -/
  completed_eq_cache : ∀ m (j : Fin (k + 1)) v,
    spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = some v →
    st.cacheF.lookup (m, j) = some v.1
  /-- Every cached `(m, j)` not yet completed in `table` has `m ∈ hQueries`. -/
  pending_in_hQueries : ∀ m (j : Fin (k + 1)), (st.cacheF.lookup (m, j)).isSome →
    (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone → m ∈ st.hQueries
  /-- Every message in `hQueries` has all `k + 1` output blocks cached in `cacheF`. -/
  hQueries_in_cache : ∀ m ∈ st.hQueries, ∀ j : Fin (k + 1), (st.cacheF.lookup (m, j)).isSome

/-- Number of cached `(m, j)` blocks whose sponge path is not yet completed in `table`. -/
@[expose] def spongePending {M R C : Type} [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C]
    {k : ℕ} (pad : M → List R) (st : SpongeCoupledState M R C k) : ℕ :=
  (st.cacheF.filter fun ((m, j), _) =>
    (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone).length

/-- Pointwise consistency of coupled state `st` with a deterministic primitive `eval`. -/
@[expose] def spongeConsistent {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R)
    (eval : PermQuery (R × C) → R × C) (st : SpongeCoupledState M R C k) : Prop :=
  st.bad = false ∧
  SpongeGoodInv pad st ∧
  (∀ p ∈ st.table, eval (.forward p.1) = p.2) ∧
  (∀ p ∈ st.cacheF, let ((m, j), r) := p; spongeEval (fun x => eval (.forward x)) pad k m j = r)

theorem spongeGoodInv_init {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R) (hpad : IsSpongePadding pad) :
    SpongeGoodInv pad (spongeCoupledInit (M := M) (R := R) (C := C) (k := k)) where
  table_nodup_dom := List.Pairwise.nil
  table_nodup_rng := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  capTree_zero := by simp [spongeCoupledInit]
  capTree_dom c hc := by
    simp only [spongeCoupledInit] at hc
    by_cases h : c = 0
    · exact Or.inl h
    · simp [h] at hc
  capTree_walk c r blks hc := by
    simp only [spongeCoupledInit] at hc
    split_ifs at hc with h
    · cases hc; subst h; rfl
  capTree_step _ _ _ _ _ _ hl := by simp [spongeCoupledInit] at hl
  completed_eq_cache m j v hw := by
    cases h : pad m with
    | nil => exact absurd h (hpad.ne_nil m)
    | cons b bs => simp [spongeCoupledInit, h, spongeWalk] at hw
  pending_in_hQueries _ _ hc _ := by simp [spongeCoupledInit] at hc
  hQueries_in_cache _ hm := by simp [spongeCoupledInit] at hm

theorem spongeGoodInv_walk_capTree {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {blks : List R} {v : R × C} (hw : spongeWalk st.table (0, 0) blks = some v) :
    st.capTree v.2 = some (v.1, blks) := by
  induction blks using List.reverseRecOn generalizing v with
  | nil => simp only [spongeWalk, Option.some.injEq] at hw; subst hw; exact hinv.capTree_zero
  | append_singleton a b ih =>
    rw [spongeWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    exact hinv.capTree_step u.2 u.1 a b v (ih hu) hl

private theorem spongeFresh_capTree_none {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {c : C} (hfresh : ¬spongeTouchedCap st.table c) : st.capTree c = none := by
  cases h : st.capTree c with
  | none => rfl
  | some _ =>
    rcases hinv.capTree_dom c (by simp [h]) with rfl | ⟨q, hq, hqeq⟩
    · exact absurd rfl fun h => hfresh (Or.inl h)
    · exact absurd (by simpa using hqeq : q.2.2 = c) fun h => hfresh (Or.inr ⟨q, hq, Or.inr h⟩)

theorem spongeWalk_cons_fwd {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table y.2)
    {blks : List R} {v : R × C} (hw : spongeWalk ((x, y) :: st.table) (0, 0) blks = some v) :
    spongeWalk st.table (0, 0) blks = some v ∨
      (∃ prevR pref, st.capTree x.2 = some (prevR, pref) ∧
        blks = pref ++ [-prevR + x.1] ∧ v = y) := by
  have hy_dom : ∀ q ∈ st.table, q.1.2 ≠ y.2 := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inl h⟩)
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [spongeWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    rcases ih hu with huold | ⟨prevR, pref, htx, rfl, huy⟩
    · by_cases heq : (u.1 + b, u.2) = x
      · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
        have hb : b = -u.1 + x.1 := by rw [← hr, neg_add_cancel_left]
        simp only [heq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
        exact Or.inr ⟨u.1, a, hc ▸ spongeGoodInv_walk_capTree hinv huold, by rw [hb], hl.symm⟩
      · have hbeq : ((u.1 + b, u.2) == x) = false := beq_eq_false_iff_ne.mpr heq
        simp only [List.lookup_cons, hbeq] at hl
        exact Or.inl (by rw [spongeWalk_concat, huold]; exact hl)
    · rw [huy] at hl
      by_cases heq : (y.1 + b, y.2) = x
      · exfalso; have hc : x.2 = y.2 := (Prod.mk.inj heq).2.symm
        rw [hc, hy_tree] at htx; cases htx
      · have hbeq : ((y.1 + b, y.2) == x) = false := beq_eq_false_iff_ne.mpr heq
        simp only [List.lookup_cons, hbeq] at hl
        exact absurd rfl (hy_dom _ (List.mem_of_lookup_eq_some hl))

theorem spongeWalk_cons_inv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table x.2) (blks : List R) :
    spongeWalk ((x, y) :: st.table) (0, 0) blks = spongeWalk st.table (0, 0) blks := by
  induction blks using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih =>
    rw [spongeWalk_concat, spongeWalk_concat, ih]
    cases hw : spongeWalk st.table (0, 0) a with
    | none => rfl
    | some u =>
      have hne : (u.1 + b, u.2) ≠ x := fun heq => by
        have hc : u.2 = x.2 := (Prod.mk.inj heq).2
        have hct := spongeGoodInv_walk_capTree hinv hw
        rcases hinv.capTree_dom u.2 (by simp [hct]) with h0 | ⟨q, hq, hqc⟩
        · exact hfresh (Or.inl (hc.symm.trans h0))
        · exact hfresh (Or.inr ⟨q, hq, Or.inr ((by simpa using hqc : q.2.2 = u.2).trans hc)⟩)
      simp only [Option.bind_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]

private theorem spongeGoodInv_fwd_tree_walk {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    (capTree' : C → Option (R × List R))
    (hcap_eq : capTree' = match st.capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
      | none => st.capTree) :
    capTree' 0 = some (0, []) ∧
      (∀ c, (capTree' c).isSome → c = 0 ∨ ∃ p ∈ (x, y) :: st.table, p.2.2 = c) ∧
      (∀ c r blks, capTree' c = some (r, blks) →
        spongeWalk ((x, y) :: st.table) (0, 0) blks = some (r, c)) := by
  have hy_zero : y.2 ≠ 0 := fun h => hfresh (Or.inl h)
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  subst hcap_eq; refine ⟨?_, ?_, ?_⟩
  · cases st.capTree x.2 with
    | none => exact hinv.capTree_zero
    | some _ => simp [spongeUpdateCapTree, hy_tree, Function.update_of_ne hy_zero.symm,
        hinv.capTree_zero]
  · intro c hc; cases hct : st.capTree x.2 with
    | none => simp only [hct] at hc; exact (hinv.capTree_dom c hc).imp id fun ⟨q, hq, h⟩ =>
        ⟨q, List.mem_cons_of_mem _ hq, h⟩
    | some _ =>
      simp only [hct, spongeUpdateCapTree, hy_tree] at hc
      by_cases hcy : c = y.2
      · exact Or.inr ⟨(x, y), List.mem_cons_self, hcy.symm⟩
      · rw [Function.update_of_ne hcy] at hc
        exact (hinv.capTree_dom c hc).imp id fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩
  · intro c r blks htr; cases hct : st.capTree x.2 with
    | none =>
      simp only [hct] at htr; exact spongeWalk_cons_preserve hx (hinv.capTree_walk _ _ _ htr)
    | some pair =>
      rcases pair with ⟨prevR, pref⟩; simp only [hct, spongeUpdateCapTree, hy_tree] at htr
      by_cases hcy : c = y.2
      · subst hcy; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at htr
        obtain ⟨rfl, rfl⟩ := htr
        rw [spongeWalk_concat, spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref hct)]
        simp [add_neg_cancel_left]
      · rw [Function.update_of_ne hcy] at htr
        exact spongeWalk_cons_preserve hx (hinv.capTree_walk c r blks htr)

private theorem spongeGoodInv_fwd_tree_step {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table y.2) (capTree' : C → Option (R × List R))
    (hcap_eq : capTree' = match st.capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
      | none => st.capTree) :
    ∀ c r blks b w, capTree' c = some (r, blks) →
      ((x, y) :: st.table).lookup (r + b, c) = some w →
      capTree' w.2 = some (w.1, blks ++ [b]) := by
  have hy_dom : ∀ q ∈ st.table, q.1.2 ≠ y.2 := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inl h⟩)
  have hy_rng : ∀ q ∈ st.table, q.2.2 ≠ y.2 := fun q hq h => hfresh (Or.inr ⟨q, hq, Or.inr h⟩)
  have hy_tree := spongeFresh_capTree_none hinv hfresh
  subst hcap_eq; intro c r blks b w htr hl
  have hcy : c ≠ y.2 := fun hcy => by
    rw [hcy] at htr hl
    by_cases heq : (r + b, y.2) = x
    · have hxc : x.2 = y.2 := (Prod.mk.inj heq).2.symm
      rw [hxc, hy_tree] at htr; simp [hy_tree] at htr
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr heq] at hl
      exact hy_dom _ (List.mem_of_lookup_eq_some hl) rfl
  have htr0 : st.capTree c = some (r, blks) := by
    cases hct : st.capTree x.2 with
    | none => simpa [hct] using htr
    | some _ => simpa [hct, spongeUpdateCapTree, hy_tree, Function.update_of_ne hcy] using htr
  by_cases heq : (r + b, c) = x
  · obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    have hb : b = -r + x.1 := by rw [← hr, neg_add_cancel_left]
    simp only [heq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
    subst hl; rw [← hc, htr0]; simp [spongeUpdateCapTree, hy_tree, hb]
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr heq] at hl
    have hw0 := hinv.capTree_step c r blks b w htr0 hl
    have hwy : w.2 ≠ y.2 := hy_rng _ (List.mem_of_lookup_eq_some hl)
    cases st.capTree x.2 with
    | none => exact hw0
    | some _ => simp [spongeUpdateCapTree, hy_tree, Function.update_of_ne hwy, hw0]

theorem spongeGoodInv_cons_fwd {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    (cf' : List ((M × Fin (k + 1)) × R)) (capTree' : C → Option (R × List R)) (b' : Bool)
    (hcap_eq : capTree' = match st.capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
      | none => st.capTree)
    (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hcf_old : ∀ mj v, st.cacheF.lookup mj = some v → cf'.lookup mj = some v)
    (hcf_match : ∀ prevR pref m (j : Fin (k + 1)), st.capTree x.2 = some (prevR, pref) →
      spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j) →
      cf'.lookup (m, j) = some y.1)
    (hcf_new : ∀ m (j : Fin (k + 1)), (cf'.lookup (m, j)).isSome →
      (st.cacheF.lookup (m, j)).isSome ∨
        ∃ prevR pref, st.capTree x.2 = some (prevR, pref) ∧
          pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1]) :
    SpongeGoodInv pad
      { st with cacheF := cf', table := (x, y) :: st.table, capTree := capTree', bad := b' } := by
  obtain ⟨ht0, htd, htw⟩ := spongeGoodInv_fwd_tree_walk hinv hx hfresh capTree' hcap_eq
  have hts := spongeGoodInv_fwd_tree_step hinv hfresh capTree' hcap_eq
  refine {
    table_nodup_dom := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hx q hq), hinv.table_nodup_dom⟩
    table_nodup_rng := List.pairwise_cons.mpr
      ⟨fun q hq heq => hfresh (Or.inr ⟨q, hq, Or.inr (congrArg Prod.snd heq).symm⟩),
        hinv.table_nodup_rng⟩
    cacheF_nodup := hcf_nodup, capTree_zero := ht0, capTree_dom := htd
    capTree_walk := htw, capTree_step := hts
    completed_eq_cache := fun m j v hw => by
      rcases spongeWalk_cons_fwd hinv hfresh hw with hold | ⟨prevR, pref, htx, hblks, rfl⟩
      · exact hcf_old (m, j) v.1 (hinv.completed_eq_cache m j v hold)
      · exact hcf_match prevR pref m j htx
          ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mpr hblks.symm)
    pending_in_hQueries := fun m j hlu hnone => by
      rcases hcf_new m j hlu with hold_cf | ⟨prevR, pref, htx, hblks⟩
      · have hold_none : (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone := by
          cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
          | none => rfl
          | some v => simp [spongeWalk_cons_preserve hx hw] at hnone
        exact hinv.pending_in_hQueries m j hold_cf hold_none
      · exfalso
        have hdone : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) =
            some y := by
          rw [hblks, spongeWalk_concat,
            spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref htx)]
          simp [add_neg_cancel_left]
        simp [hdone] at hnone
    hQueries_in_cache := fun m hm j => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hinv.hQueries_in_cache m hm j)
      simp [hcf_old (m, j) v hv]
  }

theorem spongeGoodInv_cons_inv {M R C : Type} [DecidableEq M] [AddGroup R] [Zero C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hy : invLookup st.table y = none) (hfresh : ¬spongeTouchedCap st.table x.2)
    (b' : Bool) :
    SpongeGoodInv pad { st with table := (x, y) :: st.table, bad := b' } := by
  have hx : st.table.lookup x = none :=
    List.lookup_eq_none_of_forall_ne fun q hq heq =>
      hfresh (Or.inr ⟨q, hq, Or.inl (congrArg Prod.snd heq.symm).symm⟩)
  have hwalk := spongeWalk_cons_inv hinv (y := y) hfresh
  refine {
    table_nodup_dom := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hx q hq), hinv.table_nodup_dom⟩
    table_nodup_rng := List.pairwise_cons.mpr
      ⟨fun q hq => (invLookup_eq_none_iff.mp hy q hq).symm, hinv.table_nodup_rng⟩
    cacheF_nodup := hinv.cacheF_nodup, capTree_zero := hinv.capTree_zero
    capTree_dom := fun c hc => (hinv.capTree_dom c hc).imp id fun ⟨q, hq, h⟩ =>
      ⟨q, List.mem_cons_of_mem _ hq, h⟩
    capTree_walk := fun c r blks htr => by rw [hwalk]; exact hinv.capTree_walk c r blks htr
    capTree_step := fun c r blks b w htr hl => by
      have hne : (r + b, c) ≠ x := fun heq => by
        have hc : c = x.2 := (Prod.mk.inj heq).2
        rcases hinv.capTree_dom c (Option.isSome_iff_exists.mpr ⟨_, htr⟩) with h0 | ⟨q, hq, hqc⟩
        · exact hfresh (Or.inl (hc.symm.trans h0))
        · exact hfresh (Or.inr ⟨q, hq, Or.inr ((by simpa using hqc : q.2.2 = c).trans hc)⟩)
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] at hl
      exact hinv.capTree_step c r blks b w htr hl
    completed_eq_cache := fun m j v hw => hinv.completed_eq_cache m j v (by rwa [hwalk] at hw)
    pending_in_hQueries := fun m j hc hn => hinv.pending_in_hQueries m j hc (by rwa [hwalk] at hn)
    hQueries_in_cache := hinv.hQueries_in_cache
  }

theorem spongeInsertMissing_nodup {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) {c : List ((M × Fin (k + 1)) × R)}
    (hnd : c.Pairwise (fun a b => a.1 ≠ b.1)) :
    (spongeInsertMissing m d c).Pairwise (fun a b => a.1 ≠ b.1) := by
  let step := fun (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) =>
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      acc.Pairwise (fun a b => a.1 ≠ b.1) →
        (js.foldl step acc).Pairwise (fun a b => a.1 ≠ b.1) := by
    intro js; induction js with
    | nil => intro _ h; exact h
    | cons j₀ js ih =>
      intro acc hacc; rw [List.foldl_cons]; apply ih; dsimp only [step]
      cases hlu : acc.lookup (m, j₀) with
      | some _ => exact hacc
      | none =>
        exact List.pairwise_cons.mpr
          ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hlu q hq), hacc⟩
  exact hfold (List.finRange (k + 1)) c hnd

theorem spongePhase1_preserves_goodInv_H {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M} (m : M)
    (st : SpongeCoupledState M R C k) (hinv : SpongeGoodInv pad st)
    (d : Fin (k + 1) → R) (st' : SpongeCoupledState M R C k)
    (hmem : (d, st') ∈ (spongePhase1Handler k padInv (.inr (.inl m)) st).support) :
    SpongeGoodInv pad st' := by
  simp only [spongePhase1Handler, PMF.mem_support_map_iff] at hmem
  obtain ⟨d', hd', heq⟩ := hmem; cases heq
  have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
    have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd' j
    simp only [hl, PMF.mem_support_pure_iff] at h; exact h
  obtain ⟨hall, hother, _, _⟩ := spongeInsertMissing_lookup m d st.cacheF hagree
  exact {
    table_nodup_dom := hinv.table_nodup_dom, table_nodup_rng := hinv.table_nodup_rng
    cacheF_nodup := spongeInsertMissing_nodup m d hinv.cacheF_nodup
    capTree_zero := hinv.capTree_zero, capTree_dom := hinv.capTree_dom
    capTree_walk := hinv.capTree_walk, capTree_step := hinv.capTree_step
    completed_eq_cache := fun m' j v hw => by
      dsimp only [spongeStepH] at hw ⊢
      have hold := hinv.completed_eq_cache m' j v hw
      by_cases hmm : m' = m
      · subst hmm; rw [hall j, hagree j v.1 hold]
      · rw [hother m' j hmm]; exact hold
    pending_in_hQueries := fun m' j hlu hn => by
      dsimp only [spongeStepH] at hlu hn ⊢
      by_cases hmm : m' = m
      · subst hmm; exact List.mem_cons_self
      · rw [hother m' j hmm] at hlu
        exact List.mem_cons_of_mem _ (hinv.pending_in_hQueries m' j hlu hn)
    hQueries_in_cache := fun m' hm' j => by
      dsimp only [spongeStepH] at hm' ⊢
      rcases List.mem_cons.mp hm' with rfl | hr
      · simp [hall j]
      · by_cases hmm : m' = m
        · subst hmm; simp [hall j]
        · rw [hother m' j hmm]; exact hinv.hQueries_in_cache m' hr j
  }

private theorem spongeFwdStep_preserves_goodInv_decode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (x : R × C) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) (prevR : R) (pref : List R) (m : M) (j : Fin (k + 1))
    (hl : st.table.lookup x = none) (hct : st.capTree x.2 = some (prevR, pref))
    (hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j))
    (y : R × C) (st' : SpongeCoupledState M R C k)
    (hmem : (y, st') ∈ (spongeCoupledFwdStep k padInv x st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  unfold spongeCoupledFwdStep at hmem; simp only [hl, hct, hdec] at hmem
  cases hc : st.cacheF.lookup (m, j) <;> simp only [hc] at hmem
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
    obtain ⟨yr, _, yc, _, heq⟩ := hmem; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hfr : ¬spongeTouchedCap st.table yc := by
      rw [← spongeTouchedCapBool_eq_true_iff]; simp [spongeStepFwdDecodeMiss, hs] at hs'; simp [hs']
    refine spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr (((m, j), yr) :: st.cacheF) _ _
      (by simp [hct])
      (List.pairwise_cons.mpr
        ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩)
      (fun mj' v hlu => by
        have hne : mj' ≠ (m, j) := fun heq => by rw [heq, hc] at hlu; cases hlu
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]; exact hlu)
      (fun pR pr m' j' h1 h2 => by rw [hct] at h1; cases h1; rw [hdec] at h2; cases h2; simp)
      (fun m' j' hlu => by
        by_cases hmj : (m', j') = (m, j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmj
          exact Or.inr ⟨prevR, pref, hct,
            ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m' j').mp hdec).symm⟩
        · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hmj] at hlu; exact Or.inl hlu)
  · rename_i yr; simp only [PMF.mem_support_map_iff] at hmem
    obtain ⟨yc, _, heq⟩ := hmem; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hfr : ¬spongeTouchedCap st.table yc := by
      rw [← spongeTouchedCapBool_eq_true_iff]; simp [spongeStepFwdOnTree, hs] at hs'; simp [hs']
    exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr st.cacheF _ _
      (by simp [hct]) hinv.cacheF_nodup (fun _ _ h => h)
      (fun pR pr m' j' h1 h2 => by rw [hct] at h1; cases h1; rw [hdec] at h2; cases h2; exact hc)
      (fun _ _ h => Or.inl h)

theorem spongeFwdStep_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (x : R × C) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) (y : R × C) (st' : SpongeCoupledState M R C k)
    (hmem : (y, st') ∈ (spongeCoupledFwdStep k padInv x st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  cases hl : st.table.lookup x with
  | some _ =>
    unfold spongeCoupledFwdStep at hmem; simp only [hl, PMF.mem_support_pure_iff] at hmem
    cases hmem; exact hinv
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      unfold spongeCoupledFwdStep at hmem
      simp only [hl, hct, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
      obtain ⟨yr, _, yc, _, heq⟩ := hmem; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hfr : ¬spongeTouchedCap st.table yc := by
        rw [← spongeTouchedCapBool_eq_true_iff]; simp [spongeStepFwdOffTree, hs] at hs'; simp [hs']
      exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr st.cacheF st.capTree _
        (by simp [hct]) hinv.cacheF_nodup (fun _ _ h => h)
        (fun _ _ _ _ h => by rw [hct] at h; simp at h) (fun _ _ h => Or.inl h)
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      cases hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | some mj =>
        exact spongeFwdStep_preserves_goodInv_decode hpad hpadInv x st hs hinv prevR pref mj.1 mj.2
          hl hct hdec y st' hmem hs'
      | none =>
        unfold spongeCoupledFwdStep at hmem
        simp only [hl, hct, hdec, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
        obtain ⟨yr, _, yc, _, heq⟩ := hmem; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hfr : ¬spongeTouchedCap st.table yc := by
          rw [← spongeTouchedCapBool_eq_true_iff]; simp [spongeStepFwdOnTree, hs] at hs'; simp [hs']
        exact spongeGoodInv_cons_fwd hpad hpadInv hinv hl hfr st.cacheF _ _
          (by simp [hct]) hinv.cacheF_nodup (fun _ _ h => h)
          (fun pR pr m j h1 h2 => by rw [hct] at h1; cases h1; rw [hdec] at h2; cases h2)
          (fun _ _ h => Or.inl h)

theorem spongePhase1_step_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (q : ℕ ⊕ (M ⊕ PermQuery (R × C)))
    (st : SpongeCoupledState M R C k)
    (a : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
    (st' : SpongeCoupledState M R C k)
    (hp : (a, st') ∈ (spongePhase1Handler k padInv q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (m | (x | y))
  · simp only [spongePhase1Handler, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hp
    obtain ⟨_, _, _, rfl⟩ := hp; exact ⟨id, fun _ h => h, fun _ h => h⟩
  · simp only [spongePhase1Handler, PMF.mem_support_map_iff] at hp
    obtain ⟨d, hd, heq⟩ := hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
      simp only [hl, PMF.mem_support_pure_iff] at h; exact h
    exact ⟨id, fun _ h => h, (spongeInsertMissing_lookup m d st.cacheF hagree).2.2.1⟩
  · have hg := spongeFwdStep_grow k padInv x st (a, st') hp
    exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.2.1⟩
  · unfold spongePhase1Handler at hp
    cases hi : invLookup st.table y <;> simp only [hi] at hp
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
      obtain ⟨_, _, _, _, heq⟩ := hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨fun h => by simp [spongeStepInv, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · simp only [PMF.mem_support_pure_iff] at hp; cases hp
      exact ⟨id, fun _ h => h, fun _ h => h⟩

theorem spongeCoupled_run_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (s0 st' : SpongeCoupledState M R C k) (b : Bool)
    (hmem : (b, st') ∈ (spongeCoupledFrom pad k padInv D s0).support) :
    (s0.bad = true → st'.bad = true) ∧
      (∀ e ∈ s0.table, e ∈ st'.table) ∧ (∀ e ∈ s0.cacheF, e ∈ st'.cacheF) := by
  simp only [spongeCoupledFrom, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨out, st₁⟩, h1, ⟨⟨_, st₂⟩, h2, heq⟩⟩ := hmem; cases heq
  have hmon2 := spongePhase2All_mono pad k padInv st₁.hQueries st₁ ((), st₂) h2
  have hmon1 := run_interpret_invariant (spongePhase1Handler k padInv)
    (fun s => (s0.bad = true → s.bad = true) ∧ (∀ e ∈ s0.table, e ∈ s.table) ∧
      (∀ e ∈ s0.cacheF, e ∈ s.cacheF))
    (fun q s ⟨hb, ht, hcf⟩ a s' hp => by
      obtain ⟨hb', ht', hcf'⟩ := spongePhase1_step_mono k padInv q s a s' hp
      exact ⟨fun h => hb' (hb h), fun e he => ht' e (ht e he), fun e he => hcf' e (hcf e he)⟩)
    D s0 ⟨id, fun _ h => h, fun _ h => h⟩ out st₁ h1
  exact ⟨fun h => hmon2.1 (hmon1.1 h), fun e he => hmon2.2.1 e (hmon1.2.1 e he),
    fun e he => hmon2.2.2.1 e (hmon1.2.2 e he)⟩

private theorem spongePhase1_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st)
    (a : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
    (st' : SpongeCoupledState M R C k)
    (hmem : (a, st') ∈ (spongePhase1Handler k padInv q st).support) (hs' : st'.bad = false) :
    SpongeGoodInv pad st' := by
  rcases q with n | (m | (x | y))
  · simp only [spongePhase1Handler, StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem; exact hinv
  · exact spongePhase1_preserves_goodInv_H m st hinv a st' hmem
  · exact spongeFwdStep_preserves_goodInv hpad hpadInv x st hs hinv a st' hmem hs'
  · unfold spongePhase1Handler at hmem
    cases hi : invLookup st.table y <;> simp only [hi] at hmem
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
      obtain ⟨xr, _, xc, _, heq⟩ := hmem; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hfr : ¬spongeTouchedCap st.table xc := by
        rw [← spongeTouchedCapBool_eq_true_iff]; simp [spongeStepInv, hs] at hs'; simp [hs']
      exact spongeGoodInv_cons_inv hinv hi hfr _
    · simp only [PMF.mem_support_pure_iff] at hmem; cases hmem; exact hinv

theorem spongePhase2Blocks_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {pref suf : List R} {cur : R × C} {st : SpongeCoupledState M R C k}
    (hs : st.bad = false) (hinv : SpongeGoodInv pad st)
    (hpref : spongeWalk st.table (0, 0) pref = some cur)
    {x : (R × C) × SpongeCoupledState M R C k}
    (hx : x ∈ ((spongePhase2Blocks k padInv cur suf).run st).support) (hxbad : x.2.bad = false) :
    SpongeGoodInv pad x.2 ∧
      ∀ p, p <+: pref ++ suf → (spongeWalk x.2.table (0, 0) p).isSome := by
  induction suf generalizing pref cur st with
  | nil =>
    simp only [spongePhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx; simp only [List.append_nil]
    refine ⟨hinv, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := hp
    rw [← ht, spongeWalk_append] at hpref
    cases hw : spongeWalk st.table (0, 0) p <;> simp [hw] at hpref ⊢
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx
    have hmon := spongePhase2Blocks_grow k padInv y.1 bs y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
      rw [hmon.2.1 hb] at hxbad; exact Bool.noConfusion hxbad
    have hyinv := spongeFwdStep_preserves_goodInv hpad hpadInv (cur.1 + b, cur.2) st hs hinv
      y.1 y.2 hy1 hybad
    have hgrow := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy1
    have hywalk : spongeWalk y.2.table (0, 0) (pref ++ [b]) = some y.1 := by
      rw [spongeWalk_concat, spongeWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup_dom hpref]
      exact (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup_dom))).mpr
        hgrow.2.2.2.1
    obtain ⟨hxinv, hxpre⟩ := ih hybad hyinv hywalk hy2
    exact ⟨hxinv, fun p hp => hxpre p (by simpa [List.append_assoc] using hp)⟩

private theorem spongePhase2All_preserves_goodInv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (ms : List M) (st : SpongeCoupledState M R C k) (hs : st.bad = false)
    (hinv : SpongeGoodInv pad st) {x : Unit × SpongeCoupledState M R C k}
    (hx : x ∈ ((spongePhase2All pad k padInv ms).run st).support) (hxbad : x.2.bad = false) :
    SpongeGoodInv pad x.2 ∧
      ∀ m ∈ ms, ∀ j : Fin (k + 1),
        (spongeWalk x.2.table (0, 0) (pad m ++ List.replicate j.val 0)).isSome := by
  induction ms generalizing st with
  | nil =>
    simp only [spongePhase2All, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hx
    subst hx; exact ⟨hinv, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy1, hy2⟩ := hx
    have hmon := spongePhase2All_mono pad k padInv ms y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
      rw [hmon.1 hb] at hxbad; exact Bool.noConfusion hxbad
    obtain ⟨hyinv, hypre⟩ := spongePhase2Blocks_preserves_goodInv hpad hpadInv
      (pref := []) (suf := pad m ++ List.replicate k 0) hs hinv rfl hy1 hybad
    obtain ⟨hxinv, hxms⟩ := ih y.2 hybad hyinv hy2
    refine ⟨hxinv, fun m' hm' j => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hrest
    · have hpre : pad m' ++ List.replicate j.val 0 <+: [] ++ (pad m' ++ List.replicate k 0) := by
        use List.replicate (k - j.val) 0
        rw [List.nil_append, List.append_assoc, ← List.replicate_add]
        have hj : j.val + (k - j.val) = k := by omega
        rw [hj]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hypre _ hpre)
      simp [spongeWalk_mono_of_sub hmon.2.1 hxinv.table_nodup_dom hv]
    · exact hxms m' hrest j

/-- Every good final state of `spongeCoupledRun` satisfies `SpongeGoodInv` (so its table is a
partial bijection) and is consistent with every `eval` agreeing with its recorded table on forward
queries. -/
theorem spongeCoupledRun_good_inv_and_done {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    {b : Bool} {st : SpongeCoupledState M R C k}
    (hmem : (b, st) ∈ (spongeCoupledRun pad k padInv D).support) (hbad : st.bad = false) :
    SpongeGoodInv pad st ∧
      ∀ eval : PermQuery (R × C) → R × C,
        (∀ p ∈ st.table, eval (.forward p.1) = p.2) → spongeConsistent pad eval st := by
  simp only [spongeCoupledRun, spongeCoupledFrom, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨out, st₁⟩, h1, ⟨⟨_, st₂⟩, h2, heq⟩⟩ := hmem; cases heq
  have hmon2 := spongePhase2All_mono pad k padInv st₁.hQueries st₁ ((), st₂) h2
  have hb1 : st₁.bad = false := Bool.eq_false_iff.mpr fun hb => by
    rw [hmon2.1 hb] at hbad; exact Bool.noConfusion hbad
  have hinv1 : SpongeGoodInv pad st₁ :=
    (run_interpret_invariant (spongePhase1Handler k padInv)
      (fun s => s.bad = false → SpongeGoodInv pad s)
      (fun q s hs a s' hp hs' => by
        have hsb : s.bad = false := Bool.eq_false_iff.mpr fun hb => by
          rw [(spongePhase1_step_mono k padInv q s a s' hp).1 hb] at hs'
          exact Bool.noConfusion hs'
        exact spongePhase1_preserves_goodInv hpad hpadInv q s hsb (hs hsb) a s' hp hs')
      D spongeCoupledInit (fun _ => spongeGoodInv_init pad hpad) out st₁ h1) hb1
  obtain ⟨hinv2, hdone⟩ := spongePhase2All_preserves_goodInv hpad hpadInv st₁.hQueries st₁
    hb1 hinv1 h2 hbad
  dsimp only at hbad hinv2 hdone
  refine ⟨hinv2, fun eval heval => ⟨hbad, hinv2, heval, fun ⟨⟨m, j⟩, r⟩ hp => ?_⟩⟩
  have hlu := (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv2.cacheF_nodup))).mpr hp
  dsimp only
  cases hw : spongeWalk st₂.table (0, 0) (pad m ++ List.replicate j.val 0) with
  | some v =>
    have hv := hinv2.completed_eq_cache m j v hw
    have hv1 : v.1 = r := Option.some.inj (hv.symm.trans hlu)
    have h0 : (0 : R × C) = (0, 0) := rfl
    rw [spongeEval_eq_absorb_fst, absorb, h0, spongeWalk_eq_some_absorb heval hw, hv1]
  | none =>
    have hmem_q := hinv2.pending_in_hQueries m j (by simp [hlu]) (by simp [hw])
    have hdone_m := hdone m (hmon2.2.2.2 ▸ hmem_q) j
    simp [hw] at hdone_m

end Cslib.Crypto
