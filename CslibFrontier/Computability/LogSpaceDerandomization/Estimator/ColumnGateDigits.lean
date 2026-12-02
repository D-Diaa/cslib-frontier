/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorRow
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductVisit
public import CslibFrontier.Computability.StreamArithmetic.ScoreRank
public import CslibFrontier.Computability.StreamArithmetic.ScoreTerminalTour

/-!
# Digits of an incoming column gate

The incoming gate is a cutoff of the zero-padded rank of auxiliary scores in a
column. The task gate accepts counts of distinct sources at each rounded score.
It can thus use a predecessor count without requiring a bounded support list.
A listed predecessor can also supply its score at the shared cursor and restore
the target cursor using the returned port token.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams Turing.MultiTapeTM Finset NormalizedMoments

/-- Column score digits indexed by predecessors, using zero at a missing position. -/
noncomputable def columnScoreDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (i t : ℕ) : Dig := (pos i).elim zeroDig fun x => read x t

private theorem columnScoreDigits_value {V : Type} {pos : ℕ → Option V} {read : V → ℕ → Dig}
    {score : V → ℝ} (hread : ∀ x, (streamVal fun t => (read x t).val) = score x) (i : ℕ) :
    (streamVal fun t => (columnScoreDigits pos read i t).val) = PosList.guarded pos score i := by
  cases h : pos i with
  | none => simp [columnScoreDigits, PosList.guarded, h, streamVal, zeroDig]
  | some x => simpa only [columnScoreDigits, PosList.guarded, h, Option.elim_some] using hread x

noncomputable section

local instance : Fintype Dig := Fintype.ofFinite Dig

/-- Run one column operand using the reusable visit procedure. A successful visit goes
to the source of the chosen predecessor and returns along its outgoing port. -/
theorem run_columnScoreDigits {V S : Type} {K : ℕ} (pos : ℕ → Option V)
    (read : V → ℕ → Dig) (cursor : S → V)
    (down : ℕ → S → Option (Fin K × S)) (score : ℕ → S → Dig × S)
    (up : Fin K → S → S) (i t : ℕ) (s : S)
    (hdown : (down i s).map (fun (_, z) => cursor z) = pos i)
    (hscore : ∀ z, score t z = (read (cursor z) t, z))
    (hup : ∀ {token z}, down i s = some (token, z) → up token z = s) :
    ((ProductVisit.proc K zeroDig).script ()).run
      (ProductVisit.oracle (fun _ => true) (down i) (fun _ => true) (score t) up) s =
        (columnScoreDigits pos read i t, s) := by
  have h : (pos i).filter (fun _ => true) = pos i := by cases pos i <;> rfl
  simpa only [columnScoreDigits, h, Function.comp_def] using
    ProductVisit.run_portRead zeroDig (pos i) cursor (down i) (fun _ => true)
      (fun z => read z t) (score t) up s hdown (fun {_ z} _ _ => hscore z) hup

end

/-- The gate applied to a rank in the unit interval. -/
def columnGateExpr : NumExpr Unit := .coSwitch (1 / 128) (1 / 64) 0 (.leaf ())

private theorem columnGateExpr_spec {a : Unit → ℝ} (ha : |a ()| ≤ 1) :
    columnGateExpr.Valid a ∧ columnGateExpr.eval a = concreteParams.incomingCutoff (a ()) := by
  have hv : (NumExpr.leaf ()).Valid a := ha
  refine ⟨NumExpr.valid_coSwitch hv (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [columnGateExpr, NumExpr.eval_coSwitch (by norm_num), incomingCutoff,
    concreteParams.τ₀_eq, concreteParams.τ₁_eq]
  norm_num [NumExpr.eval]

/-- The zero-padded rank of the column's score streams. -/
noncomputable def columnRankDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (k count t : ℕ) : Dig :=
  rankDigits k count (columnScoreDigits pos read) t

/-- The rank scan uses normalized column score streams. Each operand answer restores
its shared state, including the no-op between scans. -/
theorem run_columnRankDigits {V S : Type} {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
      fun q => (encPair encNat encNat q).length)
    (pos : ℕ → Option V) (read : V → ℕ → Dig) (k count t : ℕ)
    (oracle : Option (ℕ × ℕ) → S → Dig × S) (s : S)
    (hread : ∀ i j, oracle (some (i, j)) s = (columnScoreDigits pos read i j, s))
    (hnoop : (oracle none s).2 = s) (hnorm : ∀ x, |streamVal fun j => (read x j).val| ≤ 1) :
    ((rankProc encDig hQ k).script (t, count)).run oracle s =
      (columnRankDigits pos read k count t, s) := by
  refine run_rankProc encDig hQ hread hnoop k t count ?_
  rw [abs_of_nonneg Finset.kthLargest_nonneg]
  refine Finset.kthLargest_le (by norm_num) fun i _ => ?_
  cases h : pos i with
  | none => simp [columnScoreDigits, h, streamVal, zeroDig]
  | some x => simpa [columnScoreDigits, h] using (abs_le.mp (hnorm x)).2

/-- The list may omit zero scores and include gaps, as long as it covers every nonzero
score and includes each listed source at most once. -/
theorem columnRankDigits_value {V : Type} {sources : Finset V} {score : V → ℝ}
    {pos : ℕ → Option V} (read : V → ℕ → Dig) {k count : ℕ} (hk : 0 < k)
    (hpos : PosList sources 0 (fun x => defaultEntry (score x)) count pos)
    (hscore : ∀ x, score x ∈ Set.Icc 0 1)
    (hread : ∀ x, (streamVal fun t => (read x t).val) = score x) :
    (streamVal fun t => (columnRankDigits pos read k count t).val) =
      Finset.kthLargest k sources score := by
  let values i := PosList.guarded pos score i
  have vals i : values i ∈ Set.Icc 0 1 := by
    cases h : pos i with
    | none => simp [values, PosList.guarded, h]
    | some x => simpa only [values, PosList.guarded, h, Option.elim_some] using hscore x
  have hnorm i : |streamVal (fun t => (columnScoreDigits pos read i t).val)| ≤ 1 := by
    rw [columnScoreDigits_value hread]
    change |values i| ≤ 1
    rw [abs_of_nonneg (vals i).1]
    exact (vals i).2
  have hstream := streamVal_rankDigits k count (columnScoreDigits pos read) (fun i _ => hnorm i)
  have heq : Finset.kthLargest k sources score =
      Finset.kthLargest k (Finset.range count) values := by
    have he := hpos.kthLargest_eq le_rfl hk (f := fun row => row 0)
      (by simp [defaultEntry])
    simp only [defaultEntry, ↓reduceIte, max_eq_right Finset.kthLargest_nonneg, values] at he ⊢
    exact he
  unfold columnRankDigits
  rw [hstream, heq]
  exact Finset.kthLargest_congr fun i _ => columnScoreDigits_value hread i

/-- Apply the incoming cutoff to a normalized column rank stream. -/
noncomputable def columnGateFromRankDigits (rank : ℕ → Dig) (t : ℕ) : Dig :=
  NumCtx.dig (fun _ => rank) ⟨.main columnGateExpr, t, 0⟩

private theorem columnGateFromRankDigits_value (rank : ℕ → Dig) {z : ℝ} (hz : |z| ≤ 1)
    (hval : (streamVal fun t => (rank t).val) = z) :
    (streamVal fun t => (columnGateFromRankDigits rank t).val) =
      concreteParams.incomingCutoff z := by
  have hnorm : |streamVal fun t => (rank t).val| ≤ 1 := hval.symm ▸ hz
  obtain ⟨hvalid, hcut⟩ := columnGateExpr_spec (a := fun _ =>
    streamVal fun t => (rank t).val) hnorm
  unfold columnGateFromRankDigits
  rw [NumExpr.streamVal_dig _ hvalid, hcut, hval]

/-- Incoming gate digits when a list enumerates the scored predecessors. -/
noncomputable def columnGateDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (k count t : ℕ) : Dig :=
  columnGateFromRankDigits (columnRankDigits pos read k count) t

/-- Applying the incoming cutoff to the column rank gives the gate for the listed sources. -/
theorem columnGateDigits_value {V : Type} {sources : Finset V} {score : V → ℝ}
    {pos : ℕ → Option V} (read : V → ℕ → Dig) {k count : ℕ} (hk : 0 < k)
    (hpos : PosList sources 0 (fun x => defaultEntry (score x)) count pos)
    (hscore : ∀ x, score x ∈ Set.Icc 0 1)
    (hread : ∀ x, (streamVal fun t => (read x t).val) = score x) :
    (streamVal fun t => (columnGateDigits pos read k count t).val) =
      concreteParams.incomingCutoff (Finset.kthLargest k sources score) := by
  refine columnGateFromRankDigits_value _ ?_ (columnRankDigits_value read hk hpos hscore hread)
  rw [abs_of_nonneg Finset.kthLargest_nonneg]
  exact Finset.kthLargest_le (by norm_num) fun x _ => (hscore x).2

/-- The auxiliary table can be read from clamped rows at the same scale used for the other
row functions. Its output ignores the second signal, so clamping that signal is harmless. -/
theorem taskAuxClamped_eq {P : ℕ} [Fact P.Prime] {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} (p : EstimatorParams) (M b : ℕ)
    (τ : RowTask P concreteParams)
    (hb : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ b) (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped) :
    taskTable p B E M τ (fun v _ r => polynomialAuxCutoff4 concreteParams.θ v r) =
      taskClamped p B E M b τ (fun v _ r => polynomialAuxCutoff4 concreteParams.θ v r) := by
  obtain ⟨_, hF⟩ := exists_aux_rowFunction concreteParams
  funext σ x y
  exact taskTable_eq_taskClamped hF (by linarith [concreteParams.θ_pos]) le_rfl
    (by intros; rfl) hb hζ0 hζ1 hE τ σ x y

open Classical in
/-- Projection from final row ports to retained sources preserves the count at each positive
rounded score. The read stream in the bucket is the same on both sides. A port whose value
is zero cannot contribute, even with a noncanonical signed digit stream. -/
theorem card_taskClamped_scoreBucket {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    {N : ℕ} [NeZero N] (Q : PortSystem B E N) (p : EstimatorParams) (τ : RowTask P HP)
    {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (y : ZMod P) (keep : ZMod P → ℕ → ℕ → Bool) (b : ℕ)
    {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip : ℝ} (hH : RowFunction H e g η₀ T R₀ Lip)
    (hkeep : ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ j < groups M,
      (descriptorCandidateRow Q p τ M hcover σ x (keep x)).Tests
        (compatibleCapacity HP.K (groups M)) (fun _ => HP.K) (dyadicFloor p.η (groups M))
        (clampRange b M) j)
    (read : ZMod P → ℕ → Dig) (t : ℕ) {q : ℕ} (hq : 0 < q)
    (hread : ∀ x, streamVal (fun j => (read x j).val) = taskClamped p B E M b τ H σ x y) :
    let port (x : ZMod P) (i : Fin (compatibleCapacity HP.K 1 0)) :=
      (descriptorCandidateRow Q p τ M hcover σ x (keep x)).pos
        (compatibleCapacity HP.K (groups M)) (groups M) i.val
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P HP) σ x}
    #{z ∈ sources ×ˢ univ | port z.1 z.2 = some y ∧ scoreWord (read z.1) t = q} =
      #{x ∈ sources | scoreWord (read x) t = q} := by
  intro port sources
  have hports (x : ZMod P) (hx : x ∈ sources) (hw : scoreWord (read x) t = q) :
      ∃! i, port x i = some y := by
    have hs : taskClamped p B E M b τ H σ x y ≠ 0 := by
      intro hz
      have hzero := scoreWord_eq_zero ((hread x).trans hz) t
      exact hq.ne' (hw.symm.trans hzero)
    exact taskClamped_existsUnique_port Q p τ hcover σ x (keep x) b hH
      (hkeep x (mem_filter.mp hx).2) y hs
  refine card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hm, _, hw⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp hm).1, hw⟩
  · rintro ⟨x, i⟩ hi ⟨x', i'⟩ hi' hxx
    change x = x' at hxx
    subst x'
    obtain ⟨hm, hp, hw⟩ := mem_filter.mp hi
    obtain ⟨_, _, huniq⟩ := hports x (mem_product.mp hm).1 hw
    exact congrArg (Prod.mk x) ((huniq i hp).trans (huniq i' (mem_filter.mp hi').2.1).symm)
  · intro x hx
    obtain ⟨hm, hw⟩ := mem_filter.mp hx
    obtain ⟨i, hi, -⟩ := hports x hm hw
    exact ⟨(x, i), mem_filter.mpr ⟨mem_product.mpr ⟨hm, mem_univ i⟩, hi, hw⟩, rfl⟩

open Classical in
/-- If the terminal program reaches the target exactly from its retained row ports, the
composed tour counts the entire positive bucket of the pre-gate table. The forward score
query must use the same signed-digit stream as the bucket specification. -/
theorem marks_taskClamped_scoreBucket {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    {N : ℕ} [NeZero N] (Q : PortSystem B E N) (p : EstimatorParams) (τ : RowTask P HP)
    {M : ℕ} (hcover : ∀ {m}, m < M → Q.CoversRowsAt m)
    (σ : Environment P 3) (y : ZMod P) (keep : ZMod P → ℕ → ℕ → Bool) (b : ℕ)
    {H : ℝ → ℝ → ℝ → ℝ} {e g η₀ T R₀ Lip : ℝ} (hH : RowFunction H e g η₀ T R₀ Lip)
    (hkeep : ∀ x, τ.frame.X (copyBase P HP) σ x → ∀ j < groups M,
      (descriptorCandidateRow Q p τ M hcover σ x (keep x)).Tests
        (compatibleCapacity HP.K (groups M)) (fun _ => HP.K) (dyadicFloor p.η (groups M))
        (clampRange b M) j)
    {κ ι φ β : Type} (motion : Tour (ZMod P) κ ι φ β)
    {LegalMotion : κ → Prop} {LegalCursor : ZMod P → Prop}
    (hs : motion.Sound LegalMotion LegalCursor) (start : Fin (compatibleCapacity HP.K 1 0) ↪ κ)
    (target : κ) (htarget : LegalMotion target) (hy : LegalCursor y) {h : ℕ}
    (hb : motion.Below h (y, target))
    (read : ZMod P → ℕ → Dig) (readPort : κ → ZMod P → ℕ → Dig) (t : ℕ) {q : ℕ}
    (hq : 0 < q)
    (hread : ∀ x, streamVal (fun j => (read x j).val) = taskClamped p B E M b τ H σ x y) :
    let port (x : ZMod P) (i : Fin (compatibleCapacity HP.K 1 0)) :=
      (descriptorCandidateRow Q p τ M hcover σ x (keep x)).pos
        (compatibleCapacity HP.K (groups M)) (groups M) i.val
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P HP) σ x}
    (∀ x a, LegalMotion a ∧ LegalCursor x ∧ motion.mark a = true ∧ motion.Reach (x, a) (y, target) ↔
      ∃ i, a = start i ∧ x ∈ sources ∧ port x i = some y) →
    (∀ x i, x ∈ sources → port x i = some y → readPort (start i) x = read x) →
    ((ScoreTerminalTour.tour motion t readPort).marks true
      (h + (2 * (t + 5) + 2)) ((q, y), .motion target)).length =
      #{x ∈ sources | scoreWord (read x) t = q} := by
  intro port sources hreach hreadPort
  let ports := {z ∈ sources ×ˢ (univ : Finset (Fin (compatibleCapacity HP.K 1 0))) |
    port z.1 z.2 = some y}
  let toMotion : ZMod P × Fin (compatibleCapacity HP.K 1 0) ↪ ZMod P × κ :=
    ⟨fun (x, i) => (x, start i), by
      rintro ⟨x, i⟩ ⟨z, j⟩ he
      change (x, start i) = (z, start j) at he
      obtain ⟨rfl, hj⟩ := Prod.mk.inj he
      rw [start.injective hj]⟩
  have hm (x : ZMod P) (a : κ) : (x, a) ∈ ports.map toMotion ↔
      LegalMotion a ∧ LegalCursor x ∧ motion.mark a = true ∧ motion.Reach (x, a) (y, target) := by
    rw [hreach, mem_map]
    constructor
    · rintro ⟨⟨z, i⟩, hz, he⟩
      change (z, start i) = (x, a) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hsrc, hport⟩ := mem_filter.mp hz
      exact ⟨i, rfl, (mem_product.mp hsrc).1, hport⟩
    · rintro ⟨i, rfl, hx, hp⟩
      exact ⟨(x, i), mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_univ i⟩, hp⟩, rfl⟩
  rw [ScoreTerminalTour.marks_motion_length motion t readPort hs htarget hy hb _ hm,
    filter_map, card_map]
  have he : (ports.filter fun z => scoreWord (readPort (start z.2) z.1) t = q) =
      ports.filter (fun z => scoreWord (read z.1) t = q) := by
    refine filter_congr fun z hz => ?_
    obtain ⟨hs, hp⟩ := mem_filter.mp hz
    rw [hreadPort z.1 z.2 (mem_product.mp hs).1 hp]
  change (ports.filter fun z => scoreWord (readPort (start z.2) z.1) t = q).card = _
  rw [he]
  simp only [ports, filter_filter]
  exact card_taskClamped_scoreBucket Q p τ hcover σ y keep b hH hkeep read t hq hread

open Classical in
/-- The task's incoming gate uses saturated counts of rounded auxiliary scores before the gate
is applied. The score streams evaluate the clamped rows. -/
theorem taskGateDigits_value {P : ℕ} [Fact P.Prime] {B : HierarchyBase concreteParams}
    {E : ℕ → Estimates P concreteParams} (p : EstimatorParams) (M b : ℕ)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (y : ZMod P)
    (hb : concreteParams.θ + 64 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤
      (2 : ℝ) ^ b) (hζ0 : 0 ≤ p.ζ) (hζ1 : p.ζ ≤ 1) (hE : ∀ m, (E m).Shaped)
    (count : ℕ → ℕ → ℕ) (read : ZMod P → ℕ → Dig) :
    let score x := taskClamped p B E M b τ
      (fun v _ r => polynomialAuxCutoff4 concreteParams.θ v r) σ x y
    let sources : Finset (ZMod P) := {x | τ.frame.X (copyBase P concreteParams) σ x}
    (∀ t q, 0 < q → q ≤ 2 ^ t →
      count t q = min (colCap concreteParams) #{x ∈ sources | scoreWord (read x) t = q}) →
    (∀ x, (streamVal fun t => (read x t).val) = score x) →
    (streamVal fun t =>
      (columnGateFromRankDigits (scoreBucketRankDigit count (colCap concreteParams)) t).val) =
      taskGate p B E M τ σ y := by
  intro score sources hcount hread
  rw [taskGate, taskAuxClamped_eq p M b τ hb hζ0 hζ1 hE, columnGate]
  have hs x : score x ≤ 1 := polynomialAuxCutoff4_le_one _ _ _
  have hval := streamVal_scoreBucketRankDigit sources read colCap_pos count hcount
    (fun x _ => (hread x).trans_le (hs x))
  simp_rw [hread] at hval
  refine columnGateFromRankDigits_value _ ?_ hval
  rw [abs_of_nonneg Finset.kthLargest_nonneg]
  exact Finset.kthLargest_le (by norm_num) fun x _ => hs x

end Matrix.HierarchyParams.H4RankEnvironment
