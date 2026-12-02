/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normalized expressions

Arithmetic expressions all of whose values are in `[-1, 1]`, so that the value of every part is the
value of a stream of signed digits. The digits of an expression are computed by a finite family of
procedures, one for each node. A node is a part of the expression, or one of the streams that occur
inside of a reciprocal. The latter depend on the place of the digit of the reciprocal, their *outer
place*, as in `Cslib.SignedDigitStream.recip64Stream`.

## Main definitions

* `Cslib.StreamArithmetic.NumExpr`: expressions, with their values `NumExpr.eval` and the condition
  `NumExpr.Valid` that they are normalized.
* `Cslib.StreamArithmetic.NumNode`: nodes, with their children `NumNode.child` and their depth
  `NumNode.depth`; the nodes `NumExpr.nodes` of an expression.
* `Cslib.StreamArithmetic.NumCtx`: digits of nodes, with the digits `NumCtx.step` that a request
  asks for and the clock `NumCtx.clock` that pays for saved frames.

## Main results

* `Cslib.StreamArithmetic.NumExpr.abs_eval_le_one`: the values are in `[-1, 1]`.
* `Cslib.StreamArithmetic.NumExpr.finite_nodes`,
  `Cslib.StreamArithmetic.NumExpr.child_mem_nodes`: an expression has finitely many nodes, and they
  are closed under children.
* `Cslib.StreamArithmetic.NumNode.depth_child_lt`: the depth decreases along the children.
-/

public section

namespace Cslib.StreamArithmetic

open Cslib.SignedDigitStream

/-- **Normalized expressions** over leaves `ι`. -/
inductive NumExpr (ι : Type) : Type
  /-- A leaf. -/
  | leaf (i : ι)
  /-- The rational constant `p / q`. -/
  | const (p q : ℕ)
  /-- The negation. -/
  | neg (x : NumExpr ι)
  /-- The scaled sum `2 ^ v / 2 ^ r * (x + y)`. -/
  | add (v r : ℕ) (x y : NumExpr ι)
  /-- The product. -/
  | mul (x y : NumExpr ι)
  /-- The maximum. -/
  | maximum (x y : NumExpr ι)
  /-- The minimum. -/
  | minimum (x y : NumExpr ι)
  /-- The normalized reciprocal `1 / (64 * x)`. -/
  | recip (x : NumExpr ι)

namespace NumExpr

variable {ι : Type}

/-- The value of an expression, from those of the leaves. -/
@[expose] noncomputable def eval (a : ι → ℝ) : NumExpr ι → ℝ
  | leaf i => a i
  | const p q => p / q
  | neg x => -eval a x
  | add v r x y => 2 ^ v / 2 ^ r * (eval a x + eval a y)
  | mul x y => eval a x * eval a y
  | maximum x y => max (eval a x) (eval a y)
  | minimum x y => min (eval a x) (eval a y)
  | recip x => 1 / (64 * eval a x)

/-- **An expression is normalized** for the values `a` of the leaves: the values of all parts are in
`[-1, 1]`, and those of the arguments of reciprocals are in `[1 / 4, 1]`. -/
@[expose] def Valid (a : ι → ℝ) : NumExpr ι → Prop
  | leaf i => |a i| ≤ 1
  | const p q => p ≤ q ∧ 0 < q
  | neg x => Valid a x
  | add v r x y => Valid a x ∧ Valid a y ∧ 1 ≤ r ∧
      |2 ^ v / 2 ^ r * (eval a x + eval a y)| ≤ 1
  | mul x y => Valid a x ∧ Valid a y
  | maximum x y => Valid a x ∧ Valid a y
  | minimum x y => Valid a x ∧ Valid a y
  | recip x => Valid a x ∧ eval a x ∈ Set.Icc (1 / 4 : ℝ) 1

theorem abs_eval_le_one {a : ι → ℝ} : ∀ {e : NumExpr ι}, e.Valid a → |e.eval a| ≤ 1
  | leaf _, h => h
  | const p q, ⟨hp, hq⟩ => by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [eval, abs_of_nonneg (by positivity), div_le_one hq']
    exact_mod_cast hp
  | neg x, h => by
    rw [eval, abs_neg]
    exact abs_eval_le_one (e := x) h
  | add _ _ _ _, ⟨_, _, _, h⟩ => h
  | mul x y, ⟨hx, hy⟩ => by
    rw [eval, abs_mul]
    exact (mul_le_mul (abs_eval_le_one hx) (abs_eval_le_one hy) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  | maximum x y, ⟨hx, hy⟩ =>
    abs_max_le_max_abs_abs.trans (max_le (abs_eval_le_one hx) (abs_eval_le_one hy))
  | minimum x y, ⟨hx, hy⟩ =>
    abs_min_le_max_abs_abs.trans (max_le (abs_eval_le_one hx) (abs_eval_le_one hy))
  | recip x, ⟨_, hlo, hhi⟩ => by
    rw [eval, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith

/-- The average of two normalized expressions is normalized. -/
theorem valid_halfAdd {a : ι → ℝ} {x y : NumExpr ι}
    (hx : x.Valid a) (hy : y.Valid a) : (.add 0 1 x y : NumExpr ι).Valid a := by
  refine ⟨hx, hy, le_rfl, ?_⟩
  rw [pow_zero, pow_one, abs_mul, abs_of_nonneg (by positivity)]
  linarith [abs_add_le (x.eval a) (y.eval a), NumExpr.abs_eval_le_one hx,
    NumExpr.abs_eval_le_one hy]

/-- The height of an expression. A reciprocal has four levels. -/
@[expose] def height : NumExpr ι → ℕ
  | leaf _ => 0
  | const _ _ => 0
  | neg x => height x + 1
  | add _ _ x y => max (height x) (height y) + 1
  | mul x y => max (height x) (height y) + 1
  | maximum x y => max (height x) (height y) + 1
  | minimum x y => max (height x) (height y) + 1
  | recip x => height x + 4

end NumExpr

/-- **Nodes**: an expression, or one of the streams inside of the reciprocal of `x`. -/
inductive NumNode (ι : Type) : Type
  /-- An expression. -/
  | main (e : NumExpr ι)
  /-- The stream `(α + β * e) / 2` (`Cslib.SignedDigitStream.recipHalfStream`). -/
  | half (x : NumExpr ι)
  /-- The product `β * e` (`Cslib.SignedDigitStream.recipProdStream`). -/
  | prod (x : NumExpr ι)
  /-- The coefficient `α` (`Cslib.SignedDigitStream.recipAlpha`). -/
  | alpha (x : NumExpr ι)
  /-- The coefficient `β` (`Cslib.SignedDigitStream.recipBeta`). -/
  | beta (x : NumExpr ι)
  /-- The rest `e` of the stream (`Cslib.SignedDigitStream.suffixStream`). -/
  | suffix (x : NumExpr ι)

namespace NumNode

variable {ι : Type}

/-- The leaf, if a node is one. -/
@[expose] def leaf? : NumNode ι → Option ι
  | main (.leaf i) => some i
  | _ => none

/-- **The children** of a node: a request is for a digit of the child `false` or of the child
`true`. A node with one child has it twice, and leaves and constants have none. -/
@[expose] def child : NumNode ι → Bool → Option (NumNode ι)
  | main (.leaf _), _ => none
  | main (.const _ _), _ => none
  | main (.neg x), _ => some (main x)
  | main (.add _ _ x y), b => some (main (bif b then y else x))
  | main (.mul x y), b => some (main (bif b then y else x))
  | main (.maximum x y), b => some (main (bif b then y else x))
  | main (.minimum x y), b => some (main (bif b then y else x))
  | main (.recip x), _ => some (half x)
  | half x, b => some (bif b then prod x else alpha x)
  | prod x, b => some (bif b then suffix x else beta x)
  | alpha x, _ => some (main x)
  | beta x, _ => some (main x)
  | suffix x, _ => some (main x)

/-- The depth of a node. -/
@[expose] def depth : NumNode ι → ℕ
  | main e => e.height
  | half x => x.height + 3
  | prod x => x.height + 2
  | alpha x => x.height + 1
  | beta x => x.height + 1
  | suffix x => x.height + 1

/-- **The depth decreases** along the children. -/
theorem depth_child_lt {n m : NumNode ι} {b : Bool} (h : n.child b = some m) :
    m.depth < n.depth := by
  rcases n with e | x | x | x | x | x
  · rcases e with i | ⟨p, q⟩ | x | ⟨v, r, x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | x <;>
      simp only [child, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> cases b <;>
      simp only [depth, NumExpr.height, Bool.cond_true, Bool.cond_false] <;> omega
  all_goals
    simp only [child, Option.some.injEq] at h
    subst h
    cases b <;> simp only [depth, Bool.cond_true, Bool.cond_false] <;> omega

/-- The outer place of a child, for a digit at the place `t` with the outer place `k`. -/
@[expose] def outer : NumNode ι → Bool → ℕ → ℕ → ℕ
  | main (.recip _), b, t, _ => bif b then t - 1 else t
  | half _, _, _, k => k
  | prod _, _, _, k => k
  | _, _, _, _ => 0

/-- **The clock** of a digit at the place `t` with the outer place `k`. The coefficients of a
reciprocal read their argument up to the place `recipCutoff k` only, whatever place is asked. -/
@[expose] def clock : NumNode ι → ℕ → ℕ → ℕ
  | main _, t, _ => t
  | half _, t, k => max t k
  | prod _, t, k => max t k
  | alpha _, _, k => recipCutoff k + k / 8
  | beta _, _, k => recipCutoff k + k / 8
  | suffix _, t, _ => t

end NumNode

namespace NumExpr

variable {ι : Type}

/-- **The nodes of an expression.** -/
@[expose] def nodes : NumExpr ι → Set (NumNode ι)
  | leaf i => {.main (leaf i)}
  | const p q => {.main (const p q)}
  | neg x => insert (.main (neg x)) (nodes x)
  | add v r x y => insert (.main (add v r x y)) (nodes x ∪ nodes y)
  | mul x y => insert (.main (mul x y)) (nodes x ∪ nodes y)
  | maximum x y => insert (.main (maximum x y)) (nodes x ∪ nodes y)
  | minimum x y => insert (.main (minimum x y)) (nodes x ∪ nodes y)
  | recip x => {.main (recip x), .half x, .prod x, .alpha x, .beta x, .suffix x} ∪ nodes x

/-- The expression uses constants, leaves and arithmetic without a reciprocal. -/
@[expose] def NoReciprocal : NumExpr ι → Prop
  | .leaf _ | .const _ _ => True
  | .neg x => x.NoReciprocal
  | .add _ _ x y | .mul x y | .maximum x y | .minimum x y =>
    x.NoReciprocal ∧ y.NoReciprocal
  | .recip _ => False

/-- Nodes of a reciprocal-free expression remain reciprocal-free expressions and
have depth at most the height of the root. -/
theorem NoReciprocal.node_main {e : NumExpr ι} (he : e.NoReciprocal)
    {n : NumNode ι} (hn : n ∈ e.nodes) :
    ∃ f : NumExpr ι, n = .main f ∧ f.NoReciprocal ∧ f.height ≤ e.height := by
  induction e with
  | leaf i => exact ⟨.leaf i, Set.mem_singleton_iff.mp hn, he, le_rfl⟩
  | const p q => exact ⟨.const p q, Set.mem_singleton_iff.mp hn, he, le_rfl⟩
  | recip x => exact he.elim
  | neg x ih =>
    rcases (Set.mem_insert_iff.mp hn) with rfl | hn
    · exact ⟨.neg x, rfl, he, le_rfl⟩
    · obtain ⟨f, hf, hfree, hle⟩ := ih he hn
      exact ⟨f, hf, hfree, hle.trans (Nat.le_succ _)⟩
  | add v r x y ihx ihy | mul x y ihx ihy | maximum x y ihx ihy | minimum x y ihx ihy =>
    rcases (Set.mem_insert_iff.mp hn) with rfl | hn
    · exact ⟨_, rfl, he, le_rfl⟩
    · have hxy : x.NoReciprocal ∧ y.NoReciprocal := he
      change _ ∈ x.nodes ∨ _ ∈ y.nodes at hn
      rcases hn with hx | hy
      · obtain ⟨f, hf, hfree, hle⟩ := ihx hxy.1 hx
        exact ⟨f, hf, hfree, hle.trans ((Nat.le_max_left ..).trans (Nat.le_succ _))⟩
      · obtain ⟨f, hf, hfree, hle⟩ := ihy hxy.2 hy
        exact ⟨f, hf, hfree, hle.trans ((Nat.le_max_right ..).trans (Nat.le_succ _))⟩

/-- Reciprocal-free nodes never need an outer digit place. -/
theorem NoReciprocal.outer_eq_zero {e : NumExpr ι} (he : e.NoReciprocal)
    {n : NumNode ι} (hn : n ∈ e.nodes) (slot : Bool) (t outer : ℕ) :
    n.outer slot t outer = 0 := by
  obtain ⟨f, rfl, hf, _⟩ := he.node_main hn
  cases f <;> first | rfl | exact hf.elim

/-- **An expression has finitely many nodes.** -/
theorem finite_nodes : ∀ e : NumExpr ι, e.nodes.Finite
  | leaf _ => Set.finite_singleton _
  | const _ _ => Set.finite_singleton _
  | neg x => (finite_nodes x).insert _
  | add _ _ x y => ((finite_nodes x).union (finite_nodes y)).insert _
  | mul x y => ((finite_nodes x).union (finite_nodes y)).insert _
  | maximum x y => ((finite_nodes x).union (finite_nodes y)).insert _
  | minimum x y => ((finite_nodes x).union (finite_nodes y)).insert _
  | recip x => (Set.toFinite _).union (finite_nodes x)

instance (e : NumExpr ι) : Finite e.nodes := e.finite_nodes

theorem main_mem_nodes (e : NumExpr ι) : .main e ∈ e.nodes := by
  cases e <;> simp [nodes]

/-- **The nodes are closed under children.** -/
theorem child_mem_nodes {e : NumExpr ι} {n m : NumNode ι} {b : Bool} (hn : n ∈ e.nodes)
    (h : n.child b = some m) : m ∈ e.nodes := by
  induction e generalizing n m b with
  | leaf i =>
    obtain rfl : n = _ := hn
    simp [NumNode.child] at h
  | const p q =>
    obtain rfl : n = _ := hn
    simp [NumNode.child] at h
  | neg x ih =>
    rcases hn with rfl | hn
    · simp only [NumNode.child, Option.some.injEq] at h
      subst h
      exact .inr x.main_mem_nodes
    · exact .inr (ih hn h)
  | recip x ih =>
    rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl) | hn
    · simp only [NumNode.child, Option.some.injEq] at h
      subst h
      exact .inl (by simp)
    · simp only [NumNode.child, Option.some.injEq] at h
      subst h
      cases b <;> exact .inl (by simp)
    · simp only [NumNode.child, Option.some.injEq] at h
      subst h
      cases b <;> exact .inl (by simp)
    all_goals
      first
      | exact .inr (ih hn h)
      | (simp only [NumNode.child, Option.some.injEq] at h
         subst h
         exact .inr x.main_mem_nodes)
  | add v r x y ihx ihy | mul x y ihx ihy | maximum x y ihx ihy | minimum x y ihx ihy =>
    rcases hn with rfl | hn | hn
    · simp only [NumNode.child, Option.some.injEq] at h
      subst h
      cases b
      · exact .inr (.inl x.main_mem_nodes)
      · exact .inr (.inr y.main_mem_nodes)
    · exact .inr (.inl (ihx hn h))
    · exact .inr (.inr (ihy hn h))

end NumExpr

/-- **A digit of a node**: what is known when it is computed. -/
structure NumCtx (ι : Type) : Type where
  /-- The node. -/
  node : NumNode ι
  /-- The place. -/
  place : ℕ
  /-- The outer place, of the streams inside of a reciprocal. -/
  outer : ℕ

namespace NumCtx

variable {ι : Type} (c : NumCtx ι)

/-- **What a request means**: a child and a place. -/
@[expose] def step (q : Bool × ℕ) : Option (NumCtx ι) :=
  (c.node.child q.1).map fun n => ⟨n, q.2, c.node.outer q.1 c.place c.outer⟩

/-- The clock. -/
@[expose] def clock : ℕ := c.node.clock c.place c.outer

theorem depth_step_lt {c c' : NumCtx ι} {q : Bool × ℕ} (h : c.step q = some c') :
    c'.node.depth < c.node.depth := by
  simp only [step, Option.map_eq_some_iff] at h
  obtain ⟨n, hn, rfl⟩ := h
  exact NumNode.depth_child_lt hn

end NumCtx

end Cslib.StreamArithmetic
