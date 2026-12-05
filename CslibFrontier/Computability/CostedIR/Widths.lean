/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CostedIR.Core
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# CostedIR: result sizes, key comparators, the dictionary contract of maps

For the expression language of `CslibFrontier/Computability/CostedIR/Core.lean` this file defines
size bounds on values (`Ty.Fits`, `Env.Fits`), the size-honesty condition on interpretations of
atomic operations (`OpsInterp.SizeHonest`), lawful key comparators (`LawfulMapEq`, `LawfulMapOrd`),
and the contract under which the association lists behind `Ty.map` behave as persistent
dictionaries (`MapWellFormed`, `MapEquiv`).

**The map contract.** `Expr.eval` implements `Expr.mGet` and `Expr.mSet` by `mapLookup` and
`mSetVal` on association lists clamped to the capacity of the map type. An update moves the
updated key to the front, so the list itself changes even when the dictionary it represents does
not. Under a key-equality test satisfying `LawfulMapEq`, `mapLookup` and `mSetVal` obey the laws
of a persistent dictionary up to `MapEquiv` (equal lookups): `MapWellFormed.mSetVal` (updates
preserve `MapWellFormed`: at most `cap` entries and pairwise distinct keys), `mapLookup_mSetVal`
(a lookup after an update on any list within capacity), `MapEquiv.length_eq` (equivalent lists
with pairwise distinct keys have equally many entries), and `MapEquiv.mSetVal` (updating
equivalent well-formed maps gives equivalent maps). The order of the list is thus not observable
through the map operations of the language. The empty list is well-formed and, by the first law,
updates keep a list well-formed; a map value that enters through the environment or is returned by
an interpretation need not be, and the laws do not apply to it: at capacity 2 the lists
`[(1, a), (1, b)]` and `[(1, a)]` have equal lookups, but an update of key `2` extends only the
second. An atomic operation (`OpsInterp`), even a size-honest one, receives a map value as its
list and can observe the order. A balanced-tree implementation and downstream WordRAM compilation
in follow-up work (#2205) therefore need one consistent comparator satisfying `LawfulMapOrd` per
map, well-formed map values wherever they enter from outside, and interpretations that respect
`MapEquiv`; its correctness is a statement up to `MapEquiv`, not an equality of lists.

**Scope note.** `Expr.fits_eval_at` bounds the bit width of the evaluated result of an expression,
as measured by `Ty.Fits`: the bit length of natural numbers, the bit length of list and map entry
counts together with component bounds, and `S.words` on base sorts. Using `RAM.bitLength l.length`
keeps `W` logarithmic in input lengths (`W = O(log N)`), matching word-RAM word widths rather than
forcing `w ≥ N`. It says nothing about machine registers, about sizes during an execution, or about
memory. `Expr.costAt` is a declared annotation, not a running-time bound; compilation to
`Cslib.WordRAM` is tracked in #2205.

## Main definitions

- `Ty.Fits`, `Env.Fits`: recursive bit-width bounds on values and environments.
- `OpsInterp.SizeHonest`: the size-honesty obligation on interpretations of atomic operations.
- `LawfulMapEq`, `LawfulMapOrd`: lawful key-equality tests and strict total-order comparators.
- `MapWellFormed`, `MapEquiv`: well-formed association lists, and equality of all lookups.

## Main results

- `LawfulMapOrd.nat`: the built-in comparator on `.nat` is lawful.
- `MapWellFormed.mSetVal`, `mapLookup_mSetVal`, `MapEquiv.length_eq`, `MapEquiv.mSetVal`: the
  dictionary laws.
- `Ty.fits_mono`, `Env.fits_mono`, `Env.fits_get`: monotonicity and projection of size bounds;
  `Ty.fits_of_sublist`, `Ty.fits_length`, `Ty.fits_cons`, `Ty.fits_append`, `Ty.fits_take_append`,
  `Ty.fits_foldr_take`, `Ty.fits_mapLookup`, `Ty.fits_mSetVal`: closure of size bounds under
  list and map operations.
- `findWidthAt`, `mapWidthAt`, `foldrWidthAt`, `whileWidthAt`, `Expr.widthAt`: exact dynamic peak
  bit-width annotations that stay `O(log N)` across polynomial-time loops over `O(log N)`-bit
  values.
- `Expr.le_widthAt`, `Expr.widthAt_mono`, `Expr.fits_eval_widthAt`, `Expr.widthAt_le_add_costAt`,
  `Expr.fits_eval_at`, `Expr.costAt_pos`: width soundness and strict positivity of dynamic cost.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Size Bounds on Values and Size-Honest Operations -/

/-- Recursive bit-width bound `W` on a value of type `t`: it bounds `S.words` on `.base`,
`RAM.bitLength` on `.nat`, and `RAM.bitLength l.length` together with component bounds on `.list`
and `.map` (whatever the capacity of the map type). -/
@[expose] def Ty.Fits {B : Type} (S : SortInterp B) (W : ℕ) : (t : Ty B) → t.denote S → Prop
  | .base b, x => S.words b x ≤ W
  | .unit, _ => True
  | .bool, _ => True
  | .nat, n => RAM.bitLength n ≤ W
  | .opt _, none => True
  | .opt t, some a => t.Fits S W a
  | .prod t u, x => t.Fits S W x.1 ∧ u.Fits S W x.2
  | .sum t _, .inl a => t.Fits S W a
  | .sum _ u, .inr b => u.Fits S W b
  | .list t, l => RAM.bitLength l.length ≤ W ∧ ∀ x ∈ l, t.Fits S W x
  | .map _ k v, l => RAM.bitLength l.length ≤ W ∧ ∀ p ∈ l, k.Fits S W p.1 ∧ v.Fits S W p.2

/-- Size bound on an environment: every entry of `ρ` satisfies `Ty.Fits S W`. -/
@[expose] def Env.Fits {B : Type} (S : SortInterp B) (W : ℕ) :
    {Γ : List (Ty B)} → Env S Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => t.Fits S W x ∧ Env.Fits S W ρ

/-- Size-honesty obligation on `OI : OpsInterp S O`: every atomic operation grows `Ty.Fits` by at
most its declared cost annotation `O.cost o`. -/
@[expose] def OpsInterp.SizeHonest {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) : Prop :=
  ∀ o x W, (O.dom o).Fits S W x → (O.cod o).Fits S (W + O.cost o) (OI.eval o x)

/-! ## 2. Lawful Key Comparators (`LawfulMapEq`, `LawfulMapOrd`) -/

/-- Lawful key-equality test on `k.denote S`: `eqE` is a Boolean equivalence relation. -/
structure LawfulMapEq {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {k : Ty B} (eqE : Expr O [k, k] .bool) : Prop where
  /-- Reflexivity of `eqE`. -/
  eq_refl : ∀ x : k.denote S, eqE.eval OI (.cons x (.cons x .nil)) = true
  /-- Symmetry of `eqE`. -/
  eq_symm : ∀ x y : k.denote S,
    eqE.eval OI (.cons x (.cons y .nil)) = eqE.eval OI (.cons y (.cons x .nil))
  /-- Transitivity of `eqE`. -/
  eq_trans : ∀ x y z : k.denote S,
    eqE.eval OI (.cons x (.cons y .nil)) = true →
    eqE.eval OI (.cons y (.cons z .nil)) = true →
    eqE.eval OI (.cons x (.cons z .nil)) = true

/-- Lawful comparator on `k.denote S`: `eqE` is an equivalence relation (`LawfulMapEq`) and `ltE`
is a strict total order modulo `eqE`, as required for balanced-tree map realizations in follow-up
work (#2205). -/
structure LawfulMapOrd {B : Type} {S : SortInterp B} {O : OpSig B}
    (OI : OpsInterp S O) {k : Ty B} (eqE ltE : Expr O [k, k] .bool) : Prop
    extends LawfulMapEq OI eqE where
  /-- Irreflexivity of `ltE`. -/
  lt_irrefl : ∀ x : k.denote S, ltE.eval OI (.cons x (.cons x .nil)) = false
  /-- Transitivity of `ltE`. -/
  lt_trans : ∀ x y z : k.denote S,
    ltE.eval OI (.cons x (.cons y .nil)) = true →
    ltE.eval OI (.cons y (.cons z .nil)) = true →
    ltE.eval OI (.cons x (.cons z .nil)) = true
  /-- Left congruence of `ltE` modulo `eqE`. -/
  lt_congr_left : ∀ x x' y : k.denote S,
    eqE.eval OI (.cons x (.cons x' .nil)) = true →
    ltE.eval OI (.cons x (.cons y .nil)) = ltE.eval OI (.cons x' (.cons y .nil))
  /-- Right congruence of `ltE` modulo `eqE`. -/
  lt_congr_right : ∀ x y y' : k.denote S,
    eqE.eval OI (.cons y (.cons y' .nil)) = true →
    ltE.eval OI (.cons x (.cons y .nil)) = ltE.eval OI (.cons x (.cons y' .nil))
  /-- Trichotomy of `(ltE, eqE)`. -/
  trichotomy : ∀ x y : k.denote S,
    ltE.eval OI (.cons x (.cons y .nil)) = true ∨
    eqE.eval OI (.cons x (.cons y .nil)) = true ∨
    ltE.eval OI (.cons y (.cons x .nil)) = true

/-- The built-in `.nat` map comparator `MapKeyOrd.nat` satisfies `LawfulMapOrd`. -/
theorem LawfulMapOrd.nat {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O) :
    LawfulMapOrd OI (MapKeyOrd.nat O).eqE (MapKeyOrd.nat O).ltE where
  eq_refl x := by simp [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  eq_symm x y := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
    exact Bool.eq_iff_iff.mpr (by simp [eq_comm])
  eq_trans x y z hxy hyz := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  lt_irrefl x := by simp [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get]
  lt_trans x y z hxy hyz := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hxy hyz ⊢
    exact Nat.lt_trans hxy hyz
  lt_congr_left x x' y hxx' := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hxx'
    subst hxx'; rfl
  lt_congr_right x y y' hyy' := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq] at hyy'
    subst hyy'; rfl
  trichotomy x y := by
    simp only [MapKeyOrd.nat, Expr.eval, Expr.v0, Expr.v1, Env.get, decide_eq_true_eq]
    exact Nat.lt_trichotomy x y

/-! ## 3. The Dictionary Contract of Maps (`MapWellFormed`, `MapEquiv`) -/

section MapContract

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}

/-- An association list is a well-formed map of capacity `cap` for the key equality test `eqE`
when it has at most `cap` entries and no two of its entries have matching keys. -/
@[expose] def MapWellFormed (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) : Prop :=
  l.length ≤ cap ∧ l.Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false

/-- Two association lists are equivalent as maps when every lookup gives the same result in both.
The order of the entries and the representatives of the keys may differ. -/
@[expose] def MapEquiv (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (l₁ l₂ : List (k.denote S × v.denote S)) : Prop :=
  ∀ x, mapLookup OI eqE l₁ x = mapLookup OI eqE l₂ x

/-- A lookup in a list with a first entry: that entry if its key matches, the rest otherwise. -/
theorem mapLookup_cons (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (p : k.denote S × v.denote S) (l : List (k.denote S × v.denote S)) (key : k.denote S) :
    mapLookup OI eqE (p :: l) key =
      if eqE.eval OI (.cons p.1 (.cons key .nil)) then some p.2 else mapLookup OI eqE l key := by
  unfold mapLookup
  rw [List.find?_cons]
  cases eqE.eval OI (.cons p.1 (.cons key .nil)) <;> rfl

/-- A lookup succeeds exactly when some entry of the list has a matching key. -/
theorem isSome_mapLookup (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) :
    (mapLookup OI eqE l key).isSome ↔
      ∃ e ∈ l, eqE.eval OI (.cons e.1 (.cons key .nil)) = true := by
  simp only [mapLookup, Option.isSome_map, List.find?_isSome]

/-- The updated list is a sublist of the old list with the new entry put in front. -/
theorem mSetVal_sublist_cons (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S) :
    (mSetVal OI cap eqE l key val).Sublist ((key, val) :: l) := by
  simp only [mSetVal]
  split_ifs
  · exact (List.filter_sublist.trans (List.take_sublist _ _)).cons_cons _
  · exact (List.take_sublist _ _).cons_cons _
  · exact (List.take_sublist _ _).cons _

/-- An updated list has at most `cap` entries, whatever list it was computed from. -/
theorem length_mSetVal_le (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S) :
    (mSetVal OI cap eqE l key val).length ≤ cap := by
  have hcap := List.length_take_le cap l
  simp only [mSetVal]
  split_ifs with h₁ h₂
  · exact Nat.succ_le_of_lt (h₁.trans_le hcap)
  · exact Nat.succ_le_of_lt h₂
  · exact hcap

/-- The update of a list within capacity: a present key is removed and put at the front with the
new value, an absent key is put at the front if there is room, and the list is unchanged
otherwise. -/
theorem mSetVal_of_length_le (OI : OpsInterp S O) {cap : ℕ} (eqE : Expr O [k, k] .bool)
    {l : List (k.denote S × v.denote S)} (h : l.length ≤ cap) (key : k.denote S)
    (val : v.denote S) :
    mSetVal OI cap eqE l key val =
      if (mapLookup OI eqE l key).isSome then
        (key, val) :: l.filter fun e => !(eqE.eval OI (.cons e.1 (.cons key .nil)))
      else if l.length < cap then (key, val) :: l else l := by
  have hiff : (l.filter fun e => !(eqE.eval OI (.cons e.1 (.cons key .nil)))).length < l.length ↔
      (mapLookup OI eqE l key).isSome := by
    rw [List.length_filter_lt_length_iff_exists, isSome_mapLookup]
    simp
  simp only [mSetVal, List.take_of_length_le h, hiff]

variable {OI : OpsInterp S O} {cap : ℕ} {eqE : Expr O [k, k] .bool}

/-- Lookups do not distinguish matching keys. -/
theorem mapLookup_congr (heq : LawfulMapEq OI eqE) {key key' : k.denote S}
    (h : eqE.eval OI (.cons key' (.cons key .nil)) = true) (l : List (k.denote S × v.denote S)) :
    mapLookup OI eqE l key' = mapLookup OI eqE l key := by
  have hp : ∀ a, eqE.eval OI (.cons a (.cons key' .nil)) = eqE.eval OI (.cons a (.cons key .nil)) :=
    fun a => Bool.eq_iff_iff.2 ⟨fun ha => heq.eq_trans _ _ _ ha h,
      fun ha => heq.eq_trans _ _ _ ha ((heq.eq_symm _ _).trans h)⟩
  simp only [mapLookup, hp]

/-- Removing the entries that match `key` does not change the lookup of a key that does not
match `key`. -/
private theorem mapLookup_filter_of_ne (heq : LawfulMapEq OI eqE) {key key' : k.denote S}
    (h : eqE.eval OI (.cons key' (.cons key .nil)) = false) (l : List (k.denote S × v.denote S)) :
    mapLookup OI eqE (l.filter fun e => !(eqE.eval OI (.cons e.1 (.cons key .nil)))) key' =
      mapLookup OI eqE l key' := by
  have hp : ∀ a : k.denote S, eqE.eval OI (.cons a (.cons key' .nil)) = true →
      eqE.eval OI (.cons a (.cons key .nil)) = false := fun a ha =>
    Bool.eq_false_iff.2 fun hk => Bool.false_ne_true
      (h.symm.trans (heq.eq_trans _ _ _ ((heq.eq_symm _ _).trans ha) hk))
  simp only [mapLookup, List.find?_filter]
  congr 2
  funext e
  cases ha : eqE.eval OI (.cons e.1 (.cons key' .nil))
  · simp
  · simp [hp e.1 ha]

/-- **Updates preserve well-formedness.** -/
theorem MapWellFormed.mSetVal {l : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE) (hl : MapWellFormed OI cap eqE l) (key : k.denote S)
    (val : v.denote S) : MapWellFormed OI cap eqE (mSetVal OI cap eqE l key val) := by
  refine ⟨length_mSetVal_le .., ?_⟩
  rw [mSetVal_of_length_le OI eqE hl.1]
  split_ifs with h₁ h₂
  · refine List.pairwise_cons.2 ⟨fun e he => ?_, hl.2.filter _⟩
    rw [heq.eq_symm]
    simpa using (List.mem_filter.1 he).2
  · refine List.pairwise_cons.2 ⟨fun e he => ?_, hl.2⟩
    rw [heq.eq_symm]
    exact Bool.eq_false_iff.2 fun hk => h₁ ((isSome_mapLookup ..).2 ⟨e, he, hk⟩)
  · exact hl.2

/-- **Lookup after update.** On a list within capacity, a key matching the updated key finds the
new value if the key was present or there was room, and nothing otherwise; any other key finds
what it found before. -/
theorem mapLookup_mSetVal {l : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE) (hl : l.length ≤ cap) (key : k.denote S)
    (val : v.denote S) (key' : k.denote S) :
    mapLookup OI eqE (mSetVal OI cap eqE l key val) key' =
      if eqE.eval OI (.cons key' (.cons key .nil)) then
        if (mapLookup OI eqE l key).isSome ∨ l.length < cap then some val else none
      else mapLookup OI eqE l key' := by
  rw [mSetVal_of_length_le OI eqE hl]
  have hk' := heq.eq_symm key key'
  by_cases h₁ : (mapLookup OI eqE l key).isSome
  · simp only [h₁, ↓reduceIte, true_or, mapLookup_cons, hk']
    cases hk : eqE.eval OI (.cons key' (.cons key .nil))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mapLookup_filter_of_ne heq hk l
    · rfl
  · by_cases h₂ : l.length < cap
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, or_true, mapLookup_cons, hk']
    · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, or_self]
      cases hk : eqE.eval OI (.cons key' (.cons key .nil))
      · rfl
      · rw [mapLookup_congr heq hk]
        exact Option.not_isSome_iff_eq_none.1 h₁

/-- Pigeonhole for lists: if no two entries of `l₁` are related by a symmetric and transitive
relation and every entry of `l₁` is related to an entry of `l₂`, then `l₁` is at most as long as
`l₂`. -/
private theorem length_le_of_forall_exists_rel {α : Type} {r : α → α → Bool}
    (hsymm : ∀ a b, r a b = r b a) (htrans : ∀ a b c, r a b = true → r b c = true → r a c = true) :
    ∀ l₁ l₂ : List α, l₁.Pairwise (fun a b => r a b = false) →
      (∀ a ∈ l₁, ∃ b ∈ l₂, r a b = true) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hp, hex => by
    obtain ⟨hpa, hp'⟩ := List.pairwise_cons.1 hp
    have hlt : (l₂.filter fun b => !(r a b)).length < l₂.length :=
      List.length_filter_lt_length_iff_exists.2 (by simpa using hex a List.mem_cons_self)
    refine Nat.succ_le_of_lt ((length_le_of_forall_exists_rel hsymm htrans l₁ _ hp'
      fun a' ha' => ?_).trans_lt hlt)
    obtain ⟨b, hb, hab⟩ := hex a' (List.mem_cons_of_mem _ ha')
    refine ⟨b, List.mem_filter.2 ⟨hb, ?_⟩, hab⟩
    cases hr : r a b
    · rfl
    · exact absurd (htrans a b a' hr ((hsymm b a').trans hab)) (by simp [hpa a' ha'])

/-- Equivalent lists with pairwise distinct keys have equally many entries. -/
theorem MapEquiv.length_eq {l₁ l₂ : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE)
    (h₁ : l₁.Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false)
    (h₂ : l₂.Pairwise fun a b => eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = false)
    (h : MapEquiv OI eqE l₁ l₂) : l₁.length = l₂.length := by
  have key : ∀ l l' : List (k.denote S × v.denote S), MapEquiv OI eqE l l' → ∀ a ∈ l,
      ∃ b ∈ l', eqE.eval OI (.cons a.1 (.cons b.1 .nil)) = true := fun l l' hll a ha => by
    have hs := (isSome_mapLookup OI eqE l a.1).2 ⟨a, ha, heq.eq_refl a.1⟩
    rw [hll a.1] at hs
    obtain ⟨b, hb, hba⟩ := (isSome_mapLookup OI eqE l' a.1).1 hs
    exact ⟨b, hb, (heq.eq_symm _ _).trans hba⟩
  have hle := length_le_of_forall_exists_rel
    (r := fun a b : k.denote S × v.denote S => eqE.eval OI (.cons a.1 (.cons b.1 .nil)))
    (fun a b => heq.eq_symm a.1 b.1) (fun a b c => heq.eq_trans a.1 b.1 c.1)
  exact le_antisymm (hle l₁ l₂ h₁ (key l₁ l₂ h)) (hle l₂ l₁ h₂ (key l₂ l₁ fun x => (h x).symm))

/-- **Updates respect equivalence.** Updating equivalent well-formed maps with the same key and
value gives equivalent maps. -/
theorem MapEquiv.mSetVal {l₁ l₂ : List (k.denote S × v.denote S)}
    (heq : LawfulMapEq OI eqE) (h₁ : MapWellFormed OI cap eqE l₁)
    (h₂ : MapWellFormed OI cap eqE l₂) (h : MapEquiv OI eqE l₁ l₂) (key : k.denote S)
    (val : v.denote S) :
    MapEquiv OI eqE (mSetVal OI cap eqE l₁ key val) (mSetVal OI cap eqE l₂ key val) := by
  have hlen := h.length_eq heq h₁.2 h₂.2
  intro x
  rw [mapLookup_mSetVal heq h₁.1, mapLookup_mSetVal heq h₂.1, h key, h x, hlen]

end MapContract

/-! ## 4. Monotonicity and Closure of Size Bounds -/

/-- Size bounds on values are monotone in the bound `W`. -/
theorem Ty.fits_mono {B : Type} {S : SortInterp B} {W W' : ℕ} (h : W ≤ W') :
    ∀ (t : Ty B) (x : t.denote S), t.Fits S W x → t.Fits S W' x
  | .base _, _, hx => by simp only [Ty.Fits] at hx ⊢; omega
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, _, hx => by simp only [Ty.Fits] at hx ⊢; omega
  | .opt _, none, _ => trivial
  | .opt t, some a, hx => Ty.fits_mono h t a hx
  | .prod t u, x, hx => ⟨Ty.fits_mono h t _ hx.1, Ty.fits_mono h u _ hx.2⟩
  | .sum t _, .inl a, hx => Ty.fits_mono h t a hx
  | .sum _ u, .inr b, hx => Ty.fits_mono h u b hx
  | .list t, l, hx => by
    simp only [Ty.Fits] at hx ⊢
    exact ⟨by omega, fun x hm => Ty.fits_mono h t x (hx.2 x hm)⟩
  | .map _ k v, l, hx => by
    simp only [Ty.Fits] at hx ⊢
    exact ⟨by omega, fun p hp =>
      ⟨Ty.fits_mono h k p.1 (hx.2 p hp).1, Ty.fits_mono h v p.2 (hx.2 p hp).2⟩⟩

/-- Size bounds on environments are monotone in the bound `W`. -/
theorem Env.fits_mono {B : Type} {S : SortInterp B} {W W' : ℕ} (h : W ≤ W') :
    ∀ {Γ : List (Ty B)} (ρ : Env S Γ), Env.Fits S W ρ → Env.Fits S W' ρ
  | _, .nil, _ => trivial
  | _, .cons (t := t) x ρ, hρ => ⟨Ty.fits_mono h t x hρ.1, Env.fits_mono h ρ hρ.2⟩

/-- Looking up any variable in an environment that fits at `W` gives a value that fits at `W`. -/
theorem Env.fits_get {B : Type} {S : SortInterp B} {W : ℕ} :
    ∀ {Γ : List (Ty B)} {t : Ty B} (ρ : Env S Γ) (v : Var Γ t),
      Env.Fits S W ρ → t.Fits S W (ρ.get v)
  | _, _, .cons _ _, .zero, hρ => hρ.1
  | _, _, .cons _ ρ, .succ v, hρ => Env.fits_get ρ v hρ.2

section Closure

variable {B : Type} {S : SortInterp B} {O : OpSig B}

/-- An optional value fits exactly when the value it holds, if any, fits. -/
theorem Ty.fits_opt_iff {t : Ty B} {W : ℕ} {o : Option (t.denote S)} :
    (Ty.opt t).Fits S W o ↔ ∀ a ∈ o, t.Fits S W a := by
  cases o <;> simp [Ty.Fits]

/-- A sublist of a list that fits at `W` fits at `W`. -/
theorem Ty.fits_of_sublist {t : Ty B} {W : ℕ} {l l' : List (t.denote S)} (h : l'.Sublist l)
    (hl : (Ty.list t).Fits S W l) : (Ty.list t).Fits S W l' :=
  ⟨(RAM.bitLength_mono h.length_le).trans hl.1, fun x hx => hl.2 x (h.subset hx)⟩

/-- The number of entries of a list that fits at `W`, as a natural number, fits at `W`. -/
theorem Ty.fits_length {t : Ty B} {W : ℕ} {l : List (t.denote S)} (hl : (Ty.list t).Fits S W l) :
    (Ty.nat).Fits S W l.length :=
  hl.1

/-- Putting an entry that fits at one bound in front of a list that fits at another gives a list
that fits at the larger of the two bounds plus one, `max W₁ W₂ + 1`. -/
theorem Ty.fits_cons {t : Ty B} {W₁ W₂ : ℕ} {x : t.denote S} {l : List (t.denote S)}
    (hx : t.Fits S W₁ x) (hl : (Ty.list t).Fits S W₂ l) :
    (Ty.list t).Fits S (max W₁ W₂ + 1) (x :: l) := by
  have hlen : RAM.bitLength (l.length + 1) ≤ W₂ + 1 := by
    have h := RAM.bitLength_add_le_max l.length 1
    have h1 : RAM.bitLength 1 = 1 := rfl
    have hge : 1 ≤ RAM.bitLength l.length := RAM.one_le_bitLength l.length
    have hl1 := hl.1
    rw [h1] at h
    omega
  refine ⟨by simpa only [List.length_cons] using hlen.trans (by omega), fun y hy => ?_⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact Ty.fits_mono (by omega) _ _ hx
  · exact Ty.fits_mono (by omega) _ _ (hl.2 y hy)

/-- The concatenation of two lists fits at
`max (max W₁ W₂) (RAM.bitLength (l₁.length + l₂.length))`. -/
theorem Ty.fits_append {t : Ty B} {W₁ W₂ : ℕ} {l₁ l₂ : List (t.denote S)}
    (h₁ : (Ty.list t).Fits S W₁ l₁) (h₂ : (Ty.list t).Fits S W₂ l₂) :
    (Ty.list t).Fits S (max (max W₁ W₂) (RAM.bitLength (l₁.length + l₂.length))) (l₁ ++ l₂) := by
  refine ⟨by simpa only [List.length_append] using le_max_right (max W₁ W₂) _, fun y hy => ?_⟩
  rcases List.mem_append.1 hy with h | h
  · exact Ty.fits_mono (by omega) _ _ (h₁.2 y h)
  · exact Ty.fits_mono (by omega) _ _ (h₂.2 y h)

/-- The first `K` entries of the concatenation of two lists fit at
`max (max W₁ W₂) (RAM.bitLength K)`. -/
theorem Ty.fits_take_append {t : Ty B} {W₁ W₂ : ℕ} (K : ℕ) {l₁ l₂ : List (t.denote S)}
    (h₁ : (Ty.list t).Fits S W₁ l₁) (h₂ : (Ty.list t).Fits S W₂ l₂) :
    (Ty.list t).Fits S (max (max W₁ W₂) (RAM.bitLength K)) ((l₁ ++ l₂).take K) := by
  refine ⟨(RAM.bitLength_mono (List.length_take_le K _)).trans (le_max_right _ _), fun y hy => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hy) with h | h
  · exact Ty.fits_mono (by omega) _ _ (h₁.2 y h)
  · exact Ty.fits_mono (by omega) _ _ (h₂.2 y h)

/-- Folding a step over the first `K` entries of a list. Let `max W₁ W₂` be the larger of the
bounds of the list and of the initial value. If the step turns an entry and an accumulator that
both fit at some `A ≥ max W₁ W₂` into an accumulator that fits at `A + D`, then the result fits
at `max W₁ W₂ + K * D`. -/
theorem Ty.fits_foldr_take {t u : Ty B} {W₁ W₂ D : ℕ} (K : ℕ) {l : List (t.denote S)}
    {g : t.denote S → u.denote S → u.denote S} {z : u.denote S}
    (hl : (Ty.list t).Fits S W₁ l) (hz : u.Fits S W₂ z)
    (hg : ∀ x A b, max W₁ W₂ ≤ A → t.Fits S A x → u.Fits S A b → u.Fits S (A + D) (g x b)) :
    u.Fits S (max W₁ W₂ + K * D) ((l.take K).foldr g z) := by
  induction l generalizing K with
  | nil =>
    rw [List.take_nil, List.foldr_nil]
    exact Ty.fits_mono ((le_max_right W₁ W₂).trans (Nat.le_add_right _ _)) _ _ hz
  | cons x l ih =>
    cases K with
    | zero => exact Ty.fits_mono ((le_max_right W₁ W₂).trans (Nat.le_add_right _ _)) _ _ hz
    | succ K =>
      rw [List.take_succ_cons, List.foldr_cons, Nat.succ_mul, ← Nat.add_assoc]
      exact hg x _ _ (Nat.le_add_right _ _)
        (Ty.fits_mono ((le_max_left W₁ W₂).trans (Nat.le_add_right _ _)) _ _
          (hl.2 x List.mem_cons_self))
        (ih K ⟨(RAM.bitLength_mono (Nat.le_succ _)).trans hl.1,
          fun y hy => hl.2 y (List.mem_cons_of_mem _ hy)⟩)

variable {k v : Ty B}

/-- A lookup in an association list fits wherever all values of the list fit. -/
theorem Ty.fits_mapLookup {W : ℕ} (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    {l : List (k.denote S × v.denote S)} (hl : ∀ p ∈ l, v.Fits S W p.2) (key : k.denote S) :
    (Ty.opt v).Fits S W (mapLookup OI eqE l key) := by
  refine Ty.fits_opt_iff.2 fun w hw => ?_
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  exact hl p (List.mem_of_find?_eq_some hp)

/-- Updating a map with a key and a value gives a map that fits at the largest of the bounds of
the map, the key and the value, plus one: `max W₁ (max W₂ W₃) + 1`. -/
theorem Ty.fits_mSetVal {cap W₁ W₂ W₃ : ℕ} (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    {l : List (k.denote S × v.denote S)} {key : k.denote S} {val : v.denote S}
    (hl : (Ty.map cap k v).Fits S W₁ l) (hk : k.Fits S W₂ key) (hv : v.Fits S W₃ val) :
    (Ty.map cap k v).Fits S (max W₁ (max W₂ W₃) + 1) (mSetVal OI cap eqE l key val) :=
  Ty.fits_of_sublist (t := .prod k v) (mSetVal_sublist_cons ..)
    (Ty.fits_mono (by omega) (.list (.prod k v)) _ (Ty.fits_cons (t := .prod k v)
      ⟨Ty.fits_mono (le_max_left W₂ W₃) _ _ hk, Ty.fits_mono (le_max_right W₂ W₃) _ _ hv⟩ hl))

/-! ## 5. Dynamic Peak Bit-Width (`Expr.widthAt`) and Result Size (`Expr.fits_eval_at`) -/

/-- Every expression has strictly positive specialized cost (`1 ≤ e.costAt OI ρ`). -/
theorem Expr.costAt_pos {OI : OpsInterp S O} {Γ : List (Ty B)} {t : Ty B}
    (e : Expr O Γ t) (ρ : Env S Γ) : 1 ≤ e.costAt OI ρ := by
  cases e with
  | nat k | mulK k _ | divK k _ | modK k _ =>
    have := RAM.one_le_bitLength k; simp only [Expr.costAt]; omega
  | _ => simp only [Expr.costAt, mapGetOverhead, mapSetOverhead]; omega

/-- Dynamic peak bit-width of an early-stopping list scan (`findB` / `anyB`): takes the maximum
over inspected elements without accumulating across iterations. -/
@[expose] def findWidthAt {α : Type} (pVal : α → Bool) (pW : ℕ → α → ℕ) (W : ℕ) : List α → ℕ
  | [] => W
  | x :: xs => if pVal x then pW W x else max (pW W x) (findWidthAt pVal pW W xs)

/-- Dynamic peak bit-width of mapping a body over a list (`mapB`): takes the maximum over all
elements without accumulating across iterations. -/
@[expose] def mapWidthAt {α : Type} (fW : ℕ → α → ℕ) (W : ℕ) : List α → ℕ
  | [] => W
  | x :: xs => max (fW W x) (mapWidthAt fW W xs)

/-- Dynamic peak bit-width of a right fold (`foldrB`) threaded along the accumulator trace. -/
@[expose] def foldrWidthAt {α β : Type} (fVal : α → β → β) (fW : ℕ → α → β → ℕ) (W : ℕ) (z : β) :
    List α → ℕ
  | [] => W
  | x :: xs => fW (foldrWidthAt fVal fW W z xs) x (xs.foldr fVal z)

/-- Dynamic peak bit-width of `whileEval` threaded along executed iterations until `none` or `0`. -/
@[expose] def whileWidthAt {α : Type} (sVal : α → Option α) (sW : ℕ → α → ℕ) : ℕ → ℕ → α → ℕ
  | W, 0, _ => W
  | W, n + 1, s =>
      let W₁ := sW W s
      match sVal s with
      | Option.none => W₁
      | Option.some s' => whileWidthAt sVal sW W₁ n s'

/-- Dynamic peak bit-width of evaluating `e` from an environment fitting at `W`. Takes `max` over
computed numeric bit-lengths and list/map lengths rather than summing `Expr.costAt`, so polynomial
loops over `O(log N)`-bit values keep `e.widthAt OI W ρ = O(log N)`. -/
@[expose] def Expr.widthAt (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → ℕ → Env S Γ → ℕ
  | _, _, .var _, W, _ | _, _, .unit, W, _ | _, _, .bool _, W, _ | _, _, .none, W, _ => W
  | _, _, .nil, W, _ | _, _, .mEmpty, W, _ => max W 1
  | _, _, .nat n, W, _ => max W (RAM.bitLength n)
  | _, _, .add a b, W, ρ =>
      max (max (a.widthAt OI W ρ) (b.widthAt OI W ρ))
        (RAM.bitLength (a.eval OI ρ + b.eval OI ρ))
  | _, _, .sub a b, W, ρ | _, _, .lt a b, W, ρ | _, _, .eqN a b, W, ρ | _, _, .and a b, W, ρ
  | _, _, .pair a b, W, ρ | _, _, .take a b, W, ρ =>
      max (a.widthAt OI W ρ) (b.widthAt OI W ρ)
  | _, _, .mulK k a, W, ρ =>
      max (a.widthAt OI W ρ) (max (RAM.bitLength k) (RAM.bitLength (k * a.eval OI ρ)))
  | _, _, .divK k a, W, ρ | _, _, .modK k a, W, ρ =>
      max (a.widthAt OI W ρ) (RAM.bitLength k)
  | _, _, .not a, W, ρ | _, _, .fst a, W, ρ | _, _, .snd a, W, ρ | _, _, .inl a, W, ρ
  | _, _, .inr a, W, ρ | _, _, .some a, W, ρ | _, _, .len a, W, ρ =>
      a.widthAt OI W ρ
  | _, _, .ite c a b, W, ρ =>
      max (c.widthAt OI W ρ) (if c.eval OI ρ then a.widthAt OI W ρ else b.widthAt OI W ρ)
  | _, _, .caseOpt e n s, W, ρ =>
      let W₁ := e.widthAt OI W ρ
      match e.eval OI ρ with
      | Option.none => n.widthAt OI W₁ ρ
      | Option.some x => s.widthAt OI W₁ (.cons x ρ)
  | _, _, .caseSum e l r, W, ρ =>
      let W₁ := e.widthAt OI W ρ
      match e.eval OI ρ with
      | Sum.inl x => l.widthAt OI W₁ (.cons x ρ)
      | Sum.inr y => r.widthAt OI W₁ (.cons y ρ)
  | _, _, .caseList e n c, W, ρ =>
      let W₁ := e.widthAt OI W ρ
      match e.eval OI ρ with
      | [] => n.widthAt OI W₁ ρ
      | x :: tl => c.widthAt OI W₁ (.cons x (.cons tl ρ))
  | _, _, .letE e b, W, ρ =>
      b.widthAt OI (e.widthAt OI W ρ) (.cons (e.eval OI ρ) ρ)
  | _, _, .op o a, W, ρ => a.widthAt OI W ρ + O.cost o
  | _, _, .cons x l, W, ρ =>
      max (max (x.widthAt OI W ρ) (l.widthAt OI W ρ))
        (RAM.bitLength ((l.eval OI ρ).length + 1))
  | _, _, .appendL a b, W, ρ =>
      max (max (a.widthAt OI W ρ) (b.widthAt OI W ρ))
        (RAM.bitLength ((a.eval OI ρ).length + (b.eval OI ρ).length))
  | _, _, .findB l p, W, ρ | _, _, .anyB l p, W, ρ =>
      findWidthAt (fun x => p.eval OI (.cons x ρ)) (fun W' x => p.widthAt OI W' (.cons x ρ))
        (l.widthAt OI W ρ) (l.eval OI ρ)
  | _, _, .mapB l f, W, ρ =>
      mapWidthAt (fun W' x => f.widthAt OI W' (.cons x ρ)) (l.widthAt OI W ρ) (l.eval OI ρ)
  | _, _, .foldrB l z f, W, ρ =>
      foldrWidthAt (fun x acc => f.eval OI (.cons x (.cons acc ρ)))
        (fun W' x acc => f.widthAt OI W' (.cons x (.cons acc ρ)))
        (max (l.widthAt OI W ρ) (z.widthAt OI W ρ)) (z.eval OI ρ) (l.eval OI ρ)
  | _, _, .whileB b init step, W, ρ =>
      whileWidthAt (fun s => step.eval OI (.cons s ρ))
        (fun W' s => step.widthAt OI W' (.cons s ρ))
        (max (b.widthAt OI W ρ) (init.widthAt OI W ρ)) (b.eval OI ρ) (init.eval OI ρ)
  | _, _, .mGet (cap := cap) eqE ltE m key, W, ρ =>
      max (m.widthAt OI W ρ) (key.widthAt OI W ρ) + mapGetOverhead cap eqE.cost ltE.cost
  | _, _, .mSet (cap := cap) eqE ltE m key val, W, ρ =>
      max (max (m.widthAt OI W ρ) (key.widthAt OI W ρ)) (val.widthAt OI W ρ) +
        mapSetOverhead cap eqE.cost ltE.cost

private theorem le_findWidthAt {α : Type} {pVal : α → Bool} {pW : ℕ → α → ℕ}
    (hp : ∀ W x, W ≤ pW W x) (W : ℕ) : ∀ xs, W ≤ findWidthAt pVal pW W xs
  | [] => le_rfl
  | x :: xs => by
    simp only [findWidthAt]
    split
    · exact hp W x
    · exact (hp W x).trans (le_max_left _ _)

private theorem le_mapWidthAt {α : Type} {fW : ℕ → α → ℕ} (hf : ∀ W x, W ≤ fW W x) (W : ℕ) :
    ∀ xs, W ≤ mapWidthAt fW W xs
  | [] => le_rfl
  | x :: _ => (hf W x).trans (le_max_left _ _)

private theorem le_foldrWidthAt {α β : Type} {fVal : α → β → β} {fW : ℕ → α → β → ℕ}
    (hf : ∀ W x acc, W ≤ fW W x acc) (W : ℕ) (z : β) : ∀ xs, W ≤ foldrWidthAt fVal fW W z xs
  | [] => le_rfl
  | x :: xs => (le_foldrWidthAt hf W z xs).trans (hf _ x _)

private theorem le_whileWidthAt {α : Type} {sVal : α → Option α} {sW : ℕ → α → ℕ}
    (hs : ∀ W s, W ≤ sW W s) : ∀ n W s, W ≤ whileWidthAt sVal sW W n s
  | 0, _, _ => le_rfl
  | n + 1, W, s => by
    simp only [whileWidthAt]
    split
    · exact hs W s
    · next s' _ => exact (hs W s).trans (le_whileWidthAt hs n _ s')

/-- Peak bit-width never drops below the starting environment width `W`. -/
theorem Expr.le_widthAt (OI : OpsInterp S O) {Γ : List (Ty B)} {t : Ty B}
    (e : Expr O Γ t) (W : ℕ) (ρ : Env S Γ) : W ≤ e.widthAt OI W ρ := by
  induction e generalizing W with
    simp only [Expr.widthAt]
  | var | unit | bool | none => exact le_rfl
  | nil | mEmpty | nat => exact le_max_left ..
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih W ρ
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | ite _ _ _ ih _ _ =>
    exact (ih W ρ).trans (le_max_left ..)
  | op _ _ ih => exact (ih W ρ).trans (Nat.le_add_right ..)
  | sub _ _ iha _ | lt _ _ iha _ | eqN _ _ iha _ | and _ _ iha _ | pair _ _ iha _
  | take _ _ iha _ =>
    exact (iha W ρ).trans (le_max_left ..)
  | add _ _ iha _ | cons _ _ iha _ | appendL _ _ iha _ =>
    exact ((iha W ρ).trans (le_max_left ..)).trans (le_max_left ..)
  | mGet _ _ _ _ _ _ ihm _ =>
    exact ((ihm W ρ).trans (le_max_left ..)).trans (Nat.le_add_right ..)
  | mSet _ _ _ _ _ _ _ ihm _ _ =>
    exact (((ihm W ρ).trans (le_max_left ..)).trans (le_max_left ..)).trans (Nat.le_add_right ..)
  | letE _ _ ihe ihb => exact (ihe W ρ).trans (ihb _ _)
  | caseOpt e _ _ ihe ihn ihs =>
    cases e.eval OI ρ
    · exact (ihe W ρ).trans (ihn _ ρ)
    · exact (ihe W ρ).trans (ihs _ _)
  | caseSum e _ _ ihe ihl ihr =>
    cases e.eval OI ρ
    · exact (ihe W ρ).trans (ihl _ _)
    · exact (ihe W ρ).trans (ihr _ _)
  | caseList e _ _ ihe ihn ihc =>
    cases e.eval OI ρ
    · exact (ihe W ρ).trans (ihn _ ρ)
    · exact (ihe W ρ).trans (ihc _ _)
  | findB _ _ ihl ihp | anyB _ _ ihl ihp =>
    exact (ihl W ρ).trans (le_findWidthAt (fun W' x => ihp W' (.cons x ρ)) _ _)
  | mapB _ _ ihl ihf =>
    exact (ihl W ρ).trans (le_mapWidthAt (fun W' x => ihf W' (.cons x ρ)) _ _)
  | foldrB _ _ _ ihl _ ihf =>
    exact ((ihl W ρ).trans (le_max_left ..)).trans
      (le_foldrWidthAt (fun W' x acc => ihf W' (.cons x (.cons acc ρ))) _ _ _)
  | whileB _ _ _ ihb _ ihs =>
    exact ((ihb W ρ).trans (le_max_left ..)).trans
      (le_whileWidthAt (fun W' s => ihs W' (.cons s ρ)) _ _ _)

private theorem findWidthAt_mono {α : Type} {pVal : α → Bool} {pW : ℕ → α → ℕ}
    (hmono : ∀ {W₁ W₂} x, W₁ ≤ W₂ → pW W₁ x ≤ pW W₂ x) {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    ∀ xs, findWidthAt pVal pW W₁ xs ≤ findWidthAt pVal pW W₂ xs
  | [] => h
  | x :: xs => by
    simp only [findWidthAt]
    split
    · exact hmono x h
    · exact max_le_max (hmono x h) (findWidthAt_mono hmono h xs)

private theorem mapWidthAt_mono {α : Type} {fW : ℕ → α → ℕ}
    (hmono : ∀ {W₁ W₂} x, W₁ ≤ W₂ → fW W₁ x ≤ fW W₂ x) {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    ∀ xs, mapWidthAt fW W₁ xs ≤ mapWidthAt fW W₂ xs
  | [] => h
  | x :: xs => max_le_max (hmono x h) (mapWidthAt_mono hmono h xs)

private theorem foldrWidthAt_mono {α β : Type} {fVal : α → β → β} {fW : ℕ → α → β → ℕ}
    (hmono : ∀ {W₁ W₂} x acc, W₁ ≤ W₂ → fW W₁ x acc ≤ fW W₂ x acc) {W₁ W₂ : ℕ} (h : W₁ ≤ W₂)
    (z : β) : ∀ xs, foldrWidthAt fVal fW W₁ z xs ≤ foldrWidthAt fVal fW W₂ z xs
  | [] => h
  | x :: xs => hmono x _ (foldrWidthAt_mono hmono h z xs)

private theorem whileWidthAt_mono {α : Type} {sVal : α → Option α} {sW : ℕ → α → ℕ}
    (hmono : ∀ {W₁ W₂} s, W₁ ≤ W₂ → sW W₁ s ≤ sW W₂ s) :
    ∀ n {W₁ W₂} s, W₁ ≤ W₂ → whileWidthAt sVal sW W₁ n s ≤ whileWidthAt sVal sW W₂ n s
  | 0, _, _, _, h => h
  | n + 1, _, _, s, h => by
    simp only [whileWidthAt]
    split
    · exact hmono s h
    · next s' _ => exact whileWidthAt_mono hmono n s' (hmono s h)

/-- `Expr.widthAt` is monotone in the starting environment width `W`. -/
theorem Expr.widthAt_mono (OI : OpsInterp S O) {Γ : List (Ty B)} {t : Ty B}
    (e : Expr O Γ t) {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) (ρ : Env S Γ) :
    e.widthAt OI W₁ ρ ≤ e.widthAt OI W₂ ρ := by
  induction e generalizing W₁ W₂ with
    simp only [Expr.widthAt]
  | var | unit | bool | none => exact h
  | nil | mEmpty | nat => exact max_le_max_right _ h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih h ρ
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih => exact max_le_max_right _ (ih h ρ)
  | op _ _ ih => exact Nat.add_le_add_right (ih h ρ) _
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb =>
    exact max_le_max (iha h ρ) (ihb h ρ)
  | add _ _ iha ihb | cons _ _ iha ihb | appendL _ _ iha ihb =>
    exact max_le_max_right _ (max_le_max (iha h ρ) (ihb h ρ))
  | ite _ _ _ ihc iha ihb =>
    split <;> [exact max_le_max (ihc h ρ) (iha h ρ); exact max_le_max (ihc h ρ) (ihb h ρ)]
  | caseOpt e _ _ ihe ihn ihs =>
    cases e.eval OI ρ <;> [exact ihn (ihe h ρ) ρ; exact ihs (ihe h ρ) _]
  | caseSum e _ _ ihe ihl ihr =>
    cases e.eval OI ρ <;> [exact ihl (ihe h ρ) _; exact ihr (ihe h ρ) _]
  | caseList e _ _ ihe ihn ihc =>
    cases e.eval OI ρ <;> [exact ihn (ihe h ρ) ρ; exact ihc (ihe h ρ) _]
  | letE _ _ ihe ihb => exact ihb (ihe h ρ) _
  | findB _ _ ihl ihp | anyB _ _ ihl ihp =>
    exact findWidthAt_mono (fun x h' => ihp h' (.cons x ρ)) (ihl h ρ) _
  | mapB _ _ ihl ihf =>
    exact mapWidthAt_mono (fun x h' => ihf h' (.cons x ρ)) (ihl h ρ) _
  | foldrB _ _ _ ihl ihz ihf =>
    exact foldrWidthAt_mono (fun x acc h' => ihf h' (.cons x (.cons acc ρ)))
      (max_le_max (ihl h ρ) (ihz h ρ)) _ _
  | whileB _ _ _ ihb ihi ihs =>
    exact whileWidthAt_mono (fun s h' => ihs h' (.cons s ρ)) _ _
      (max_le_max (ihb h ρ) (ihi h ρ))
  | mGet _ _ _ _ _ _ ihm ihk =>
    exact Nat.add_le_add_right (max_le_max (ihm h ρ) (ihk h ρ)) _
  | mSet _ _ _ _ _ _ _ ihm ihk ihv =>
    exact Nat.add_le_add_right (max_le_max (max_le_max (ihm h ρ) (ihk h ρ)) (ihv h ρ)) _

private theorem fits_map_mapWidthAt {t u : Ty B} {fVal : t.denote S → u.denote S}
    {fW : ℕ → t.denote S → ℕ} (hf_le : ∀ W x, W ≤ fW W x) {W : ℕ}
    (hf_fit : ∀ x, t.Fits S W x → u.Fits S (fW W x) (fVal x))
    {xs : List (t.denote S)} (hxs : (Ty.list t).Fits S W xs) :
    (Ty.list u).Fits S (mapWidthAt fW W xs) (xs.map fVal) := by
  have hmem : ∀ y ∈ xs.map fVal, u.Fits S (mapWidthAt fW W xs) y := by
    induction xs with
    | nil => nofun
    | cons x tl ih =>
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Ty.fits_mono (le_max_left _ _) _ _ (hf_fit x (hxs.2 x List.mem_cons_self))
      · exact Ty.fits_mono (le_max_right _ _) _ _
          (ih ⟨(RAM.bitLength_mono (Nat.le_succ _)).trans hxs.1,
            fun z hz => hxs.2 z (List.mem_cons_of_mem _ hz)⟩ y hy)
  exact ⟨by simpa [List.length_map] using hxs.1.trans (le_mapWidthAt hf_le W xs), hmem⟩

private theorem fits_foldr_foldrWidthAt {t u : Ty B}
    {fVal : t.denote S → u.denote S → u.denote S} {fW : ℕ → t.denote S → u.denote S → ℕ}
    (hf_le : ∀ W x acc, W ≤ fW W x acc) {W : ℕ}
    (hf_fit : ∀ W' x acc, W ≤ W' → t.Fits S W' x → u.Fits S W' acc →
      u.Fits S (fW W' x acc) (fVal x acc))
    {z : u.denote S} (hz : u.Fits S W z) :
    ∀ {xs : List (t.denote S)}, (∀ x ∈ xs, t.Fits S W x) →
      u.Fits S (foldrWidthAt fVal fW W z xs) (xs.foldr fVal z)
  | [], _ => hz
  | x :: xs, hxs => by
    have htl := fits_foldr_foldrWidthAt hf_le hf_fit hz
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hWle := le_foldrWidthAt (fVal := fVal) hf_le W z xs
    exact hf_fit _ x _ hWle (Ty.fits_mono hWle _ _ (hxs x List.mem_cons_self)) htl

private theorem fits_while_whileWidthAt {s : Ty B}
    {sVal : s.denote S → Option (s.denote S)} {sW : ℕ → s.denote S → ℕ}
    (hs_le : ∀ W a, W ≤ sW W a) {W₀ : ℕ}
    (hs_fit : ∀ W' a, W₀ ≤ W' → s.Fits S W' a → (Ty.opt s).Fits S (sW W' a) (sVal a)) :
    ∀ n W' a, W₀ ≤ W' → s.Fits S W' a →
      s.Fits S (whileWidthAt sVal sW W' n a) (whileEval sVal n a)
  | 0, _, _, _, ha => ha
  | n + 1, W', a, hW', ha => by
    simp only [whileEval, whileWidthAt]
    have hstep := hs_fit W' a hW' ha
    cases h : sVal a with
    | none => exact Ty.fits_mono (hs_le W' a) _ _ ha
    | some a' =>
      rw [h] at hstep
      exact fits_while_whileWidthAt hs_le hs_fit n _ a' (hW'.trans (hs_le W' a)) hstep

/-- **Peak-width soundness.** Evaluating `e` in an environment that fits at `W`, under a
size-honest `OpsInterp`, produces a value that fits at `e.widthAt OI W ρ`. -/
theorem Expr.fits_eval_widthAt {OI : OpsInterp S O} (hO : OI.SizeHonest)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (W : ℕ) (ρ : Env S Γ) (hρ : Env.Fits S W ρ) :
    t.Fits S (e.widthAt OI W ρ) (e.eval OI ρ) := by
  induction e generalizing W with
    simp only [Expr.widthAt, ↓Expr.eval_mGet, ↓Expr.eval_mSet, Expr.eval]
  | unit | bool | lt | eqN | not | and | none | anyB => trivial
  | nat => exact le_max_right ..
  | nil | mEmpty => exact ⟨by simp [RAM.bitLength], nofun⟩
  | var v => exact Env.fits_get ρ v hρ
  | fst a ih => exact (ih W ρ hρ).1
  | snd a ih => exact (ih W ρ hρ).2
  | inl a ih | inr a ih | some a ih => exact ih W ρ hρ
  | op o a ih => exact hO o _ _ (ih W ρ hρ)
  | pair a b iha ihb =>
    exact ⟨Ty.fits_mono (le_max_left ..) _ _ (iha W ρ hρ),
      Ty.fits_mono (le_max_right ..) _ _ (ihb W ρ hρ)⟩
  | letE e b ihe ihb =>
    exact ihb _ (.cons (e.eval OI ρ) ρ) ⟨ihe W ρ hρ, Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ⟩
  | add a b _ _ => exact le_max_right ..
  | mulK k a _ => exact (le_max_right _ _).trans (le_max_right _ _)
  | sub a _ ih | divK _ a ih | modK _ a ih =>
    exact (RAM.bitLength_mono (by simp [Nat.div_le_self, Nat.mod_le])).trans
      ((ih W ρ hρ).trans (le_max_left ..))
  | len l ih => exact Ty.fits_length (ih W ρ hρ)
  | ite c a b _ iha ihb =>
    split
    · exact Ty.fits_mono (le_max_right ..) _ _ (iha W ρ hρ)
    · exact Ty.fits_mono (le_max_right ..) _ _ (ihb W ρ hρ)
  | caseOpt e n s ihe ihn ihs =>
    have hfe := ihe W ρ hρ
    rcases h : e.eval OI ρ with _ | x <;> rw [h] at hfe <;> dsimp only
    · exact ihn _ ρ (Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ)
    · exact ihs _ (.cons x ρ) ⟨hfe, Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ⟩
  | caseSum e l r ihe ihl ihr =>
    have hfe := ihe W ρ hρ
    rcases h : e.eval OI ρ with x | y <;> rw [h] at hfe <;> dsimp only
    · exact ihl _ (.cons x ρ) ⟨hfe, Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ⟩
    · exact ihr _ (.cons y ρ) ⟨hfe, Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ⟩
  | caseList e n c ihe ihn ihc =>
    have hfe := ihe W ρ hρ
    rcases h : e.eval OI ρ with _ | ⟨x, tl⟩ <;> rw [h] at hfe <;> dsimp only
    · exact ihn _ ρ (Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ)
    · have htl := Ty.fits_of_sublist (List.sublist_cons_self x tl) hfe
      exact ihc _ (.cons x (.cons tl ρ))
        ⟨hfe.2 x List.mem_cons_self, htl, Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ⟩
  | cons x l ihx ihl =>
    refine ⟨by simpa only [List.length_cons] using le_max_right _ _, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Ty.fits_mono ((le_max_left ..).trans (le_max_left ..)) _ _ (ihx W ρ hρ)
    · exact Ty.fits_mono ((le_max_right ..).trans (le_max_left ..)) _ _ ((ihl W ρ hρ).2 y hy)
  | take n l _ ihl =>
    exact Ty.fits_mono (le_max_right ..) _ _
      (Ty.fits_of_sublist (List.take_sublist _ _) (ihl W ρ hρ))
  | appendL a b iha ihb => exact Ty.fits_append (iha W ρ hρ) (ihb W ρ hρ)
  | findB l p ihl _ =>
    exact Ty.fits_opt_iff.2 fun x hx =>
      Ty.fits_mono (le_findWidthAt (fun W' a => p.le_widthAt OI W' (.cons a ρ)) _ _) _ _
        ((ihl W ρ hρ).2 x (List.mem_of_find?_eq_some hx))
  | mapB l f ihl ihf =>
    exact fits_map_mapWidthAt (fun W' x => f.le_widthAt OI W' (.cons x ρ))
      (fun x hx => ihf _ (.cons x ρ) ⟨hx, Env.fits_mono (l.le_widthAt OI W ρ) ρ hρ⟩) (ihl W ρ hρ)
  | foldrB l z f ihl ihz ihf =>
    have hWle : W ≤ max (l.widthAt OI W ρ) (z.widthAt OI W ρ) :=
      (l.le_widthAt OI W ρ).trans (le_max_left ..)
    exact fits_foldr_foldrWidthAt (fun W' x acc => f.le_widthAt OI W' (.cons x (.cons acc ρ)))
      (fun W' x acc hW' hx hacc =>
        ihf W' (.cons x (.cons acc ρ)) ⟨hx, hacc, Env.fits_mono (hWle.trans hW') ρ hρ⟩)
      (Ty.fits_mono (le_max_right ..) _ _ (ihz W ρ hρ))
      (fun x hx => Ty.fits_mono (le_max_left ..) _ _ ((ihl W ρ hρ).2 x hx))
  | whileB b init step ihb ihi ihs =>
    have hWle : W ≤ max (b.widthAt OI W ρ) (init.widthAt OI W ρ) :=
      (b.le_widthAt OI W ρ).trans (le_max_left ..)
    exact fits_while_whileWidthAt (fun W' s => step.le_widthAt OI W' (.cons s ρ))
      (fun W' s hW' hs => ihs W' (.cons s ρ) ⟨hs, Env.fits_mono (hWle.trans hW') ρ hρ⟩)
      _ _ _ le_rfl (Ty.fits_mono (le_max_right ..) _ _ (ihi W ρ hρ))
  | mGet eqE ltE m key _ _ ihm _ =>
    exact Ty.fits_mono ((le_max_left ..).trans (Nat.le_add_right ..)) _ _
      (Ty.fits_mapLookup OI eqE
        (fun p hp => ((ihm W ρ hρ).2 p (List.mem_of_mem_take hp)).2) _)
  | mSet eqE ltE m key val _ _ hm hk hv =>
    have h1 := Ty.fits_mSetVal OI eqE (hm W ρ hρ) (hk W ρ hρ) (hv W ρ hρ)
    exact Ty.fits_mono (by simp only [mapSetOverhead]; omega) _ _ h1

private theorem findWidthAt_le_add_costAt {α : Type} {pVal : α → Bool} {pW : ℕ → α → ℕ}
    {pCost : α → ℕ} (W : ℕ) :
    ∀ xs, (∀ x ∈ xs, pW W x ≤ W + pCost x) →
      findWidthAt pVal pW W xs ≤ W + findCostAt pVal pCost xs
  | [], _ => le_rfl
  | x :: xs, hx => by
    have h1 := hx x List.mem_cons_self
    have h2 := findWidthAt_le_add_costAt (pVal := pVal) W xs
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    simp only [findWidthAt, findCostAt]
    split <;> omega

private theorem mapWidthAt_le_add_costAt {α : Type} {fW : ℕ → α → ℕ} {fCost : α → ℕ} (W : ℕ) :
    ∀ xs, (∀ x ∈ xs, fW W x ≤ W + fCost x) →
      mapWidthAt fW W xs ≤ W + mapCostAt fCost xs
  | [], _ => le_rfl
  | x :: xs, hx => by
    have h1 := hx x List.mem_cons_self
    have h2 := mapWidthAt_le_add_costAt W xs (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    simp only [mapWidthAt, mapCostAt]
    omega

private theorem foldrWidthAt_le_add_costAt {t u : Ty B}
    {fVal : t.denote S → u.denote S → u.denote S} {fW : ℕ → t.denote S → u.denote S → ℕ}
    {fCost : t.denote S → u.denote S → ℕ} {W₀ : ℕ}
    (hle : ∀ W' x acc, W' ≤ fW W' x acc)
    (hfit : ∀ W' x acc, W₀ ≤ W' → t.Fits S W' x → u.Fits S W' acc →
      u.Fits S (fW W' x acc) (fVal x acc))
    (hstep : ∀ W' x acc, W₀ ≤ W' → t.Fits S W' x → u.Fits S W' acc →
      fW W' x acc ≤ W' + fCost x acc)
    {z : u.denote S} (hz : u.Fits S W₀ z) :
    ∀ {xs : List (t.denote S)}, (∀ x ∈ xs, t.Fits S W₀ x) →
      foldrWidthAt fVal fW W₀ z xs ≤ W₀ + foldrCostAt fVal fCost z xs
  | [], _ => le_rfl
  | x :: xs, hxs => by
    have htl := foldrWidthAt_le_add_costAt hle hfit hstep hz
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hge := le_foldrWidthAt (fVal := fVal) hle W₀ z xs
    have hacc := fits_foldr_foldrWidthAt hle hfit hz (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hstep _ x _ hge (Ty.fits_mono hge _ _ (hxs x List.mem_cons_self)) hacc
    simp only [foldrWidthAt, foldrCostAt]
    omega

private theorem whileWidthAt_le_add_costAt {s : Ty B}
    {sVal : s.denote S → Option (s.denote S)} {sW : ℕ → s.denote S → ℕ} {sCost : s.denote S → ℕ}
    {W₀ : ℕ} (hle : ∀ W' a, W' ≤ sW W' a)
    (hfit : ∀ W' a, W₀ ≤ W' → s.Fits S W' a → (Ty.opt s).Fits S (sW W' a) (sVal a))
    (hstep : ∀ W' a, W₀ ≤ W' → s.Fits S W' a → sW W' a ≤ W' + sCost a) :
    ∀ n W' a, W₀ ≤ W' → s.Fits S W' a →
      whileWidthAt sVal sW W' n a ≤ W' + whileCostAt sVal sCost n a
  | 0, _, _, _, _ => le_rfl
  | n + 1, W', a, hW', ha => by
    have h1 := hstep W' a hW' ha
    have hfs := hfit W' a hW' ha
    simp only [whileWidthAt, whileCostAt]
    cases h : sVal a with
    | none => dsimp only; omega
    | some a' =>
      rw [h] at hfs; dsimp only
      have h2 := whileWidthAt_le_add_costAt hle hfit hstep n _ a' (hW'.trans (hle W' a)) hfs
      omega

/-- Dynamic peak bit-width never exceeds `W + e.costAt OI ρ` (provided `e` runs in a size-honest
environment fitting at `W`). -/
theorem Expr.widthAt_le_add_costAt {OI : OpsInterp S O} (hO : OI.SizeHonest)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (W : ℕ) (ρ : Env S Γ) (hρ : Env.Fits S W ρ) :
    e.widthAt OI W ρ ≤ W + e.costAt OI ρ := by
  induction e generalizing W with
    simp only [Expr.widthAt, Expr.costAt]
  | var | unit | bool | none | nil | mEmpty | nat => omega
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih
  | divK _ _ ih | modK _ _ ih | op _ _ ih =>
    have := ih W ρ hρ; omega
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | mGet _ _ _ _ _ _ iha ihb =>
    have := iha W ρ hρ; have := ihb W ρ hρ; omega
  | mSet _ _ _ _ _ _ _ ihm ihk ihv =>
    have := ihm W ρ hρ; have := ihk W ρ hρ; have := ihv W ρ hρ; omega
  | add a b iha ihb =>
    have ha := iha W ρ hρ; have hb := ihb W ρ hρ
    have hfa : RAM.bitLength (a.eval OI ρ) ≤ _ := a.fits_eval_widthAt hO W ρ hρ
    have hfb : RAM.bitLength (b.eval OI ρ) ≤ _ := b.fits_eval_widthAt hO W ρ hρ
    have := RAM.bitLength_add_le_max (a.eval OI ρ) (b.eval OI ρ)
    omega
  | mulK k a ih =>
    have ha := ih W ρ hρ
    have hfa : RAM.bitLength (a.eval OI ρ) ≤ _ := a.fits_eval_widthAt hO W ρ hρ
    have := RAM.bitLength_mul_le k (a.eval OI ρ)
    omega
  | cons x l ihx ihl =>
    have hx := ihx W ρ hρ; have hl := ihl W ρ hρ
    have hfl := (l.fits_eval_widthAt hO W ρ hρ).1
    have hadd := RAM.bitLength_add_le_max (l.eval OI ρ).length 1
    have h1 : RAM.bitLength 1 = 1 := rfl
    have hpos := RAM.one_le_bitLength (l.eval OI ρ).length
    rw [h1] at hadd; omega
  | appendL a b iha ihb =>
    have ha := iha W ρ hρ; have hb := ihb W ρ hρ
    have hfa := (a.fits_eval_widthAt hO W ρ hρ).1
    have hfb := (b.fits_eval_widthAt hO W ρ hρ).1
    have := RAM.bitLength_add_le_max (a.eval OI ρ).length (b.eval OI ρ).length
    omega
  | ite c a b ihc iha ihb =>
    have hc := ihc W ρ hρ; have ha := iha W ρ hρ; have hb := ihb W ρ hρ
    split <;> omega
  | caseOpt e n s ihe ihn ihs =>
    have he := ihe W ρ hρ; have hE := Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ
    have hfe := e.fits_eval_widthAt hO W ρ hρ
    rcases h : e.eval OI ρ with _ | x <;> rw [h] at hfe <;> dsimp only
    · have := ihn _ ρ hE; omega
    · have := ihs _ (.cons x ρ) ⟨hfe, hE⟩; omega
  | caseSum e l r ihe ihl ihr =>
    have he := ihe W ρ hρ; have hE := Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ
    have hfe := e.fits_eval_widthAt hO W ρ hρ
    rcases h : e.eval OI ρ with x | y <;> rw [h] at hfe <;> dsimp only
    · have := ihl _ (.cons x ρ) ⟨hfe, hE⟩; omega
    · have := ihr _ (.cons y ρ) ⟨hfe, hE⟩; omega
  | caseList e n c ihe ihn ihc =>
    have he := ihe W ρ hρ; have hE := Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ
    have hfe := e.fits_eval_widthAt hO W ρ hρ
    rcases h : e.eval OI ρ with _ | ⟨x, tl⟩ <;> rw [h] at hfe <;> dsimp only
    · have := ihn _ ρ hE; omega
    · have htl := Ty.fits_of_sublist (List.sublist_cons_self x tl) hfe
      have := ihc _ (.cons x (.cons tl ρ)) ⟨hfe.2 x List.mem_cons_self, htl, hE⟩; omega
  | letE e b ihe ihb =>
    have he := ihe W ρ hρ
    have hb := ihb _ (.cons (e.eval OI ρ) ρ)
      ⟨e.fits_eval_widthAt hO W ρ hρ, Env.fits_mono (e.le_widthAt OI W ρ) ρ hρ⟩
    omega
  | findB l p ihl ihp | anyB l p ihl ihp =>
    have hl := ihl W ρ hρ; have hfl := l.fits_eval_widthAt hO W ρ hρ
    have hE := Env.fits_mono (l.le_widthAt OI W ρ) ρ hρ
    have := findWidthAt_le_add_costAt (pVal := fun x => p.eval OI (.cons x ρ))
      (pW := fun W' x => p.widthAt OI W' (.cons x ρ))
      (pCost := fun x => p.costAt OI (.cons x ρ)) (l.widthAt OI W ρ) (l.eval OI ρ)
      (fun x hx => ihp _ (.cons x ρ) ⟨hfl.2 x hx, hE⟩)
    omega
  | mapB l f ihl ihf =>
    have hl := ihl W ρ hρ; have hfl := l.fits_eval_widthAt hO W ρ hρ
    have hE := Env.fits_mono (l.le_widthAt OI W ρ) ρ hρ
    have := mapWidthAt_le_add_costAt (fW := fun W' x => f.widthAt OI W' (.cons x ρ))
      (fCost := fun x => f.costAt OI (.cons x ρ)) (l.widthAt OI W ρ) (l.eval OI ρ)
      (fun x hx => ihf _ (.cons x ρ) ⟨hfl.2 x hx, hE⟩)
    omega
  | foldrB l z f ihl ihz ihf =>
    have hl := ihl W ρ hρ; have hz := ihz W ρ hρ
    have hWle : W ≤ max (l.widthAt OI W ρ) (z.widthAt OI W ρ) :=
      (l.le_widthAt OI W ρ).trans (le_max_left ..)
    have hfl := Ty.fits_mono (le_max_left (l.widthAt OI W ρ) (z.widthAt OI W ρ)) _ _
      (l.fits_eval_widthAt hO W ρ hρ)
    have hfz := Ty.fits_mono (le_max_right (l.widthAt OI W ρ) (z.widthAt OI W ρ)) _ _
      (z.fits_eval_widthAt hO W ρ hρ)
    have := foldrWidthAt_le_add_costAt (fVal := fun x acc => f.eval OI (.cons x (.cons acc ρ)))
      (fW := fun W' x acc => f.widthAt OI W' (.cons x (.cons acc ρ)))
      (fCost := fun x acc => f.costAt OI (.cons x (.cons acc ρ)))
      (fun W' x acc => f.le_widthAt OI W' (.cons x (.cons acc ρ)))
      (fun W' x acc hW' hx hacc =>
        f.fits_eval_widthAt hO W' (.cons x (.cons acc ρ))
          ⟨hx, hacc, Env.fits_mono (hWle.trans hW') ρ hρ⟩)
      (fun W' x acc hW' hx hacc =>
        ihf W' (.cons x (.cons acc ρ)) ⟨hx, hacc, Env.fits_mono (hWle.trans hW') ρ hρ⟩)
      hfz (fun x hx => hfl.2 x hx)
    omega
  | whileB b init step ihb ihi ihs =>
    have hb := ihb W ρ hρ; have hi := ihi W ρ hρ
    have hWle : W ≤ max (b.widthAt OI W ρ) (init.widthAt OI W ρ) :=
      (b.le_widthAt OI W ρ).trans (le_max_left ..)
    have hfi := Ty.fits_mono (le_max_right (b.widthAt OI W ρ) (init.widthAt OI W ρ)) _ _
      (init.fits_eval_widthAt hO W ρ hρ)
    have := whileWidthAt_le_add_costAt (sVal := fun s => step.eval OI (.cons s ρ))
      (sW := fun W' s => step.widthAt OI W' (.cons s ρ))
      (sCost := fun s => step.costAt OI (.cons s ρ))
      (fun W' s => step.le_widthAt OI W' (.cons s ρ))
      (fun W' s hW' hs =>
        step.fits_eval_widthAt hO W' (.cons s ρ) ⟨hs, Env.fits_mono (hWle.trans hW') ρ hρ⟩)
      (fun W' s hW' hs => ihs W' (.cons s ρ) ⟨hs, Env.fits_mono (hWle.trans hW') ρ hρ⟩)
      (b.eval OI ρ) _ (init.eval OI ρ) le_rfl hfi
    omega

/-- The size of the result of an expression: evaluating `e` in an environment that fits at `W`,
under a size-honest `OpsInterp`, gives a value that fits at `W + e.costAt OI ρ`. This bounds the
evaluated result as `Ty.Fits` measures it; it is not a statement about machine registers or
about memory. -/
theorem Expr.fits_eval_at {OI : OpsInterp S O} (hO : OI.SizeHonest)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (W : ℕ) (ρ : Env S Γ) (hρ : Env.Fits S W ρ) :
    t.Fits S (W + e.costAt OI ρ) (e.eval OI ρ) :=
  Ty.fits_mono (e.widthAt_le_add_costAt hO W ρ hρ) _ _ (e.fits_eval_widthAt hO W ρ hρ)

end Closure

end Cslib.Computability.CostedIR
