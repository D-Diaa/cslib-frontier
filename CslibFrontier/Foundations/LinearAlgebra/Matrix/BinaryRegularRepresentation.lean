/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtendBlock
import Mathlib.Data.Fin.Embedding
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Binary regular representation of a field extension

Left multiplication in a finite field extension of degree `D` gives matrices over the base
field. Embed the basis indices in words of length `Nat.clog 2 D` and extend each matrix by zero.
Products are preserved, and one distinguished diagonal entry recovers base-field scalars.
The padded matrix for `1` is the identity on the basis indices and zero elsewhere.

This supplies the scalar representation used in the field descent of
[OpenAI2026MatrixExponentNineFourths, Lemma 27.1]. The construction follows the released
[Network/Matrix.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/Network/Matrix.lean#L10-L68),
using fixed-width bit strings for the indices. An arbitrary basis suffices because the
left-multiplication matrix of a base-field element is scalar in every basis.
Finiteness concerns the degree of the extension.
-/

namespace Cslib

/-- A multiplicative linear matrix representation on words of ceiling-logarithmic width,
with a diagonal entry that recovers the ground field. -/
public structure BinaryRegularRepresentation (k K : Type*) [Field k] [Field K] [Algebra k K] where
  /-- The distinguished index for reading base-field scalars. -/
  root : BitString (Nat.clog 2 (Module.finrank k K))
  /-- The matrix of a field element, indexed by binary words. -/
  matrix :
    K →ₗ[k] Matrix (BitString (Nat.clog 2 (Module.finrank k K)))
      (BitString (Nat.clog 2 (Module.finrank k K))) k
  /-- Matrix multiplication represents multiplication in the extension. -/
  map_mul (x y : K) : matrix (x * y) = matrix x * matrix y
  /-- The distinguished diagonal coefficient of an embedded base-field scalar. -/
  scalar (x : k) : matrix (algebraMap k K x) root root = x

namespace BinaryRegularRepresentation

variable (k K : Type*) [Field k] [Field K] [Algebra k K] [Module.Finite k K]

/-- The binary index space has at most twice as many indices as the extension degree. -/
public theorem card_le : 2 ^ Nat.clog 2 (Module.finrank k K) ≤ 2 * Module.finrank k K := by
  have hpos : 0 < Module.finrank k K := Module.finrank_pos
  rcases Nat.eq_or_lt_of_le hpos with h | h
  · simp [← h]
  · have hlog : 1 ≤ Nat.clog 2 (Module.finrank k K) := Nat.clog_pos Nat.one_lt_two h
    have hpow := Nat.pow_pred_clog_lt_self 2 h
    rw [← Nat.sub_add_cancel hlog, pow_succ']
    exact Nat.mul_le_mul_left 2 hpow.le

/-- The regular representation of a finite extension, padded by zero on unused words. -/
public noncomputable def ofFinite : BinaryRegularRepresentation k K := by
  classical
  let d := Module.finrank k K
  let A := Algebra.leftMulMatrix (Module.finBasis k K)
  let f : Fin d ↪ BitString (Nat.clog 2 d) :=
    (Fin.castLEEmb (Nat.le_pow_clog Nat.one_lt_two d)).trans
      (BitString.equivFin (Nat.clog 2 d)).symm.toEmbedding
  let i : Fin d := ⟨0, Module.finrank_pos⟩
  refine
    { root := f i
      matrix :=
        { toFun := fun x => Matrix.extendBlock f f (A x)
          map_add' := fun x y => by rw [map_add, Matrix.extendBlock_add f.injective f.injective]
          map_smul' := fun r x => ?_ }
      map_mul := fun x y => ?_
      scalar := fun x => ?_ }
  · simp only [RingHom.id_apply, map_smul]
    refine (Matrix.eq_extendBlock f.injective f.injective (fun a b => ?_) fun a b hab => ?_).symm
    · rw [Matrix.smul_apply, Matrix.extendBlock_apply_apply f.injective f.injective,
        Matrix.smul_apply]
    · rw [Matrix.smul_apply, Matrix.extendBlock_eq_zero _ hab, smul_zero]
  · change Matrix.extendBlock f f (A (x * y)) =
      Matrix.extendBlock f f (A x) * Matrix.extendBlock f f (A y)
    rw [_root_.map_mul A, Matrix.extendBlock_mul f.injective f.injective f.injective]
  · change Matrix.extendBlock f f (A (algebraMap k K x)) (f i) (f i) = x
    rw [Matrix.extendBlock_apply_apply f.injective f.injective, A.commutes]
    simp [Algebra.algebraMap_eq_smul_one]

end BinaryRegularRepresentation

end Cslib
