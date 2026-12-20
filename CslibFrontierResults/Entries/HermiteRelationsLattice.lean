/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.RelationsLattice

/-!
# Collected results: Integer relations lattices, Smith massagers, and modular HNF
-/

register_result "hnf-relations-lattice" where
  title := "Integer relations lattices, Smith massagers, and bounded-modulus Hermite normal form"
  topic := "matrix analysis"
  sources := [
    { paper := LabahnStorjohann2026,
      theorem := "Definition 3 (Smith massagers), Remark 4 (coprimality equivalence), \
        Lemma 6 (massager equivalence ℒ(M) = ℛ(S, W) and minimal denominators of W S⁻¹), \
        Lemma 9 (bounded-modulus HNF divisibility and canonical ℤ/(s²) Howell lifting), \
        Lemma 13 (block Hermite correspondence [M 0; F I]), \
        Lemma 14 (five invariance rules and rational-multiplier remark), \
        Lemma 15 (Hermite modulus replacement and unique column-modulo reduction), \
        Lemma 16 (ℛ(M, F) = ℛ(S, F W)), \
        Lemma 17 (ℛ([M₁; M₂], F) = ℛ([S; cmod(M₂ W, S)], cmod(F W, S))), and \
        Lemma 18 (stripping leading unit invariant factors)",
      locator := "arXiv:2605.07784v1 (8 May 2026): §1.1 eq. (1) p. 2; §2.1 eq. (6)–(7) pp. 5–6; \
        §2.2 Def. 3, Remark 4, Lemma 6, Example 7 pp. 6–7; §2.3 Lemma 9 p. 7; \
        §3.1 eq. (8)–(9), Lemma 13 p. 8; §3.2 Lemma 14 pp. 8–9; \
        §3.2.1 Lemmas 15–18 pp. 9–10" }
  ]
  theorems := [
    Cslib.LinearAlgebra.HermiteNormalForm.IsSmithMassager.rowSpan_eq,
    Cslib.LinearAlgebra.HermiteNormalForm.IsSmithMassager.vecMul_inv_mem_int_iff,
    Cslib.LinearAlgebra.HermiteNormalForm.IsSmithMassager.minimal_denominator,
    Cslib.LinearAlgebra.HermiteNormalForm.hermiteBasis_isHowellModForm,
    Cslib.LinearAlgebra.HermiteNormalForm.eq_hermiteBasis_of_isHowellModForm_sq,
    Cslib.LinearAlgebra.HermiteNormalForm.hermiteBasis_fromBlocks_relations,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_congr_rowSpan,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_add_mul,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_mul_right,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_mul_right_rat,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromBlocks_zeroLeft,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromRows,
    Cslib.LinearAlgebra.HermiteNormalForm.existsUnique_reduced_mod_hermiteBasis,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_smithMassager,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromRows_smithMassager,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_fromBlocks_one
  ]
  corollaries := [
    Cslib.LinearAlgebra.HermiteNormalForm.existsUnique_hermiteBasis_of_hasFullColRank,
    Cslib.LinearAlgebra.HermiteNormalForm.natCard_quotient_rowSpan_eq_hermiteBasis_det,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_quotient_card_dvd,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_finrank,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_basis_det_dvd,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_basis_det_dvd_square,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_hermiteBasis_existsUnique,
    Cslib.LinearAlgebra.HermiteNormalForm.rowSpan_eq_intRelationsLattice_iff_minimal_det,
    Cslib.LinearAlgebra.HermiteNormalForm.areCoprime_iff_exists_mul,
    Cslib.LinearAlgebra.HermiteNormalForm.areCoprime_iff_hermiteBasis_eq_one,
    Cslib.LinearAlgebra.HermiteNormalForm.areCoprime_iff_common_right_factor_isUnit,
    Cslib.LinearAlgebra.HermiteNormalForm.exists_isIntSmithForm,
    Cslib.LinearAlgebra.HermiteNormalForm.exists_reducedSmithMassager,
    Cslib.LinearAlgebra.HermiteNormalForm.isSmithMassager_iff_coprime,
    Cslib.LinearAlgebra.HermiteNormalForm.mem_intRelationsLattice_fromRows_iff,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_hermiteBasis,
    Cslib.LinearAlgebra.HermiteNormalForm.intRelationsLattice_hermiteBasis_reduced,
    Cslib.LinearAlgebra.HermiteNormalForm.hermite_of_smul_single_mem_rowSpan,
    Cslib.LinearAlgebra.HermiteNormalForm.hermiteBasis_eq_one_of_one_smul_mem,
    Cslib.LinearAlgebra.HermiteNormalForm.mem_rowSpan_iff_zmod
  ]
  review := .recorded
  reviewNote := "Author verified the local source PDF HNF_LabahnStorjohann_2605_07784.pdf \
    (arXiv:2605.07784v1, SHA-256 \
    bb189d011137e3e21b2810f40454c36391d315d350d810a65c1f1f156485fcdc) and visually inspected \
    all 12 rendered 150-DPI PNG pages (pp. 1–12; p. 2 SHA-256 \
    9f32fbad5a717e89e86e15fdb770a03386635b52d3e0225345e5c9af4b610189, p. 6 SHA-256 \
    d9755af39ec66f9ace05ad797032e4d53a1f176822b273c2a22095294fb4a574, p. 7 SHA-256 \
    6d6958419a6111678c4035721bdf0c1008db427099ff0535f3c5ce215a92f480, p. 8 SHA-256 \
    6149e49d16f34442b0eb3f6447b34313b19c24d2b8673e343288365f6197722f, p. 9 SHA-256 \
    2d2ecf830a2c3e3cbc6c243c6a4e34480d404badd53f7581e383130482296872, p. 10 SHA-256 \
    d5f1cc285554f90fe5a09abc5703585ed63f091fcc60a6f34dea615e912619e) directly against all \
    Lean definitions and statements (confirming row-vector convention p F = Q M matching \
    HermiteAndSmith's IsIntHermiteRowForm and rowSpan); awaiting independent post-edit check."
  scope := "Purely algebraic formalization (without Real or Complex) over ℤ and ℤ/(N) of the \
    structural lattice, Smith-massager, and bounded-modulus HNF foundations of \
    [LabahnStorjohann2026] on top of HermiteAndSmith (using its row-vector Hermite form \
    IsIntHermiteRowForm and rowSpan, matching the paper's convention p F = q M). \
    Covers: (1) full-column-rank row lattices, unique square nonsingular Hermite bases, and \
    quotient index |ℤᵐ / ℒ(T)| = |det T|; (2) integer relations lattices \
    intRelationsLattice M F = {p | ∃ q, p ᵥ* F = q ᵥ* M}, kernel inclusion, full rank, finite \
    index dividing |ℤᵐ / ℒ(M)|, determinant divisibility |det P| ∣ |det M|, and minimal-\
    determinant characterization; (3) Smith massagers (Definition 3, Remark 4, Lemma 6, Example 7 \
    witnesses, and existence for all nonsingular M); (4) all structural reduction rules (Lemmas \
    13, 14(1)–(5) plus rational-multiplier remark, Lemma 15, Lemma 16, Lemma 17, and Lemma 18); \
    and (5) bounded-modulus HNF (Lemma 9: s • I ⊆ ℒ(A) implies T_{i,i} ∣ s, ∏ T_{i,i} ∣ sᵐ, \
    the s = 1 boundary hermiteBasis_eq_one_of_one_smul_mem, modular row characterization mod s, \
    and canonical lifting of IsHowellModForm (s.natAbs ^ 2) over ℤ/(s²) for 2 ≤ s). \
    Does not formalize the randomized Las Vegas algorithms, Hensel/lifting complexity analyses, \
    or asymptotic word-operation bounds (Theorems 1, 2, 8, 10 and Sections 4–10)."
