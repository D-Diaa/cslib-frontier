/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.LatticeReduction.SlideReduction

/-!
# Collected results: Blockwise slide reduction and Mordell's inequality
-/

register_result "lattice-slide-reduction" where
  title := "Blockwise slide reduction SVP/HSVP approximation, polynomial swap count, and Mordell's \
    inequality"
  topic := "algorithms"
  sources := [
    { paper := AggarwalLiNguyenStephensDavidowitz2019,
      theorem := "Fact 2.1, Lemma 2.2, Theorem 3.2, Theorem 4.2, Theorem 4.3 (dual-swap/round \
        potential), Theorem A.1, and Mordell's inequality",
      locator := "arXiv:1908.03724v1, §2.3 Fact 2.1 (Eqs. 3–4, p. 8) & Lemma 2.2 (p. 9), §3 \
        Def. 3.1 & Thm 3.2 (pp. 11–12), §4 Def. 4.1, Mordell's inequality, & Thm 4.2 (Eqs. 5–6, \
        p. 14), §4.1 Thm 4.3 potential (p. 15), and Appendix A Thm A.1 (Eqs. 7–9, p. 18)" }
  ]
  theorems := [
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.isHSVPReduced,
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.isSVPReduced,
    Cslib.Algorithms.LatticeReduction.IsSmallSlideReduced.minimum_projBlock_le,
    Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isHSVPReduced,
    Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isSVPReduced_of_lt,
    Cslib.Algorithms.LatticeReduction.slideReduce_isSlideReduced_of_integral,
    Cslib.Algorithms.LatticeReduction.slideReduce_exists_isSlideReduced,
    Cslib.Algorithms.LatticeReduction.mordell_inequality_dvd,
    Cslib.Algorithms.LatticeReduction.mordell_inequality
  ]
  corollaries := [
    Cslib.Algorithms.LatticeReduction.IsTwinReduced.norm_zero_le,
    Cslib.Algorithms.LatticeReduction.IsTwinReduced.latticeDet_rpow_bounds,
    Cslib.Algorithms.LatticeReduction.gluing_svp,
    Cslib.Algorithms.LatticeReduction.gluing_hsvp,
    Cslib.Algorithms.LatticeReduction.norm_gramSchmidt_projBlock_chain,
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.norm_gramSchmidt_chain,
    Cslib.Algorithms.LatticeReduction.IsSlideReduced.blockDet_chain,
    Cslib.Algorithms.LatticeReduction.theoremA1_hsvp,
    Cslib.Algorithms.LatticeReduction.theoremA1_svp,
    Cslib.Algorithms.LatticeReduction.slideDetPotential_ge_minNormalizedDet,
    Cslib.Algorithms.LatticeReduction.dualSwapStep_of_blockUpdate,
    Cslib.Algorithms.LatticeReduction.IsDualSwapStep.slideDetPotential_lt,
    Cslib.Algorithms.LatticeReduction.slideSwapCount_le,
    Cslib.Algorithms.LatticeReduction.slideReduce_li,
    Cslib.Algorithms.LatticeReduction.slideReduce_span_eq,
    Cslib.Algorithms.LatticeReduction.mordell_inequality_succ
  ]
  review := .recorded
  reviewNote := "Author-verified against arXiv:1908.03724v1 PDF (18 pages, SHA-256 \
    c637a28814e31d7ee3f8ec7d088dde7dd9ff54e3991b4dbbf14cb80c78bbe3dd): §2.3 Fact 2.1 p. 8 & \
    Lemma 2.2 p. 9, §3 Def. 3.1 & Thm 3.2 pp. 11–12, §4 Def. 4.1, Mordell's inequality, & Thm \
    4.2 p. 14, §4.1 potential p. 15, and Appendix A Thm A.1 p. 18 (0 independent non-author \
    reviews recorded yet)."
  scope := "Formalizes blockwise slide reduction over arbitrary finite-dimensional real inner \
    product spaces across SlideReductionBlocks, SlideReductionLift, and SlideReduction. Covers \
    Hermite's constant (hermiteConstant), orthogonal projected blocks (projBlock), reversed dual \
    bases (revDualFamily), Fact 2.1 (IsTwinReduced.norm_zero_le, \
    IsTwinReduced.latticeDet_rpow_bounds), the gluing lemma (gluing_svp, gluing_hsvp), \
    Gama–Nguyen Theorem 1 / Theorem A.1 (Eqs. 7–9), small-rank sublinear slide reduction \
    (IsSmallSlideReduced.minimum_projBlock_le, Theorem 3.2), generalized slide reduction \
    (IsGenSlideReduced.isHSVPReduced and isSVPReduced_of_lt, Theorem 4.2 Eqs. 5–6), the \
    unimodular block-lift operator blockLift and IsBlockUpdate, determinant potential \
    slideDetPotential and dual-swap step count slideSwapCount_le on integral-Gram lattices, \
    termination of the blockwise BlockSVPOracle algorithm slideReduce on both integral-Gram \
    (slideReduce_isSlideReduced_of_integral) and arbitrary real lattices \
    (slideReduce_exists_isSlideReduced), exact rank-k block oracle existence \
    (exactBlockSVPOracle), and Mordell's inequality (mordell_inequality_dvd and \
    mordell_inequality for all 2 ≤ k ≤ n). Explicitly omits the 1/3-LLL dual size-reduction \
    clause in DSVP (used in §2.3 p. 8 only for bit-size bounds), DBKZ Algorithm 1 / Theorem 2.3 \
    (pp. 9–10), sublinear round count Theorem 3.3 (p. 12), and the full non-unit n = pk + q \
    Algorithm 3 DBKZ-head schedule (Theorem 4.3, p. 15); slideReduce and exactBlockSVPOracle are \
    noncomputable over ℝ without bit-complexity bounds."
