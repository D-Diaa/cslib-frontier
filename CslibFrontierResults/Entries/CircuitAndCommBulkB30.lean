/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.BorderROABP
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.RankCondenser
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.OperatorScalingDecision
import CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash
import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence
import CslibFrontier.Computability.Circuit.Boolean.SL2F4OreCommutator
import CslibFrontier.Computability.Circuit.Linear.BinaryXorComplexity
import CslibFrontier.Computability.Communication.NOF.Disjointness
import CslibFrontier.Computability.Communication.Protocol.Balancing

/-!
# Result registry entries for circuit and communication complexity formalizations
-/

register_result "border-roabp-debordering-and-lower-bound" where
  title := "Zero-blowup debordering, hitting sets, and exponential lower bounds for border ROABPs"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative,
      theorem := unverified,
      locator := unverified },
    { paper := ForbesShpilka2013,
      theorem := unverified,
      locator := unverified },
    { paper := AgrawalGurjarKorwarSaxena2015,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.rank_roabpHankel_le_of_isBorderROABPInOrder,
    Cslib.Circuits.Arithmetic.exists_exact_roabp_of_isBorderROABPInOrder,
    Cslib.Circuits.Arithmetic.isBorderROABP_iff_isROABP,
    Cslib.Circuits.Arithmetic.isAnyOrderBorderROABP_iff_isAnyOrderROABP,
    Cslib.Circuits.Arithmetic.isHittingSet_roabpHittingSet_border,
    Cslib.Circuits.Arithmetic.isHittingSet_anyOrderHittingSet_border_roabp,
    Cslib.Circuits.Arithmetic.two_pow_half_le_width_of_isBorderROABP
  ]
  review := .recorded
  scope := "Over an arbitrary field K (characteristic-free) and Laurent-series approximations in \
    K⸨X⸩ with unrestricted pole order and unrestricted layer degree, proves that every border \
    ROABP of width w has split Hankel rank ≤ w and deborders without width blowup to an exact \
    ROABP of width w and individual degree ≤ δ (isBorderROABP_iff_isROABP and \
    isAnyOrderBorderROABP_iff_isAnyOrderROABP), transfers existing characteristic-zero ROABP \
    hitting sets to border ROABPs, and establishes an unconditional 2 ^ (n / 2) width lower \
    bound for borderROABPHardPoly K n across all variable orders."

register_result "folded-wronskian-lossless-rank-condenser" where
  title := "Folded-Wronskian lossless rank condensers across all characteristics"
  topic := "algebraic complexity"
  sources := [
    { paper := ForbesShpilka2012,
      theorem := unverified,
      locator := unverified },
    { paper := ForbesShpilka2013,
      theorem := unverified,
      locator := unverified },
    { paper := ForbesGuruswami2015,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.det_foldedWronskianPolyMatrix_ne_zero,
    Cslib.Circuits.Arithmetic.isLosslessRankCondenser_foldedWronskianMatrix,
    Cslib.Circuits.Arithmetic.span_eval_foldedWronskian_eq
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.injective_two_pow_of_charZero,
    Cslib.Circuits.Arithmetic.exists_injective_pow_of_finite
  ]
  review := .recorded
  scope := "Over any field F of arbitrary characteristic containing an element ω whose first N \
    powers are pairwise distinct (witnessed by ω = 2 in CharZero and a cyclic unit generator in \
    finite fields of size > N), proves nonvanishing of the folded Wronskian determinant for \
    linearly independent degree-< N polynomials, establishes that foldedWronskianMatrix ω r N \
    is a lossless rank condenser for all subspaces of dimension ≤ r, and proves span \
    preservation under transcendental folded-Wronskian evaluations."

open Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling in
register_result "ggow-operator-scaling-quantum-reduction-and-soundness" where
  title := "Exact Algorithm G soundness and the quantum c-to-1 rank-decrease reduction"
  topic := "algebraic complexity"
  sources := [
    { paper := GargGurvitsOliveiraWigderson2020,
      theorem := unverified,
      locator := unverified },
    { paper := Gurvits2004,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    not_isRankDecreasing_of_exactIter_dsDist_lt,
    cpOp_barKraus,
    isRankDecreasing_barKraus_one_iff,
    maxRankDecreaseVia_eq
  ]
  corollaries := [
    isRankDecreasing_iff_le_maxRankDecrease
  ]
  review := .recorded
  scope := "Covers the unconditional parts of OperatorScalingDecision: exact Algorithm G \
    soundness for arbitrary real Kraus tuples (including singular normalizations collapsing to \
    0) whenever dsDist (exactIter A j) < 1 / n, the explicit block-matrix Kraus tuple \
    barKraus A k realizing the quantum c-to-1 rank-decrease reduction, and correctness of the \
    oracle scan maxRankDecreaseVia. Conditional blow-up completeness steps \
    (exists_exactIter_dsDist_lt_of_blowup, exists_exactIter_dsDist_lt_iff_of_blowup) are \
    excluded from this entry; unconditional capacity lower bounds remain open on #11594."

register_result "braverman-explicit-polytime-polyhash-ac0-prg" where
  title := "Explicit polynomial-time k-wise independent polynomial-hash generator fooling AC⁰"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := Braverman2010,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Braverman.polyHashBits_fools,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_polyHashBits',
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_seedCoeffs',
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0Independence,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_ac0FieldWidth
  ]
  review := .recorded
  scope := "Provides a multi-tape Turing-machine polynomial-time computable (ComputableInPolyTime) \
    bit-level Horner evaluation of k-wise independent polynomials over BinaryField w with \
    polylogarithmic independence ac0Independence d Δ m and width ac0FieldWidth m, proving that \
    polyHashBits over uniform (k * w)-bit seeds 1/12-fools every m-input unbounded-fan-in \
    Boolean circuit of size ≤ (m + 1)^d, fan-in ≤ (m + 1)^d, and depth ≤ Δ (depth counting \
    negations, matching Braverman.Fooling)."

register_result "b2-formula-balancing-and-nc1-equivalence" where
  title := "Spira balancing over the full binary basis B₂, FormulaPolyB2 = NC¹, and parity \
    separations"
  topic := "circuit complexity"
  sources := [
    { paper := Spira1971,
      theorem := unverified,
      locator := unverified },
    { paper := Khrapchenko1971,
      theorem := unverified,
      locator := unverified },
    { paper := Jukna2012,
      theorem := unverified,
      locator := unverified },
    { paper := AroraBarak09,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_b2Formula_depthWith_le_four_mul_clog,
    Cslib.Circuits.Boolean.formulaSize_le_two_pow_eight_mul_clog_b2,
    Cslib.Circuits.Boolean.FormulaPolyB2_eq_FormulaPoly,
    Cslib.Circuits.Boolean.FormulaPolyB2_eq_NC_one,
    Cslib.Circuits.Boolean.b2FormulaSize_parity,
    Cslib.Circuits.Boolean.b2FormulaDepth_parity_two_pow,
    Cslib.Circuits.Boolean.sq_b2FormulaSize_parity_le_formulaSize
  ]
  review := .recorded
  scope := "Formalizes formulas over the full binary basis B₂ (fullSignature 2 Bool) with \
    binaryB2Cost depth (constants and unary ops free, genuinely binary gates cost 1) and leaf \
    size, proving Spira balancing (depth ≤ 4 ⌈log₂ L⌉), polynomial De Morgan simulation, \
    FormulaPolyB2 = FormulaPoly = NC 1, and exact parity leaf-size (n vs. n²) and depth \
    (k vs. 2k at n = 2^k) separations."

register_result "sl2f4-ore-commutator-and-barrington-compilation" where
  title := "Ore's commutator theorem, self-conjugate commutator dichotomy, and Barrington \
    compilation on SL₂(𝔽₄)"
  topic := "circuit complexity"
  sources := [
    { paper := Ore1951,
      theorem := unverified,
      locator := unverified },
    { paper := Barrington1989,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.SL2F4.orderOf_mem_sl2GF4,
    Cslib.Circuits.Boolean.SL2F4.exists_commutator_eq_sl2GF4,
    Cslib.Circuits.Boolean.SL2F4.exists_isConj_commutator_iff_sl2GF4,
    Cslib.Circuits.Boolean.SL2F4.exists_sl2GF4_computes_and2_length_four,
    Cslib.Circuits.Boolean.SL2F4.exists_sl2GF4_program_of_formulaDepth_of_orderOf_three_or_five,
    Cslib.Circuits.Boolean.SL2F4.not_exists_positive_involution_and2_length_le_five
  ]
  review := .recorded
  scope := "Establishes the element-order spectrum {1, 2, 3, 5} and Ore's theorem (every element \
    is a single commutator) for SL₂(𝔽₄) ≅ A₅, yields length-4 positive-literal AND₂ programs \
    for all targets, characterizes self-conjugate commutators as exactly the elements of order \
    ≠ 2, extends length-≤ 4 ^ formulaDepth Barrington compilation to all 44 elements of order 3 \
    or 5, and proves length-≤ 5 impossibility for positive-literal involution AND₂ programs."

register_result "binary-xor-transposition-duality" where
  title := "Exact affine-to-pure-XOR equivalence and the GF(2) transposition principle"
  topic := "algebraic complexity"
  sources := [
    { paper := BurgisserClausenShokrollahi1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Linear.xorChainComplexity_le_multiarySize,
    Cslib.Circuits.Linear.xorChainComplexity_add_zeroRowPenalty_le_size,
    Cslib.Circuits.Linear.exists_affineCircuit_eq_xorChainComplexity,
    Cslib.Circuits.Linear.xorChainComplexity_add_nonzeroRowCount_eq_transpose
  ]
  review := .recorded
  scope := "For unrestricted-depth fan-in-2 affine circuits over ZMod 2 computing linear maps \
    M : Matrix (Fin m) (Fin n) (ZMod 2), proves that minimum multiary gate count equals pure \
    XOR-chain complexity xorChainComplexity M, minimum total gate count equals \
    xorChainComplexity M + zeroRowPenalty M, and establishes exact transposition duality \
    xorChainComplexity M + nonzeroRowCount M = xorChainComplexity Mᵀ + nonzeroColCount M."

register_result "nof-disjointness-polynomial-lower-bound" where
  title := "Unconditional Ω_k(N ^ (1 / (k + 1))) multiparty NOF set disjointness lower bound"
  topic := "communication complexity"
  sources := [
    { paper := ChattopadhyayAda2008,
      theorem := unverified,
      locator := unverified },
    { paper := LeeShraibman2009,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Communication.NOF.PublicCoin.disjPattern_lower_bound,
    Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_quarter,
    Cslib.Communication.NOF.PublicCoin.disjointness_lower_bound_one_third,
    Cslib.Communication.NOF.PublicCoin.disjointness_poly_lower_bound,
    Cslib.Communication.NOF.PublicCoin.disjointness_superpolylog
  ]
  review := .recorded
  scope := "For every k ≥ 2 players in the public-coin multiparty number-on-forehead (NOF) model \
    with worst-case per-input error 1/3 (and explicit 1/4-error pattern-tensor parameters), \
    proves an explicit constant B > 0 depending only on k such that every protocol of depth c \
    computing disjointness k N satisfies N ≤ B * (c + 1) ^ (k + 1), and hence \
    (Nat.log 2 N) ^ p < ecomplexityFun (1 / 3) (disjointness k N) for all sufficiently large N."

register_result "protocol-tree-balancing-and-depth-leaf-bound" where
  title := "Deterministic two-party communication protocol balancing and depth-vs-leaf-count bound"
  topic := "communication complexity"
  sources := [
    { paper := Spira1971,
      theorem := unverified,
      locator := unverified },
    { paper := BonetBuss1994,
      theorem := unverified,
      locator := unverified },
    { paper := KushilevitzNisan1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Communication.Protocol.exists_balanced,
    Cslib.Communication.Protocol.ecomplexity_toNat_le_two_add_six_mul_log_minLeafCount
  ]
  review := .recorded
  scope := "For arbitrary deterministic two-party communication protocols Protocol X Y Z on \
    arbitrary search relations R : X → Y → Z → Prop over A × B, proves simultaneous \
    (1 + ε)-leaf and O_ε(log L)-depth balancing (leafCount ≤ L ^ (1 + ε) and \
    depth ≤ K + 3 * K * Real.log L for every K ≥ 2, ε > 0 with 2 * (1 / K) ^ ε ≤ 1) and \
    derives the converse bound CC(R, A, B) ≤ 2 + 6 * Real.log PL(R, A, B)."
