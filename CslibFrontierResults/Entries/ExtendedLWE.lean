/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE

/-!
# Collected results: First-is-errorless LWE and Extended LWE (BLPRS13 Sections 4.1--4.2)
-/

register_result "blprs13-first-errorless-lwe" where
  title := "Reduction from standard LWE to first-is-errorless LWE"
  topic := "cryptography"
  sources := [
    { paper := BrakerskiLangloisPeikertRegevStehle2013, theorem := "Lemma 4.3",
      locator := "Full version (arXiv:1306.0281v1 / ePrint 2013/069, 23 pp.), \
        Section 4.1, Def. 4.2 and Lemma 4.3, pp. 13--14" }
  ]
  theorems := [
    Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_advantage_le,
    Cslib.Crypto.LWE.ExtendedLWE.firstErrorless_advantage_le_two_pow
  ]
  scope := "Distributional reduction over ZMod q and UnitAddCircle for any secret dimension \
    k >= 0 (lifting to k + 1), sample count m >= 0, modulus q >= 1, and probability noise \
    measure phi on UnitAddCircle, with arbitrary measurable [0, 1]-bounded distinguisher A and \
    unimodular completion oracle Ufn. Proves exact advantage loss at most \
    sum_{p prime, p | q} p^(-(k+1)) for all k >= 0 (firstErrorless_advantage_le), and \
    <= 2^(-(k+1)+2) whenever k >= 1 (firstErrorless_advantage_le_two_pow), without runtime bounds."
  review := .recorded

register_result "blprs13-extended-lwe" where
  title := "Extended LWE reductions from first-is-errorless LWE and multi-secret hybrid"
  topic := "cryptography"
  sources := [
    { paper := BrakerskiLangloisPeikertRegevStehle2013, theorem := "Lemmas 4.7 and 4.8",
      locator := "Full version (arXiv:1306.0281v1 / ePrint 2013/069, 23 pp.), \
        Section 2 Lemma 2.5 p. 7 and Lemma 2.10 p. 9, Section 4.2 Def. 4.4--4.5, Claim 4.6, \
        Lemmas 4.7--4.8, pp. 14--17" }
  ]
  theorems := [
    Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE,
    Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE_avg,
    Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE_adaptive,
    Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE_of_log_le,
    Cslib.Crypto.LWE.ExtendedLWE.firstErrorlessToExtLWE_binary,
    Cslib.Crypto.LWE.ExtendedLWE.extLWEHyb,
    Cslib.Crypto.LWE.ExtendedLWE.extLWEHyb_le_mul,
    Cslib.Crypto.LWE.ExtendedLWE.extLWEHyb_adaptive
  ]
  corollaries := [
    Cslib.Crypto.LWE.ExtendedLWE.hasBasisQuality_binary,
    Cslib.Crypto.LWE.ExtendedLWE.smoothingParameter_gridLattice_le
  ]
  scope := "Distributional reductions over Fin n -> ZMod q and gridLattice m q = q^(-1) Z^m \
    for arbitrary n >= 0, m >= 1, q >= 1, quality-xi unimodular basis U (IsQualityBasis z xi U \
    for fixed z, HasBasisQuality z xi for averaged z, and a.e. HasBasisQuality p.1 xi for \
    adaptive stage1), smoothing loss epsilon in (0, 1/2], and arbitrary secret law \
    s_dist : PMF (Fin n -> ZMod q). Lemma 4.7 achieves total-variation advantage loss at most \
    4 * epsilon (tighter than BLPRS13's 33 * epsilon / 2) for fixed z, arbitrary s_dist, \
    two-stage adaptive stage1/stage2, log-threshold smoothing via Lemma 2.5, and binary \
    z in {0, 1}^m (xi = 2 via Claim 4.6). Lemma 4.8 bounds t-secret extLWE advantage by t \
    single-secret advantages for fixed and two-stage adaptive distinguishers; runtime bounds are \
    outside this distributional scope."
  review := .recorded
