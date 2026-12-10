/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LWR.Reduction

/-!
# Collected results: Module-LWE to Module-LWR reduction (BPR12 Theorem 3.2)
-/

register_result "bpr12-lwe-to-lwr" where
  title := "Secret-agnostic reduction from Decision Module-LWE to Decision Module-LWR"
  topic := "cryptography"
  sources := [
    { paper := BanerjeePeikertRosen2012, theorem := "Theorem 3.2",
      locator := "Full version of September 29, 2011, Section 3.1, printed pp. 12–13 / \
        PDF pp. 12–13 (with Section 3, Definition 3.1, printed p. 11 / PDF p. 11)" }
  ]
  theorems := [
    Cslib.Crypto.decisionModuleLWRWith_of_decisionModuleLWEWith,
    Cslib.Crypto.decisionModuleLWR_of_decisionModuleLWE
  ]
  corollaries := [
    Cslib.Crypto.ModuleLWR.advantage_le_moduleLWE
  ]
  scope := "Rank-d negacyclic polynomial modules over ℤ_q[X]/(X^n + 1) rounded to modulus p ≤ q \
    against uniform classical strict PPT distinguishers on ModuleLWR.encInput. Unifies BPR12 \
    vector LWR_{n,q,p} (n = 1) and ring RLWR_{R,q,p} (d = 1) with arbitrary secret laws \
    (DecisionModuleLWRWith) and uniform secrets (DecisionModuleLWR). Assumes binary \
    polynomial-time schedules q, p, B, deterministic support-bounded error (|e_ij| ≤ B), and \
    explicit negligibility of the rounding-border term m·n·B·p/q and modulus-switching \
    non-divisibility term (if p ∣ q then 0 else m·n·p/q); tests Border_B directly rather than \
    Border_{2B} via isRoundingBorder_of_add_modulusSwitch_ne, halving the concrete border loss \
    from 4·m·n·B·p/q to 2·m·n·B·p/q."
  review := .recorded
  reviewNote := "The author checked Section 3, Definition 3.1 (printed p. 11 / PDF p. 11) and \
    Section 3.1, Theorem 3.2 (printed pp. 12–13 / PDF pp. 12–13) of BanerjeePeikertRosen2012 \
    (September 29, 2011 full version, https://web.eecs.umich.edu/~cpeikert/pubs/prf-lattice.pdf, \
    SHA-256 c216374a14b27e0650cc2189f0939024dd2f895d7b2821ce4d9c32af0216ac00) on 2026-12-10 UTC; \
    independent post-refactor re-review on #13589 pending."
