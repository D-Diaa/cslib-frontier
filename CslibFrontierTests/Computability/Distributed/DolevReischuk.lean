/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Byzantine.DolevReischuk
import CslibFrontier.Computability.Distributed.Byzantine.RecursiveOralMessages

/-!
# Concrete Non-Vacuity Witnesses for the Dolev–Reischuk Lower Bounds

External-module client tests for `Cslib.Distributed.Byzantine.DolevReischuk`:

* Exact arithmetic identity check `dolevReischuk_bound_eq_sq_div_four` on small `t` via `decide`.
* Authenticated broadcast tightness witnesses pairing `dolevReischuk_vs_dolevStrong_tight` with
  `dolevStrong` for `Bool` (`n = 6, t = 4, R = 5` and `n = 4, t = 2, R = 3`) and a non-Boolean
  domain (`Fin 3`, `n = 5, t = 3, R = 4`), plus the `t = 0` boundary case.
* Unauthenticated Byzantine agreement non-vacuity witness (`n = 13, t = 4, R = 5`) via `om`.
-/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.DolevReischuk

open Cslib.Distributed.Byzantine

example :
    ((0 + 1) / 2) * (0 / 2 + 1) = (0 + 1) ^ 2 / 4 ∧
    ((3 + 1) / 2) * (3 / 2 + 1) = (3 + 1) ^ 2 / 4 ∧
    ((4 + 1) / 2) * (4 / 2 + 1) = (4 + 1) ^ 2 / 4 := by
  decide

example :
    ∃ (F : Finset (Fin 4)) (adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool))
      (v : Bool), F.card ≤ 0 ∧
      (dolevStrong (Fin 4) Bool 0 false 0).Unforgeable F v adv ∧
      (0 + 1) ^ 2 / 4 ≤ (dolevStrong (Fin 4) Bool 0 false 0).correctMessagesSent F adv v 1 := by
  have hsol := dolevStrong_solvesAuthenticatedBroadcast (P := Fin 4) (V := Bool) 0 false 0
    (R := 1) (by omega)
  have ht : 0 + 2 ≤ Fintype.card (Fin 4) := by simp
  exact dolevReischuk_authBroadcast_sq_lb _ hsol ht

example :
    ∃ (F : Finset (Fin 6)) (adv : ℕ → Fin 6 → Fin 6 → List (SignedChain (Fin 6) Bool))
      (v : Bool), F.card ≤ 4 ∧
      (dolevStrong (Fin 6) Bool 0 false 4).Unforgeable F v adv ∧
      6 ≤ (dolevStrong (Fin 6) Bool 0 false 4).correctMessagesSent F adv v 5 ∧
      (dolevStrong (Fin 6) Bool 0 false 4).correctMessagesSent F adv v 5 ≤
        2 * (6 - F.card) * 5 := by
  have ht : 4 + 2 ≤ Fintype.card (Fin 6) := by simp
  simpa using dolevReischuk_vs_dolevStrong_tight (P := Fin 6) 0 false (t := 4) (R := 5)
    (by omega) ht

example :
    ∃ (F : Finset (Fin 4)) (adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool))
      (v : Bool), F.card ≤ 2 ∧
      (dolevStrong (Fin 4) Bool 0 false 2).Unforgeable F v adv ∧
      2 ≤ (dolevStrong (Fin 4) Bool 0 false 2).correctMessagesSent F adv v 3 ∧
      (dolevStrong (Fin 4) Bool 0 false 2).correctMessagesSent F adv v 3 ≤
        2 * (4 - F.card) * 3 := by
  have ht : 2 + 2 ≤ Fintype.card (Fin 4) := by simp
  simpa using dolevReischuk_vs_dolevStrong_tight (P := Fin 4) 0 false (t := 2) (R := 3)
    (by omega) ht

example :
    ∃ (F : Finset (Fin 5)) (adv : ℕ → Fin 5 → Fin 5 → List (SignedChain (Fin 5) (Fin 3)))
      (v : Fin 3), F.card ≤ 3 ∧
      (dolevStrong (Fin 5) (Fin 3) 0 0 3).Unforgeable F v adv ∧
      4 ≤ (dolevStrong (Fin 5) (Fin 3) 0 0 3).correctMessagesSent F adv v 4 ∧
      (dolevStrong (Fin 5) (Fin 3) 0 0 3).correctMessagesSent F adv v 4 ≤
        2 * (5 - F.card) * 4 := by
  have ht : 3 + 2 ≤ Fintype.card (Fin 5) := by simp
  simpa using dolevReischuk_vs_dolevStrong_tight (P := Fin 5) (V := Fin 3) 0 0 (t := 3) (R := 4)
    (by omega) ht

example (silent : List (Fin 13) → Bool) :
    ∃ (F : Finset (Fin 13)) (adv : ℕ → Fin 13 → Fin 13 → List (Fin 13) → Bool)
      (x : Fin 13 → Bool), F.card ≤ 4 ∧
      6 ≤ honestMessagesSent (om (Fin 13) 4) silent F adv x 5 := by
  have hsol : (om (Fin 13) 4).SolvesByzantineAgreement 4 5 :=
    solvesByzantineAgreement_om (P := Fin 13) (t := 4) (R := 5) (by simp) (by omega)
  have ht : 4 + 2 ≤ Fintype.card (Fin 13) := by simp
  simpa using dolevReischuk_byzantineAgreement_message_lb (om (Fin 13) 4) silent hsol ht

end CslibFrontierTests.Distributed.DolevReischuk
