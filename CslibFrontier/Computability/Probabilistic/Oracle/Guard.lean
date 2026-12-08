/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-time guarded word-oracle substitution

A uniform oracle program can use a stateless handler that answers rejected requests locally.
The accepted handler may call the external oracle. A unary reply cap bounds the amount of data
returned to the original program, independently of the external oracle's reply lengths.

## Main results

* `Cslib.Probability.IsOraclePPT.interpret_wordGuard`: strict oracle-PPT composition through a
  word guard with a scheduled reply cap.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Guarded stateless substitution on the unit word channel preserves uniform oracle PPT.
The accepted branch supplies a polynomial-time handler. Its answers to the original program
fit the unary cap, and the rejected branch answers locally with the empty word. -/
theorem IsOraclePPT.interpret_wordGuard {result : Type} {output : result ↪ List Bool}
    {program : ℕ → List Bool → WordOracleComp Unit result} (hprogram : IsOraclePPT output program)
    {valid : ℕ → List Bool → Bool} {cap : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun a : ℕ × List Bool => valid a.1 a.2)
      (encProd encUnary encBits) encBool)
    (hcap : ComputableInPolyTime cap encUnary encUnary)
    {call : ℕ × List Bool → WordOracleComp Unit (List Bool)}
    (hcall : IsOraclePPTOn (encProd encUnary encBits) encBits call)
    (hlen : ∀ n msg, valid n msg = true →
      ∀ reply ∈ OracleComp.support (call (n, msg)), reply.length ≤ cap n)
    {handler : ℕ → Unit × List Bool → WordOracleComp Unit (List Bool)}
    (hdef : ∀ n req, handler n req = if valid n req.2 then call (n, req.2) else pure []) :
    IsOraclePPT output (fun n aux => OracleComp.interpret
      (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k)) (handler n))
      (program n aux)) := by
  have hinput :
      ComputableInPolyTime (fun c : (ℕ × List Bool) × (Unit × List Bool) => (c.1.1, c.2.2))
      (encProd (encProd encUnary encBits) (encProd encUnit encBits))
      (encProd encUnary encBits) := by fun_prop
  have hhandler : IsOraclePPTOn
      (encProd (encProd encUnary encBits) (encProd encUnit encBits)) encBits
      (fun c : (ℕ × List Bool) × (Unit × List Bool) => handler c.1.1 c.2) := by
    simp only [hdef]
    exact IsOraclePPTOn.cond (hvalid.comp hinput) (hcall.preprocess hinput) (by fun_prop)
  refine (hprogram.on.interpret_preprocess_open' (operationEncoding := encUnit)
    (handler := fun c => handler c.1) (prepare := id) (resources := fun c _ => cap c.1)
    ComputableInPolyTime.id' hhandler (by fun_prop)
    fun caller request reply hreply => ?_).isOraclePPT
  rw [hdef] at hreply
  split_ifs at hreply with hq
  · exact hlen caller.1 request.2 hq reply hreply
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hreply
    exact Nat.zero_le _

end Cslib.Probability
