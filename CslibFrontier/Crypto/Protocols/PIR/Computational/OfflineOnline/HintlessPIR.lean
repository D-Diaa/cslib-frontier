/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Security
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Zero-Hint HintlessPIR Instantiation of `OfflineOnlineCPIR`

Instantiates the unified `OfflineOnlineCPIR` interface with zero-hint HintlessPIR (motivated by
[LiMicciancioRaykovaSchultzWu2024], tracked under `#12909`), wrapping the deterministic algebraic
protocol and security infrastructure in `HintlessPIR.Basic` and `HintlessPIR.Security` on a single
shared sampler:

* **CRS**: uniform public matrix `A : Matrix (Fin P.c) (Fin P.n) (ZMod P.q)` (`sampleCRS :=
  LWE.sampleMatrix P.c P.n P.w`), database-independent.
* **Client setup upload**: empty (`HasSetupUploadBound 0`).
* **Server preprocessing / DB hint**: server caches `H = simplePIRHint D A` inside `ServerState`
  and sends `hintWire = []` (**`HasHintBound 0`**, so `clientInit_db_indep_of_hintBound_zero`
  proves `clientInit` is completely independent of `D`).
* **Online upload / download**: exact unframed fixed-width wire bounds `hintlessUploadBits P` and
  `hintlessDownloadBits P` per query via `serializeHintlessQueryFixed` /
  `serializeHintlessAnswerFixed` and total deserializers with exact round-trip under `[NeZero P.Q]`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.deserializeRLWECtVecFixed`,
  `deserializeHintlessQueryFixed`, `deserializeHintlessAnswerFixed`: fixed-width wire decoders
  matching `HintlessPIR.serializeRLWECtVecFixed`, `serializeHintlessQueryFixed`, and
  `serializeHintlessAnswerFixed`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline`: the zero-hint HintlessPIR
  `OfflineOnlineCPIR (Fin P.r × Fin P.c) (Fin (2 ^ P.B))` protocol with centered LWE secret lift
  `s_int k = (s k).valMinAbs` (`|s_int k| ≤ P.q / 2`).
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessQueryWordLaw`,
  `hintlessSimQueryWord`, `hintlessRLWEErrorLaw`, `moduleLWEPairToRLWECtVecCentered`: shared
  stateless wire law, uniform simulator, and centered Module-LWE ciphertext lift.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.deserializeRLWECtVecFixed_serialize`,
  `deserializeHintlessQueryFixed_serialize`, `deserializeHintlessAnswerFixed_serialize`: exact
  round-trip identities under `[NeZero P.Q]`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasSetupUploadBound_hintlessPIROfflineOnline`,
  `hasHintBound_hintlessPIROfflineOnline`, `hasUploadBound_hintlessPIROfflineOnline`,
  `hasDownloadBound_hintlessPIROfflineOnline`: exact unframed concrete wire bounds (`0` setup
  upload, `0` offline hint, `hintlessUploadBits P` upload, `hintlessDownloadBits P` download).
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_hintlessPIROfflineOnline`: unbounded-query
  zero-error correctness (`IsCorrect`, hence `IsCorrectFor Q` for every `Q`) via
  `HintlessPIR.hintlessPIR_correct` on the exact same sampler used for privacy.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline_ideal_advantage_le`,
  `hintlessPIROfflineOnline_multiQueryAdvantage_le`: concrete adaptive `Q`-query privacy bounds on
  the shared CRS `A` with **zero circular-security assumption**, bounding each hybrid slot by
  `ModuleLWE.advantage + LWE.advantage` (`2 * Q` terms against the ideal view; both halves for
  `multiQueryAdvantage`).

## Scope and modeling boundaries

* **Security model**: Models an honest-but-curious server observing `(A, [], (q_0, ..., q_{Q-1}))`
  on a single shared public matrix `A`, with zero circular-security assumption (covering the
  direct-RLWE `hintlessQuery` construction without InspiRING key-switching keys).
* **Shared distribution**: Correctness (`isCorrect_hintlessPIROfflineOnline`) and adaptive
  multi-query privacy (`hintlessPIROfflineOnline_multiQueryAdvantage_le`) are proved on the exact
  same `hintlessPIROfflineOnline` execution trace.
* **Original formalization**: Fixed-width deserializers, `OfflineOnlineCPIR` packaging, and
  adaptive `Q`-query hybrid reduction are original formalizations (no internal theorem numbers from
  [LiMicciancioRaykovaSchultzWu2024] are claimed); asymptotic growing-family uniform strict-PPT
  lifting and honest-party machine runtime certificates remain tracked under `#12909`.

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Probability
open scoped BigOperators _root_.Matrix NNReal

/-! ### 1. Fixed-Width Wire Deserializers and Round-Trip Identities -/

private def rlweCtVecToMatrix {k d Q : ℕ} (cts : Fin k → Ciphertext d Q) :
    _root_.Matrix (Fin k) (Fin (d + d)) (ZMod (2 ^ Q.size)) :=
  fun r col =>
    if h : col.val < d then
      (((cts r).mask.coeffs ⟨col.val, h⟩).val : ZMod (2 ^ Q.size))
    else
      (((cts r).body.coeffs ⟨col.val - d, by omega⟩).val : ZMod (2 ^ Q.size))

private theorem ofFn_add_eq {α : Type*} {m n : ℕ} (f : Fin (m + n) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin m => f ⟨i.val, by omega⟩) ++
        List.ofFn (fun j : Fin n => f ⟨m + j.val, by omega⟩) := by
  refine List.ext_getElem (by simp) fun idx hidx _ => ?_
  simp only [List.length_ofFn] at hidx
  rw [List.getElem_ofFn]
  by_cases hm : idx < m
  · rw [List.getElem_append_left (by simp [hm]), List.getElem_ofFn]
  · have hlen : (List.ofFn fun i : Fin m => f ⟨i.val, by omega⟩).length ≤ idx := by
      rw [List.length_ofFn]
      omega
    rw [List.getElem_append_right hlen, List.getElem_ofFn]
    congr 1
    ext
    simp only [List.length_ofFn]
    omega

private theorem serializeRLWECtVecFixed_eq_toBinary {k d Q : ℕ} [NeZero Q]
    (cts : Fin k → Ciphertext d Q) :
    serializeRLWECtVecFixed cts = Cslib.Matrix.toBinary (rlweCtVecToMatrix cts) := by
  have hQ : Q < 2 ^ Q.size := Nat.size_le.mp le_rfl
  have hval (x : ZMod Q) :
      ((x.val : ZMod (2 ^ Q.size)).val) = x.val :=
    ZMod.val_natCast_of_lt ((ZMod.val_lt x).trans hQ)
  have hflat : ∀ {n : ℕ} (g : Fin n → List Bool),
      (List.finRange n).flatMap g = (List.ofFn g).flatten := by
    intro n g
    rw [List.flatMap_def, ← List.ofFn_eq_map]
  simp only [serializeRLWECtVecFixed, Cslib.Matrix.toBinary_eq, hflat]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun r => ?_))
  rw [ofFn_add_eq, List.flatten_append]
  congr 1
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    rw [Cslib.BitString.lowBits_eq_ofFn]
    simp only [rlweCtVecToMatrix, t.isLt, ↓reduceDIte, hval]
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    rw [Cslib.BitString.lowBits_eq_ofFn]
    have hge : ¬ (d + t.val < d) := by omega
    have hsub : d + t.val - d = t.val := by omega
    simp only [rlweCtVecToMatrix, hge, ↓reduceDIte, hsub, Fin.eta, hval]

/-- Total fixed-width binary deserializer for `k` RLWE ciphertexts over `Negacyclic (ZMod Q) d`,
matching `HintlessPIR.serializeRLWECtVecFixed`. -/
@[expose] def deserializeRLWECtVecFixed (k d Q : ℕ) (word : List Bool) :
    Fin k → Ciphertext d Q :=
  fun r =>
    { mask := Negacyclic.ofCoeffs fun t : Fin d =>
        (Cslib.Matrix.binaryEntry (d + d) Q.size word r.val t.val : ZMod Q)
      body := Negacyclic.ofCoeffs fun t : Fin d =>
        (Cslib.Matrix.binaryEntry (d + d) Q.size word r.val (d + t.val) : ZMod Q) }

/-- Exact round-trip for fixed-width RLWE ciphertext-vector serialization under `[NeZero Q]`. -/
@[simp] theorem deserializeRLWECtVecFixed_serialize {k d Q : ℕ} [NeZero Q]
    (cts : Fin k → Ciphertext d Q) :
    deserializeRLWECtVecFixed k d Q (serializeRLWECtVecFixed cts) = cts := by
  have hQ : Q < 2 ^ Q.size := Nat.size_le.mp le_rfl
  rw [serializeRLWECtVecFixed_eq_toBinary]
  funext r
  refine Ciphertext.ext (Negacyclic.ext (funext fun t => ?_)) (Negacyclic.ext (funext fun t => ?_))
  · have hlt := Cslib.Matrix.binaryEntry_lt (d + d) Q.size
      (Cslib.Matrix.toBinary (rlweCtVecToMatrix cts)) r.val t.val
    have hbin := Cslib.Matrix.binaryEntry_toBinary (rlweCtVecToMatrix cts) r ⟨t.val, by omega⟩
    simp only [rlweCtVecToMatrix, t.isLt, ↓reduceDIte] at hbin
    have hnat : Cslib.Matrix.binaryEntry (d + d) Q.size
        (Cslib.Matrix.toBinary (rlweCtVecToMatrix cts)) r.val t.val =
        ((cts r).mask.coeffs t).val := by
      have h := congrArg ZMod.val hbin
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans hQ)] at h
    simp only [deserializeRLWECtVecFixed, Negacyclic.coeffs_ofCoeffs, hnat, ZMod.natCast_zmod_val]
  · have hlt := Cslib.Matrix.binaryEntry_lt (d + d) Q.size
      (Cslib.Matrix.toBinary (rlweCtVecToMatrix cts)) r.val (d + t.val)
    have hbin := Cslib.Matrix.binaryEntry_toBinary (rlweCtVecToMatrix cts) r ⟨d + t.val, by omega⟩
    have hge : ¬ (d + t.val < d) := by omega
    have hsub : d + t.val - d = t.val := by omega
    simp only [rlweCtVecToMatrix, hge, ↓reduceDIte, hsub, Fin.eta] at hbin
    have hnat : Cslib.Matrix.binaryEntry (d + d) Q.size
        (Cslib.Matrix.toBinary (rlweCtVecToMatrix cts)) r.val (d + t.val) =
        ((cts r).body.coeffs t).val := by
      have h := congrArg ZMod.val hbin
      rwa [ZMod.val_natCast_of_lt hlt,
        ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans hQ)] at h
    simp only [deserializeRLWECtVecFixed, Negacyclic.coeffs_ofCoeffs, hnat, ZMod.natCast_zmod_val]

private theorem rowVec_ofBinary_take_drop {k w : ℕ} (v : Fin k → ZMod (2 ^ w)) (rest : List Bool) :
    Cslib.Matrix.ofBinary 1 k w
        ((Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v) ++ rest).take (k * w)) 0 =
        v ∧
      (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v) ++ rest).drop (k * w) =
        rest := by
  have hlen : (Cslib.Matrix.toBinary (_root_.Matrix.of fun _ : Fin 1 => v)).length = k * w := by
    simpa only [Nat.one_mul] using
      Cslib.Matrix.length_toBinary (_root_.Matrix.of fun _ : Fin 1 => v)
  refine ⟨?_, List.drop_left' hlen⟩
  rw [List.take_left' hlen]
  exact congrArg (fun M => M 0)
    (Cslib.Matrix.ofBinary_toBinary (_root_.Matrix.of fun _ : Fin 1 => v))

/-- Total fixed-width binary deserializer for a `HintlessQuery P`, matching
`HintlessPIR.serializeHintlessQueryFixed`. -/
@[expose] def deserializeHintlessQueryFixed (P : HintlessPIRParams) (word : List Bool) :
    HintlessQuery P where
  qVec := Cslib.Matrix.ofBinary 1 P.c P.w (word.take (P.c * P.w)) 0
  ctS := deserializeRLWECtVecFixed P.n P.d P.Q (word.drop (P.c * P.w))

/-- Exact round-trip for fixed-width HintlessPIR query serialization under `[NeZero P.Q]`. -/
@[simp] theorem deserializeHintlessQueryFixed_serialize {P : HintlessPIRParams} [NeZero P.Q]
    (q : HintlessQuery P) :
    deserializeHintlessQueryFixed P (serializeHintlessQueryFixed q) = q := by
  rcases q with ⟨qVec, ctS⟩
  have h := rowVec_ofBinary_take_drop qVec (serializeRLWECtVecFixed ctS)
  simp only [deserializeHintlessQueryFixed, serializeHintlessQueryFixed, h.1, h.2,
    deserializeRLWECtVecFixed_serialize]

/-- Total fixed-width binary deserializer for a `HintlessAnswer P`, matching
`HintlessPIR.serializeHintlessAnswerFixed`. -/
@[expose] def deserializeHintlessAnswerFixed (P : HintlessPIRParams) (word : List Bool) :
    HintlessAnswer P where
  ans := Cslib.Matrix.ofBinary 1 P.r P.w (word.take (P.r * P.w)) 0
  ctH := deserializeRLWECtVecFixed P.numBlocks P.d P.Q (word.drop (P.r * P.w))

/-- Exact round-trip for fixed-width HintlessPIR answer serialization under `[NeZero P.Q]`. -/
@[simp] theorem deserializeHintlessAnswerFixed_serialize {P : HintlessPIRParams} [NeZero P.Q]
    (a : HintlessAnswer P) :
    deserializeHintlessAnswerFixed P (serializeHintlessAnswerFixed a) = a := by
  rcases a with ⟨ans, ctH⟩
  have h := rowVec_ofBinary_take_drop ans (serializeRLWECtVecFixed ctH)
  simp only [deserializeHintlessAnswerFixed, serializeHintlessAnswerFixed, h.1, h.2,
    deserializeRLWECtVecFixed_serialize]

/-! ### 2. Zero-Hint HintlessPIR `OfflineOnlineCPIR` Definition -/

/-- Zero-hint HintlessPIR instantiated as an `OfflineOnlineCPIR` protocol on a single shared
sampler:
* `CRS`: public `P.c × P.n` matrix `A` over `ZMod P.q` (`LWE.sampleMatrix`).
* `clientSetup`: empty (`0` setup upload bits).
* `serverPreprocess`: precomputes and caches `H = simplePIRHint D A` inside `ServerState` and
  sends `hintWire = []` (`0` offline hint bits).
* `query`: draws `s ← LWE.sampleVector P.n P.w` (lifted via centered `valMinAbs`, giving
  `|s_int k| ≤ P.q / 2`), `e ← replicateFin P.c (sampleCenteredBinomial η)`, uniform RLWE secret
  `s_r`, uniform RLWE mask `A_r`, and centered-binomial RLWE noise `e_r` with parameter `η_rlwe`,
  then serializes `hintlessQuery` via `serializeHintlessQueryFixed`.
* `answer` / `reconstruct`: decode fixed-width wires, evaluate the server-cached hint homomorphic
  product, and reconstruct via `hintlessDecode`. -/
@[expose] noncomputable def hintlessPIROfflineOnline (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe : ℕ) : OfflineOnlineCPIR (Fin P.r × Fin P.c) (Fin (2 ^ P.B)) where
  CRS _ := _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q)
  ClientSetupState _ := Unit
  ServerState _ := _root_.Matrix (Fin P.r) (Fin P.n) (ZMod P.q)
  ClientState _ := _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q)
  QueryState _ := Negacyclic (ZMod P.Q) P.d
  sampleCRS _ := LWE.sampleMatrix P.c P.n P.w
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ D A _ := pure (simplePIRHint D A, [])
  clientInit _ _ A _ := A
  query _ A idx := do
    let s ← LWE.sampleVector P.n P.w
    let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
    let s_r ← ProbComp.uniform (Fin 1 → Fin P.d → ZMod P.Q)
    let A_r ← ProbComp.uniform (_root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
    let e_r ← OracleComp.replicateFin P.n
      (OracleComp.replicateFin P.d (ProbComp.sampleCenteredBinomial η_rlwe))
    let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
      (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
      (fun k => Negacyclic.ofCoeffs (e_r k))
    return (A, Negacyclic.ofCoeffs (s_r 0), serializeHintlessQueryFixed q)
  answer _ D H qWord :=
    let q := deserializeHintlessQueryFixed P qWord
    let a : HintlessAnswer P :=
      { ans := simplePIROnlineAnswer D q.qVec
        ctH := fun b =>
          { mask := ∑ k : Fin P.n, ((q.ctS k).mulConst (castPoly (hintBlockPoly P H b k))).mask
            body := ∑ k : Fin P.n, ((q.ctS k).mulConst (castPoly (hintBlockPoly P H b k))).body } }
    (H, serializeHintlessAnswerFixed a)
  reconstruct _ idx _ s_rlwe aWord :=
    hintlessDecode P s_rlwe (deserializeHintlessAnswerFixed P aWord) idx.1

/-! ### 3. Concrete Wire Communication Bounds -/

/-- `hintlessPIROfflineOnline` sends `0` client-to-server setup upload bits. -/
theorem hasSetupUploadBound_hintlessPIROfflineOnline (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe : ℕ) : (hintlessPIROfflineOnline P η η_rlwe).HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `hintlessPIROfflineOnline` sends `0` offline database-hint bits (the server caches
`simplePIRHint D A` locally and transmits `[]`, so `clientInit_db_indep_of_hintBound_zero`
applies). -/
theorem hasHintBound_hintlessPIROfflineOnline (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe : ℕ) : (hintlessPIROfflineOnline P η η_rlwe).HasHintBound 0 := by
  intro κ D crs cst0 setupWire sst0 hintWire _ _ hhint
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hhint
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hhint)).2]

private theorem hintlessPIROfflineOnline_wireBounds (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe Q : ℕ) :
    (hintlessPIROfflineOnline P η η_rlwe).HasUploadBound Q (fun _ => hintlessUploadBits P) ∧
      (hintlessPIROfflineOnline P η η_rlwe).HasDownloadBound Q
        (fun _ => hintlessDownloadBits P) := by
  have htrace : ∀ κ D (is : Fin Q → Fin P.r × Fin P.c)
      (tr : ExecutionTrace (hintlessPIROfflineOnline P η η_rlwe) κ Q),
      tr ∈ (ProbComp.eval ((hintlessPIROfflineOnline P η η_rlwe).runTrace κ D Q is)).support →
      ∀ k : Fin Q,
        (tr.queryWires k).length ≤ hintlessUploadBits P ∧
          (tr.answerWires k).length ≤ hintlessDownloadBits P := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨A, _, r1, _, r2, _, st, hst, rfl⟩
    have hb := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (B_up := hintlessUploadBits P) (B_down := hintlessDownloadBits P)
      (fun _ _ _ _ _ _ _ qW hq => by
        simp only [hintlessPIROfflineOnline] at hq
        supp_cases hq with ⟨s, _, e, _, s_r, A_r, e_r, _, rfl, rfl, rfl⟩
        simp only [hintlessPIROfflineOnline, serializeHintlessQueryFixed,
          serializeHintlessAnswerFixed, List.length_append, Cslib.Matrix.length_toBinary,
          length_serializeRLWECtVecFixed, hintlessUploadBits, hintlessDownloadBits, one_mul,
          le_refl, and_self])
      Q le_rfl st hst
    exact fun k => ⟨hb.1 k, hb.2 k⟩
  exact ⟨fun κ D is tr htr k => (htrace κ D is tr htr k).1,
    fun κ D is tr htr k => (htrace κ D is tr htr k).2⟩

/-- `hintlessPIROfflineOnline` uploads exactly `hintlessUploadBits P` bits per online query. -/
theorem hasUploadBound_hintlessPIROfflineOnline (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe Q : ℕ) :
    (hintlessPIROfflineOnline P η η_rlwe).HasUploadBound Q (fun _ => hintlessUploadBits P) :=
  (hintlessPIROfflineOnline_wireBounds P η η_rlwe Q).1

/-- `hintlessPIROfflineOnline` downloads exactly `hintlessDownloadBits P` bits per online query. -/
theorem hasDownloadBound_hintlessPIROfflineOnline (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe Q : ℕ) :
    (hintlessPIROfflineOnline P η η_rlwe).HasDownloadBound Q (fun _ => hintlessDownloadBits P) :=
  (hintlessPIROfflineOnline_wireBounds P η η_rlwe Q).2

/-! ### 4. Unbounded-Query Exact Correctness -/

/-- **Unbounded-query zero-error correctness of `hintlessPIROfflineOnline`**: under the outer
SimplePIR noise bound `2 * 2^B * (c * (2^B - 1) * η) < q` and the sharp inner RLWE noise bound
`2 * (q * (n * d * (q / 2) * η_rlwe) + (Q % q) * (n * (q / 2) * (q / 2))) < Q`, every supported
`Q`-query execution reconstructs `D (is k)` for every slot `k : Fin Q` with zero offline hint. -/
theorem isCorrect_hintlessPIROfflineOnline (P : HintlessPIRParams) [NeZero P.Q] (η η_rlwe : ℕ)
    (hBw : P.B < P.w)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * η) < P.q)
    (hQ_noise : 2 * (P.q * (P.n * P.d * (P.q / 2) * η_rlwe) +
      (P.Q % P.q) * (P.n * (P.q / 2) * (P.q / 2))) < P.Q) :
    (hintlessPIROfflineOnline P η η_rlwe).IsCorrect := by
  intro Q
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨A, _, r1, hr1, r2, hr2, st, hst, rfl⟩
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr1 hr2
  rcases Set.mem_singleton_iff.mp hr1 with rfl
  rcases Set.mem_singleton_iff.mp hr2 with rfl
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := hintlessPIROfflineOnline P η η_rlwe)
    (Inv := fun _ cst sst => cst = A ∧ sst = simplePIRHint D A)
    ⟨rfl, rfl⟩
    (fun k hk cst sst qs ⟨hcst, hsst⟩ cst' qst qW hq => by
      rcases hcst with rfl
      rcases hsst with rfl
      simp only [hintlessPIROfflineOnline] at hq
      supp_cases hq with ⟨s, _, e, he, s_r, A_r, e_r, he_r, rfl, rfl, rfl⟩
      have heBound : ∀ m, (e m).natAbs ≤ η := fun m =>
        (ProbComp.mem_support_sampleCenteredBinomial_iff η (e m)).mp
          ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he m)
      have herBound : ∀ m t, |(Negacyclic.ofCoeffs (e_r m)).coeffs t| ≤ η_rlwe := by
        intro m t
        have hm : (e_r m t).natAbs ≤ η_rlwe :=
          (ProbComp.mem_support_sampleCenteredBinomial_iff η_rlwe (e_r m t)).mp
            ((ProbComp.mem_support_replicateFin_iff _ _ _).mp
              ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he_r m) t)
        rw [Negacyclic.coeffs_ofCoeffs, ← Int.natCast_natAbs]
        exact_mod_cast hm
      have hsBound : ∀ m, |(s m).valMinAbs| ≤ (P.q / 2 : ℕ) := by
        intro m
        rw [← Int.natCast_natAbs]
        exact_mod_cast ZMod.natAbs_valMinAbs_le (s m)
      dsimp only [hintlessPIROfflineOnline]
      rw [deserializeHintlessQueryFixed_serialize, deserializeHintlessAnswerFixed_serialize]
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      exact hintlessPIR_correct P D cst s (fun m => (s m).valMinAbs) e
        (Negacyclic.ofCoeffs (s_r 0)) (fun m => Negacyclic.ofCoeffs (A_r m 0))
        (fun m => Negacyclic.ofCoeffs (e_r m)) _ _ η (P.q / 2) η_rlwe
        hBw heBound (fun m => ZMod.coe_valMinAbs (s m)) hsBound herBound hLWE_noise hQ_noise)
    Q le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

/-! ### 5. Concrete Adaptive `Q`-Query Privacy (Zero Circular Security) -/

/-- Lift a rank-1 `n × 1` Module-LWE pair `(A_r, b_r)` into `n` RLWE ciphertexts encrypting the
centered scaled LWE secret `(Q / q) · (s k).valMinAbs` in the constant coefficient of slot `k`. -/
@[expose] def moduleLWEPairToRLWECtVecCentered (P : HintlessPIRParams)
    (s : Fin P.n → ZMod P.q)
    (p : _root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q)) :
    Fin P.n → Ciphertext P.d P.Q :=
  fun k =>
    { mask := Negacyclic.ofCoeffs (p.1 k 0)
      body := Negacyclic.ofCoeffs fun t : Fin P.d =>
        p.2 k t + if t.val = 0 then
          (P.rlweScale : ZMod P.Q) * ((s k).valMinAbs : ZMod P.Q)
        else 0 }

private theorem moduleLWEPairToRLWECtVecCentered_uniform_eq (P : HintlessPIRParams) [NeZero P.Q]
    (s : Fin P.n → ZMod P.q) :
    (PMF.uniformOfFintype
        (_root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q))).map
        (moduleLWEPairToRLWECtVecCentered P s) =
      uniformRLWECtVecLaw P.n P.d P.Q := by
  let col0 : _root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q) ≃
      (Fin P.n → Fin P.d → ZMod P.Q) :=
    { toFun := fun A k => A k 0
      invFun := fun a => _root_.Matrix.of fun k _ => a k
      left_inv := fun A => by
        ext k j t
        rw [Fin.eq_zero j]
        rfl
      right_inv := fun _ => rfl }
  let e := Equiv.prodCongr col0 (Equiv.addRight fun (k : Fin P.n) (t : Fin P.d) =>
    if t.val = 0 then (P.rlweScale : ZMod P.Q) * ((s k).valMinAbs : ZMod P.Q) else 0)
  rw [uniformRLWECtVecLaw]
  relabel_uniform e

/-- Centered-binomial Module-LWE error law over `Fin P.n → Fin P.d → ZMod P.Q`. -/
@[expose] noncomputable def hintlessRLWEErrorLaw (P : HintlessPIRParams) (η_rlwe : ℕ) :
    PMF (Fin P.n → Fin P.d → ZMod P.Q) :=
  (ProbComp.eval (OracleComp.replicateFin P.n
    (OracleComp.replicateFin P.d (ProbComp.sampleCenteredBinomial η_rlwe)))).map
      fun e k t => (e k t : ZMod P.Q)

/-- Stateless per-query wire sampler for `hintlessPIROfflineOnline` on public matrix `A`. -/
@[expose] noncomputable def hintlessQueryWordLaw (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe : ℕ) (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (idx : Fin P.r × Fin P.c) : ProbComp (List Bool) := do
  let s ← LWE.sampleVector P.n P.w
  let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
  let s_r ← ProbComp.uniform (Fin 1 → Fin P.d → ZMod P.Q)
  let A_r ← ProbComp.uniform (_root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
  let e_r ← OracleComp.replicateFin P.n
    (OracleComp.replicateFin P.d (ProbComp.sampleCenteredBinomial η_rlwe))
  let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
    (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
    (fun k => Negacyclic.ofCoeffs (e_r k))
  return serializeHintlessQueryFixed q

/-- Index-independent uniform query wire simulator for `hintlessPIROfflineOnline`. -/
@[expose] noncomputable def hintlessSimQueryWord (P : HintlessPIRParams) [NeZero P.Q] :
    ProbComp (List Bool) := do
  let u ← LWE.sampleVector P.c P.w
  let p ← ProbComp.uniform ((Fin P.n → Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q))
  return serializeHintlessQueryFixed ⟨u, rlweCtVecOfCoeffs p⟩

private theorem hintlessPIROfflineOnline_stateless (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ : ℕ) :
    ∀ (crs : (hintlessPIROfflineOnline P η η_rlwe).CRS κ)
      (cst0 : (hintlessPIROfflineOnline P η η_rlwe).ClientSetupState κ)
      (_setupWire hintWire : List Bool) (idx : Fin P.r × Fin P.c),
      let cst := (hintlessPIROfflineOnline P η η_rlwe).clientInit κ cst0 crs hintWire
      (ProbComp.eval ((hintlessPIROfflineOnline P η η_rlwe).query κ cst idx)).map
          (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (hintlessQueryWordLaw P η η_rlwe crs idx)).map (fun qW => (cst, qW)) := by
  intro crs cst0 _setupWire hintWire idx
  simp [hintlessPIROfflineOnline, hintlessQueryWordLaw, pmf_norm]

private theorem hintlessQuery_ctS_eq_moduleLWEPairCentered (P : HintlessPIRParams)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_r : Fin 1 → Fin P.d → ZMod P.Q)
    (A_r : _root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
    (e_r : Fin P.n → Fin P.d → ℤ) :
    (hintlessQuery P A s (fun k => (s k).valMinAbs) e j
      (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
      (fun k => Negacyclic.ofCoeffs (e_r k))).ctS =
      moduleLWEPairToRLWECtVecCentered P s
        (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod P.Q)) := by
  funext k
  refine Ciphertext.ext rfl (Negacyclic.ext (funext fun t => ?_))
  have hmul : (Negacyclic.ofCoeffs (A_r k 0) * Negacyclic.ofCoeffs (s_r 0)).coeffs t =
      moduleSISMap A_r s_r k t := by
    have h := congrFun (congrArg Negacyclic.coeffs
      (congrFun (ofCoeffs_comp_moduleSISMap A_r s_r) k)) t
    simp only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, _root_.Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, _root_.Matrix.map_apply] at h
    exact h.symm
  simp only [hintlessQuery, moduleLWEPairToRLWECtVecCentered, ModuleLWE.sample,
    Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_ofCoeffs, hmul,
    Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Negacyclic.coeffs_one, castPoly, coeffs_mapPoly, Int.coe_castRingHom, mul_ite, mul_one,
    mul_zero]
  exact add_right_comm _ _ _

private theorem hintlessQuery_eq_moduleLWEPairCentered (P : HintlessPIRParams)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_r : Fin 1 → Fin P.d → ZMod P.Q)
    (A_r : _root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
    (e_r : Fin P.n → Fin P.d → ℤ) :
    hintlessQuery P A s (fun k => (s k).valMinAbs) e j
      (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
      (fun k => Negacyclic.ofCoeffs (e_r k)) =
      ⟨simplePIROnlineQuery P.B A s e j, moduleLWEPairToRLWECtVecCentered P s
        (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod P.Q))⟩ := by
  have hct := hintlessQuery_ctS_eq_moduleLWEPairCentered P A s e j s_r A_r e_r
  cases hq : hintlessQuery P A s (fun k => (s k).valMinAbs) e j
    (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
    (fun k => Negacyclic.ofCoeffs (e_r k)) with
  | mk qv ct =>
    have hqv : qv = simplePIROnlineQuery P.B A s e j := congrArg HintlessQuery.qVec hq.symm
    have hct' : ct = moduleLWEPairToRLWECtVecCentered P s
        (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod P.Q)) := by
      simpa only [hq] using hct
    subst hqv
    subst hct'
    rfl

private theorem hintlessQueryWordLaw_eq_moduleLWE (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ : ℕ) (A : (hintlessPIROfflineOnline P η η_rlwe).CRS κ)
    (idx : Fin P.r × Fin P.c) :
    hintlessQueryWordLaw P η η_rlwe A idx = (do
      let s ← LWE.sampleVector P.n P.w
      let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
      let s_r ← ProbComp.uniform (Fin 1 → Fin P.d → ZMod P.Q)
      let A_r ← ProbComp.uniform (_root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
      let e_r ← OracleComp.replicateFin P.n
        (OracleComp.replicateFin P.d (ProbComp.sampleCenteredBinomial η_rlwe))
      return serializeHintlessQueryFixed ⟨simplePIROnlineQuery P.B A s e idx.2,
        moduleLWEPairToRLWECtVecCentered P s
          (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod P.Q))⟩) := by
  simp only [hintlessQueryWordLaw]
  simp_rw [hintlessQuery_eq_moduleLWEPairCentered P A]

private noncomputable def hintlessStepMidGame (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ Q : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline P η η_rlwe) κ Q)
    (Adv : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool)
    (t : Fin Q) : Game := ProbComp.eval do
  let A ← LWE.sampleMatrix P.c P.n P.w
  let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
  let idx_t := strat.choose t A [] hist
  let s ← LWE.sampleVector P.n P.w
  let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
  let p ← ProbComp.uniform ((Fin P.n → Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q))
  let q_t := serializeHintlessQueryFixed
    ⟨simplePIROnlineQuery P.B A s e idx_t.2, rlweCtVecOfCoeffs p⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat
    (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
    (Fin.snoc hist q_t)
  Adv (A, [], fun k => qs (Fin.cast (by omega) k))

private noncomputable def hintlessStepMLWEDist (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ Q : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline P η η_rlwe) κ Q)
    (Adv : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool)
    (t : Fin Q)
    (A_r : _root_.Matrix (Fin P.n) (Fin 1) (Fin P.d → ZMod P.Q))
    (b_r : Fin P.n → Fin P.d → ZMod P.Q) : ProbComp Bool := do
  let A ← LWE.sampleMatrix P.c P.n P.w
  let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
  let idx_t := strat.choose t A [] hist
  let s ← LWE.sampleVector P.n P.w
  let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
  let q_t := serializeHintlessQueryFixed
    ⟨simplePIROnlineQuery P.B A s e idx_t.2, moduleLWEPairToRLWECtVecCentered P s (A_r, b_r)⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat
    (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
    (Fin.snoc hist q_t)
  Adv (A, [], fun k => qs (Fin.cast (by omega) k))

private noncomputable def hintlessStepLWEDist (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ Q : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline P η η_rlwe) κ Q)
    (Adv : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool)
    (t : Fin Q)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (b : Fin P.c → ZMod P.q) : ProbComp Bool := do
  let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
  let idx_t := strat.choose t A [] hist
  let p ← ProbComp.uniform ((Fin P.n → Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q))
  let q_t := serializeHintlessQueryFixed
    ⟨b + fun k => if k = idx_t.2 then lweBlockScale P.w P.B else 0, rlweCtVecOfCoeffs p⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat
    (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
    (Fin.snoc hist q_t)
  Adv (A, [], fun k => qs (Fin.cast (by omega) k))

private theorem hintlessPIROfflineOnline_step_advantage_le (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ Q : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline P η η_rlwe) κ Q)
    (Adv : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool)
    (t : Fin Q) :
    Game.advantage
        ((hintlessPIROfflineOnline P η η_rlwe).hybridStepGame κ Q strat
          (hintlessQueryWordLaw P η η_rlwe) (fun _ => hintlessSimQueryWord P) Adv t false)
        ((hintlessPIROfflineOnline P η η_rlwe).hybridStepGame κ Q strat
          (hintlessQueryWordLaw P η η_rlwe) (fun _ => hintlessSimQueryWord P) Adv t true) ≤
      ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin P.d → ZMod P.Q))
        (hintlessRLWEErrorLaw P η_rlwe) (hintlessStepMLWEDist P η η_rlwe κ Q strat Adv t) +
      LWE.advantage (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
        (PMF.pi fun _ : Fin P.c => LWE.noiseLaw P.w η)
        (hintlessStepLWEDist P η η_rlwe κ Q strat Adv t) := by
  have h1 : ProbComp.eval ((hintlessPIROfflineOnline P η η_rlwe).sampleCRS κ) =
      PMF.uniformOfFintype (_root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q)) :=
    LWE.eval_sampleMatrix P.c P.n P.w
  have h2 : ∀ A, ProbComp.eval ((hintlessPIROfflineOnline P η η_rlwe).clientSetup κ A) =
      @PMF.pure ((hintlessPIROfflineOnline P η η_rlwe).ClientSetupState κ × List Bool) ((), []) :=
    fun _ => ProbComp.eval_pure _
  have hReal : (hintlessPIROfflineOnline P η η_rlwe).hybridStepGame κ Q strat
      (hintlessQueryWordLaw P η η_rlwe) (fun _ => hintlessSimQueryWord P) Adv t false =
      ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin P.d → ZMod P.Q))
        (hintlessRLWEErrorLaw P η_rlwe) (hintlessStepMLWEDist P η η_rlwe κ Q strat Adv t) := by
    simp only [OfflineOnlineCPIR.hybridStepGame, ModuleLWE.realGame, ModuleLWE.eval_realExperiment,
      hintlessRLWEErrorLaw, hintlessStepMLWEDist, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      h1, h2, LWE.eval_sampleMatrix]
    pmf_swap
    rw [hintlessQueryWordLaw_eq_moduleLWE]
    simp only [pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  have hMid1 : hintlessStepMidGame P η η_rlwe κ Q strat Adv t =
      ModuleLWE.randomGame (hintlessStepMLWEDist P η η_rlwe κ Q strat Adv t) := by
    rw [ModuleLWE.randomGame_eq]
    simp only [hintlessStepMidGame, hintlessStepMLWEDist, pmf_norm, ProbComp.eval_uniform]
    pmf_swap
    rename_i A hist s e
    have hu := congrArg (fun μ => μ.bind fun ctS =>
      (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix
        (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat
        (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
        (Fin.snoc hist (serializeHintlessQueryFixed
          ⟨simplePIROnlineQuery P.B A s e (strat.choose t A [] hist).2, ctS⟩)))).bind
        fun qs => ProbComp.eval (Adv (A, [], fun k => qs (Fin.cast (by omega) k))))
      (moduleLWEPairToRLWECtVecCentered_uniform_eq P s)
    rw [uniformRLWECtVecLaw, PMF.bind_map, PMF.bind_map] at hu
    exact hu.symm
  have hMid2 : hintlessStepMidGame P η η_rlwe κ Q strat Adv t =
      LWE.realGame (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
        (PMF.pi fun _ : Fin P.c => LWE.noiseLaw P.w η)
        (hintlessStepLWEDist P η η_rlwe κ Q strat Adv t) := by
    simp only [hintlessStepMidGame, LWE.realGame, LWE.eval_realExperiment, hintlessStepLWEDist,
      ← LWE.eval_errorVector_mod P.c P.w η, LWE.eval_sampleMatrix, LWE.eval_sampleVector,
      simplePIROnlineQuery, pmf_norm]
    pmf_swap
  have hUnif : (hintlessPIROfflineOnline P η η_rlwe).hybridStepGame κ Q strat
      (hintlessQueryWordLaw P η η_rlwe) (fun _ => hintlessSimQueryWord P) Adv t true =
      LWE.randomGame (hintlessStepLWEDist P η η_rlwe κ Q strat Adv t) := by
    simp only [OfflineOnlineCPIR.hybridStepGame, LWE.randomGame, LWE.eval_randomExperiment,
      hintlessSimQueryWord, hintlessStepLWEDist, ↓reduceIte, pmf_norm, h1, h2,
      LWE.eval_sampleVector, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun A => ?_)
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun hist => ?_)
    let shift : Fin P.c → ZMod P.q :=
      fun k => if k = (strat.choose t A [] hist).2 then lweBlockScale P.w P.B else 0
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift) fun u => _).symm
  rw [hReal, hUnif]
  game_trans [hintlessStepMidGame P η η_rlwe κ Q strat Adv t] using [by rw [hMid1], by rw [hMid2]]
  exact le_rfl

/-- **Concrete `2 * Q`-term ideal-view adaptive privacy bound for `hintlessPIROfflineOnline`
(zero circular security)**: at fixed parameters `P`, the advantage of distinguishing
`multiQueryServerView` under any adaptive `Q`-query strategy `strat` from the index-independent
ideal view `idealMultiQueryView (fun _ => hintlessSimQueryWord P)` is bounded by `∑ t : Fin Q,
(ModuleLWE.advantage ... + LWE.advantage ...)`. Matches `HintlessPIR.hintlessPIR_query_advantage_le`
at `Q = 1`; asymptotic scaled-parameter `IsMultiQueryCompPrivate` is tracked under `#12909`. -/
theorem hintlessPIROfflineOnline_ideal_advantage_le (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ Q : ℕ) (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline P η η_rlwe) κ Q)
    (Adv : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) :
    Game.advantage
        ((ProbComp.eval ((hintlessPIROfflineOnline P η η_rlwe).multiQueryServerView κ D Q
          strat)).bind fun v => ProbComp.eval (Adv v))
        ((ProbComp.eval ((hintlessPIROfflineOnline P η η_rlwe).idealMultiQueryView κ Q
          (fun _ => hintlessSimQueryWord P))).bind fun v => ProbComp.eval (Adv v)) ≤
      ∑ t : Fin Q,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin P.d → ZMod P.Q))
          (hintlessRLWEErrorLaw P η_rlwe) (fun A_r b_r => do
            let A ← LWE.sampleMatrix P.c P.n P.w
            let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
            let idx_t := strat.choose t A [] hist
            let s ← LWE.sampleVector P.n P.w
            let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
            let q_t := serializeHintlessQueryFixed
              ⟨simplePIROnlineQuery P.B A s e idx_t.2,
                moduleLWEPairToRLWECtVecCentered P s (A_r, b_r)⟩
            let qs ← OfflineOnlineCPIR.runStatelessSuffix
              (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat
              (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
              (Fin.snoc hist q_t)
            Adv (A, [], fun k => qs (Fin.cast (by omega) k))) +
        LWE.advantage (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
          (PMF.pi fun _ : Fin P.c => LWE.noiseLaw P.w η) (fun A b => do
            let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
            let idx_t := strat.choose t A [] hist
            let p ← ProbComp.uniform
              ((Fin P.n → Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q))
            let q_t := serializeHintlessQueryFixed
              ⟨b + fun k => if k = idx_t.2 then lweBlockScale P.w P.B else 0,
                rlweCtVecOfCoeffs p⟩
            let qs ← OfflineOnlineCPIR.runStatelessSuffix
              (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat
              (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
              (Fin.snoc hist q_t)
            Adv (A, [], fun k => qs (Fin.cast (by omega) k)))) :=
  (OfflineOnlineCPIR.multiQueryAdvantage_ideal_le_sum
    (hintlessPIROfflineOnline_stateless P η η_rlwe κ)).trans
    (Finset.sum_le_sum fun t _ =>
      hintlessPIROfflineOnline_step_advantage_le P η η_rlwe κ Q strat Adv t)

/-- **Concrete `Q`-query adaptive privacy bound for `hintlessPIROfflineOnline` (zero circular
security)**: at fixed parameters `P`, for any database `D`, adaptive strategies `strat₀, strat₁`,
and distinguisher `Adv`, `multiQueryAdvantage` is bounded by the `2 * Q`-term
`ModuleLWE.advantage + LWE.advantage` sum for `strat₀` plus the corresponding sum for `strat₁`.
Asymptotic scaled-parameter `IsMultiQueryCompPrivate` is tracked under `#12909`. -/
theorem hintlessPIROfflineOnline_multiQueryAdvantage_le (P : HintlessPIRParams) [NeZero P.Q]
    (η η_rlwe κ Q : ℕ) (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (strat₀ strat₁ : AdaptiveQueryStrategy (hintlessPIROfflineOnline P η η_rlwe) κ Q)
    (Adv : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) :
    (hintlessPIROfflineOnline P η η_rlwe).multiQueryAdvantage κ D Q strat₀ strat₁ Adv ≤
      (∑ t : Fin Q,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin P.d → ZMod P.Q))
          (hintlessRLWEErrorLaw P η_rlwe) (fun A_r b_r => do
            let A ← LWE.sampleMatrix P.c P.n P.w
            let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
            let idx_t := strat₀.choose t A [] hist
            let s ← LWE.sampleVector P.n P.w
            let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
            let q_t := serializeHintlessQueryFixed
              ⟨simplePIROnlineQuery P.B A s e idx_t.2,
                moduleLWEPairToRLWECtVecCentered P s (A_r, b_r)⟩
            let qs ← OfflineOnlineCPIR.runStatelessSuffix
              (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat₀
              (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
              (Fin.snoc hist q_t)
            Adv (A, [], fun k => qs (Fin.cast (by omega) k))) +
        LWE.advantage (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
          (PMF.pi fun _ : Fin P.c => LWE.noiseLaw P.w η) (fun A b => do
            let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
            let idx_t := strat₀.choose t A [] hist
            let p ← ProbComp.uniform
              ((Fin P.n → Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q))
            let q_t := serializeHintlessQueryFixed
              ⟨b + fun k => if k = idx_t.2 then lweBlockScale P.w P.B else 0,
                rlweCtVecOfCoeffs p⟩
            let qs ← OfflineOnlineCPIR.runStatelessSuffix
              (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat₀
              (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
              (Fin.snoc hist q_t)
            Adv (A, [], fun k => qs (Fin.cast (by omega) k))))) +
      (∑ t : Fin Q,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin P.d → ZMod P.Q))
          (hintlessRLWEErrorLaw P η_rlwe) (fun A_r b_r => do
            let A ← LWE.sampleMatrix P.c P.n P.w
            let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
            let idx_t := strat₁.choose t A [] hist
            let s ← LWE.sampleVector P.n P.w
            let e ← OracleComp.replicateFin P.c (ProbComp.sampleCenteredBinomial η)
            let q_t := serializeHintlessQueryFixed
              ⟨simplePIROnlineQuery P.B A s e idx_t.2,
                moduleLWEPairToRLWECtVecCentered P s (A_r, b_r)⟩
            let qs ← OfflineOnlineCPIR.runStatelessSuffix
              (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat₁
              (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
              (Fin.snoc hist q_t)
            Adv (A, [], fun k => qs (Fin.cast (by omega) k))) +
        LWE.advantage (PMF.uniformOfFintype (Fin P.n → ZMod P.q))
          (PMF.pi fun _ : Fin P.c => LWE.noiseLaw P.w η) (fun A b => do
            let hist ← OfflineOnlineCPIR.runIdealLoop (hintlessSimQueryWord P) t.val
            let idx_t := strat₁.choose t A [] hist
            let p ← ProbComp.uniform
              ((Fin P.n → Fin P.d → ZMod P.Q) × (Fin P.n → Fin P.d → ZMod P.Q))
            let q_t := serializeHintlessQueryFixed
              ⟨b + fun k => if k = idx_t.2 then lweBlockScale P.w P.B else 0,
                rlweCtVecOfCoeffs p⟩
            let qs ← OfflineOnlineCPIR.runStatelessSuffix
              (P := hintlessPIROfflineOnline P η η_rlwe) A [] strat₁
              (hintlessQueryWordLaw P η η_rlwe A) (t.val + 1) (Q - (t.val + 1)) (by omega)
              (Fin.snoc hist q_t)
            Adv (A, [], fun k => qs (Fin.cast (by omega) k))))) := by
  unfold OfflineOnlineCPIR.multiQueryAdvantage
  refine (Game.advantage_triangle _
    ((ProbComp.eval ((hintlessPIROfflineOnline P η η_rlwe).idealMultiQueryView κ Q
      (fun _ => hintlessSimQueryWord P))).bind fun v => ProbComp.eval (Adv v)) _).trans
    (add_le_add (hintlessPIROfflineOnline_ideal_advantage_le P η η_rlwe κ Q D strat₀ Adv) ?_)
  rw [Game.advantage_comm]
  exact hintlessPIROfflineOnline_ideal_advantage_le P η η_rlwe κ Q D strat₁ Adv

end Cslib.Crypto.Protocols.PIR.Computational
