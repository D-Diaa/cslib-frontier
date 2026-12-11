/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security

import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Zero-Hint ReInsPIRe Instantiation of `OfflineOnlineCPIR`

Instantiates the unified `OfflineOnlineCPIR` interface (tracked under `#12909`) with single-table
(`P = 1`) ReInsPIRe [AkhavanMahdaviPatelSeoYeo2026] of
`CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.{Core,Security}`:

* **CRS**: uniform public LWE masks `a : Fin N → Fin d → ZMod q` (`d = 2 ^ m`), shared by all
  online queries (the seed-expanded public masks of ReInsPIRe).
* **Client setup upload**: empty (`HasSetupUploadBound 0`).
* **Server preprocessing / DB hint**: the server keeps the CRS masks and sends `hintWire = []`
  (**`HasHintBound 0`**).
* **Online rounds**: each query samples a fresh secret `s`, a fresh InspiRING 2-KSK key bundle
  `kb(s)`, and fresh errors, and uploads `encodeReInsPIReUpload ⟨kb, a * s + e + Δ e_idx⟩`; the
  server answers with `encodeReInsPIReDownload (reinspireAnswer ...)`. Exact wire bounds follow from
  `reinspire_communication_bits_eq`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.reinspireOfflineOnline`: the zero-hint ReInsPIRe
  `OfflineOnlineCPIR (Fin N) (Fin W → ZMod F.p)` protocol.
* `reinspireSecretSamp`, `reinspireKskErrSamp`, `reinspireQueryErrSamp`, `reinspireKeyBundleSamp`:
  `ProbComp` samplers realizing `F.secretLaw`, `F.kskErrorLaw`, `F.queryErrorLaw`, and
  `InspiRING.keyBundleLaw` exactly.
* `reinspireQueryWordLaw`, `reinspireSimQueryWord`, `reinspireStepDist`, `reinspireCircAdv`,
  `reinspireMLWEAdv`: stateless query law, uniform simulator, per-slot hybrid distinguisher, and the
  concrete per-slot circular-security and Module-LWE advantages.

## Main results

* `hasSetupUploadBound_reinspireOfflineOnline`, `hasHintBound_reinspireOfflineOnline`,
  `hasUploadBound_reinspireOfflineOnline`, `hasDownloadBound_reinspireOfflineOnline`: exact wire
  bounds `0`, `0`, `2 * ℓ * 2 * d * clog 2 q + N * clog 2 q`,
  `⌈W / d⌉ * d * (clog 2 qA + clog 2 qB)`.
* `isCorrect_reinspireOfflineOnline`: unbounded-query exact correctness under `F.ValidMargin N W`
  via `reinspire_correct` and the codec round trips.
* `reinspireOfflineOnline_multiQueryAdvantage_le`: concrete `Q`-query adaptive privacy bound by
  `∑ t, (reinspireCircAdv + reinspireMLWEAdv)` for both strategies, where the two terms are exactly
  the concrete games underlying `InspiRING.AutomorphCircularSecure` and `DecisionModuleLWEWith`
  (via `InspiRING.keyBundle_and_queries_advantage_le`).
* `reinspireSingleServerCPIR_toOfflineOnline_isMultiQueryCompPrivate`: asymptotic uniform
  strict-PPT `Q`-query adaptive privacy of the stateless bridge
  `(reinspireSingleServerCPIR F N W).toOfflineOnline` from
  `reinspire_isPartitionedCPIR_of_automorphCircularSecure`.

## Scope and modeling boundaries

* **Security model**: honest-but-curious server observing `(a, [], (q_0, …, q_{Q-1}))`; the
  concrete bound is stated at fixed parameters, and the asymptotic statement is for the stateless
  bridge with fresh per-query masks (its native-residue sampler is only statistically close to the
  exact laws used here).
* **Original formalization**: packaging, samplers, and the adaptive hybrid reduction are original;
  no internal theorem numbers from [AkhavanMahdaviPatelSeoYeo2026] are claimed.

## References

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators NNReal _root_.Matrix

/-! ### 1. Exact `ProbComp` Samplers -/

/-- `ProbComp` sampler realizing `ReInsPIReFamily.cbdZModLaw q η`. -/
@[expose] noncomputable def reinspireCbdSamp (q η : ℕ) : ProbComp (ZMod q) :=
  (Int.cast : ℤ → ZMod q) <$> ProbComp.sampleCenteredBinomial η

/-- Secret sampler realizing `F.secretLaw κ` (uniform or i.i.d. centered binomial). -/
@[expose] noncomputable def reinspireSecretSamp (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    ProbComp (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
  match F.ηS with
  | none => ProbComp.uniform (Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ))
  | some η => OracleComp.replicateFin 1
      (OracleComp.replicateFin (2 ^ F.m κ) (reinspireCbdSamp (F.q κ) (η κ)))

/-- KSK error sampler realizing `F.kskErrorLaw κ`. -/
@[expose] noncomputable def reinspireKskErrSamp (F : ReInsPIReFamily) (κ : ℕ) :
    ProbComp (Negacyclic (ZMod (F.q κ)) (2 ^ F.m κ)) :=
  Negacyclic.ofCoeffs <$>
    OracleComp.replicateFin (2 ^ F.m κ) (reinspireCbdSamp (F.q κ) (F.ηKsk κ))

/-- Query error sampler realizing `F.queryErrorLaw N κ`. -/
@[expose] noncomputable def reinspireQueryErrSamp (F : ReInsPIReFamily) (N κ : ℕ) :
    ProbComp (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
  OracleComp.replicateFin N
    (OracleComp.replicateFin (2 ^ F.m κ) (reinspireCbdSamp (F.q κ) (F.ηE κ)))

/-- Key-switching-key sampler realizing `kskLaw ℓ b (eval errSamp) s s_in`. -/
@[expose] noncomputable def reinspireKskSamp {d q : ℕ} [NeZero q] (ℓ b : ℕ)
    (errSamp : ProbComp (Negacyclic (ZMod q) d)) (s s_in : Negacyclic (ZMod q) d) :
    ProbComp (KeySwitchKey d q ℓ) :=
  (fun f => ⟨fun j => ⟨(f j).1, (f j).2⟩⟩) <$> OracleComp.pi fun j : Fin ℓ => do
    let a ← ProbComp.uniform (Negacyclic (ZMod q) d)
    let e ← errSamp
    return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + e)

/-- InspiRING 2-KSK key-bundle sampler realizing `keyBundleLaw b ℓ (eval errSamp) s`. -/
@[expose] noncomputable def reinspireKeyBundleSamp {m q : ℕ} [NeZero q] (b ℓ : ℕ)
    (errSamp : ProbComp (Negacyclic (ZMod q) (2 ^ m))) (s : Negacyclic (ZMod q) (2 ^ m)) :
    ProbComp (KeyBundle (2 ^ m) q ℓ) := do
  let ksk5 ← reinspireKskSamp ℓ b errSamp s (galoisAutomorph 5 odd_five s)
  let kskNeg ← reinspireKskSamp ℓ b errSamp s
    (galoisAutomorph (2 * 2 ^ m - 1) (odd_two_mul_two_pow_sub_one m) s)
  return ⟨ksk5, kskNeg⟩

theorem eval_reinspireCbdSamp (q η : ℕ) :
    ProbComp.eval (reinspireCbdSamp q η) = ReInsPIReFamily.cbdZModLaw q η := by
  rw [reinspireCbdSamp, ProbComp.eval_map, ReInsPIReFamily.cbdZModLaw]

theorem eval_reinspireSecretSamp (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    ProbComp.eval (reinspireSecretSamp F κ) = F.secretLaw κ := by
  unfold reinspireSecretSamp ReInsPIReFamily.secretLaw
  cases F.ηS with
  | none => exact ProbComp.eval_uniform _
  | some η =>
    simp only [ProbComp.eval_replicateFin, eval_reinspireCbdSamp]

theorem eval_reinspireKskErrSamp (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)] :
    ProbComp.eval (reinspireKskErrSamp F κ) = F.kskErrorLaw κ := by
  rw [reinspireKskErrSamp, ProbComp.eval_map, ProbComp.eval_replicateFin]
  simp only [eval_reinspireCbdSamp, ReInsPIReFamily.kskErrorLaw]

theorem eval_reinspireQueryErrSamp (F : ReInsPIReFamily) (N κ : ℕ) [NeZero (F.q κ)] :
    ProbComp.eval (reinspireQueryErrSamp F N κ) = F.queryErrorLaw N κ := by
  simp only [reinspireQueryErrSamp, ProbComp.eval_replicateFin, eval_reinspireCbdSamp,
    ReInsPIReFamily.queryErrorLaw, ReInsPIReFamily.queryNoiseLaw]

theorem eval_reinspireKskSamp {d q : ℕ} [NeZero q] (ℓ b : ℕ)
    (errSamp : ProbComp (Negacyclic (ZMod q) d)) (s s_in : Negacyclic (ZMod q) d) :
    ProbComp.eval (reinspireKskSamp ℓ b errSamp s s_in) =
      kskLaw ℓ b (ProbComp.eval errSamp) s s_in := by
  simp only [reinspireKskSamp, kskLaw, ProbComp.eval_map, ProbComp.eval_pi, pmf_norm,
    ProbComp.eval_uniform]

theorem eval_reinspireKeyBundleSamp {m q : ℕ} [NeZero q] (b ℓ : ℕ)
    (errSamp : ProbComp (Negacyclic (ZMod q) (2 ^ m))) (s : Negacyclic (ZMod q) (2 ^ m)) :
    ProbComp.eval (reinspireKeyBundleSamp b ℓ errSamp s) =
      keyBundleLaw b ℓ (ProbComp.eval errSamp) s := by
  simp only [reinspireKeyBundleSamp, keyBundleLaw, pmf_norm, eval_reinspireKskSamp]

/-! ### 2. Zero-Hint ReInsPIRe `OfflineOnlineCPIR` Definition -/

/-- One-hot query plaintext `Δ e_idx` with `Δ = ⌊q / p⌋`. -/
@[expose] def reinspireMsg (F : ReInsPIReFamily) (N κ : ℕ) (idx : Fin N) :
    Fin N → ZMod (F.q κ) :=
  fun r => if r = idx then ((F.q κ / F.p : ℕ) : ZMod (F.q κ)) else 0

/-- Fixed-width ReInsPIRe upload wire carrying `(kb, bodies)` (the masks are the CRS). -/
@[expose] def reinspireQueryWord (F : ReInsPIReFamily) (N W κ : ℕ)
    (kb : KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ)) (bodies : Fin N → ZMod (F.q κ)) : List Bool :=
  encodeReInsPIReUpload (F.singleParams N W κ) ⟨kb, fun _ => bodies⟩

/-- **Zero-hint ReInsPIRe `OfflineOnlineCPIR` protocol** with CRS masks `a`: each query uploads a
fresh InspiRING key bundle and `N` LWE bodies under a fresh secret, and the server answers with
`⌈W / d⌉` packed asymmetric modulus-switched RLWE ciphertexts. -/
@[expose] noncomputable def reinspireOfflineOnline (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W : ℕ) : OfflineOnlineCPIR (Fin N) (Fin W → ZMod F.p) where
  CRS κ := Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)
  ClientSetupState _ := Unit
  ServerState κ := Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)
  ClientState κ := Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)
  QueryState κ := Negacyclic (ZMod (F.q κ)) (2 ^ F.m κ)
  sampleCRS κ := ProbComp.uniform (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ))
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ _ a _ := pure (a, [])
  clientInit _ _ a _ := a
  query κ a idx := do
    let s ← reinspireSecretSamp F κ
    let kb ← reinspireKeyBundleSamp (F.bDec κ) (F.ℓ κ) (reinspireKskErrSamp F κ)
      (Negacyclic.ofCoeffs (s 0))
    let e ← reinspireQueryErrSamp F N κ
    return (a, Negacyclic.ofCoeffs (s 0), reinspireQueryWord F N W κ kb
      (encryptLWEQueries (Negacyclic.ofCoeffs (s 0)) a (fun r => e r ⟨0, Nat.two_pow_pos _⟩)
        (reinspireMsg F N κ idx)).bodies)
  answer κ D a qWord :=
    (a, encodeReInsPIReDownload (F.singleParams N W κ)
      (reinspireAnswer (F.singleParams N W κ) (fun _ => D) (fun _ => a)
        ⟨(decodeReInsPIReUpload (F.singleParams N W κ) qWord).kb,
          (decodeReInsPIReUpload (F.singleParams N W κ) qWord).bodies⟩))
  reconstruct κ _ _ sPoly aWord :=
    reinspireDecode (F.singleParams N W κ) sPoly
      (decodeReInsPIReDownload (F.singleParams N W κ) aWord) ⟨0, Nat.zero_lt_one⟩

/-! ### 3. Concrete Wire Communication Bounds -/

/-- Per-query upload bits `2 * ℓ * 2 * d * clog 2 q + N * clog 2 q`. -/
@[expose] def reinspireUploadBits (F : ReInsPIReFamily) (N κ : ℕ) : ℕ :=
  2 * F.ℓ κ * 2 * 2 ^ F.m κ * Nat.clog 2 (F.q κ) + N * Nat.clog 2 (F.q κ)

/-- Per-query download bits `⌈W / d⌉ * d * (clog 2 qA + clog 2 qB)`. -/
@[expose] def reinspireDownloadBits (F : ReInsPIReFamily) (W κ : ℕ) : ℕ :=
  ((W + 2 ^ F.m κ - 1) / 2 ^ F.m κ) * 2 ^ F.m κ * (Nat.clog 2 (F.qA κ) + Nat.clog 2 (F.qB κ))

theorem length_reinspireQueryWord (F : ReInsPIReFamily) (N W κ : ℕ)
    (kb : KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ)) (bodies : Fin N → ZMod (F.q κ)) :
    (reinspireQueryWord F N W κ kb bodies).length = reinspireUploadBits F N κ := by
  have h := (reinspire_communication_bits_eq (F.singleParams N W κ) ⟨kb, fun _ => bodies⟩
    (fun _ => ⟨0, 0⟩)).1
  simpa [reinspireQueryWord, reinspireUploadBits, ReInsPIReParams.totalRows] using h

theorem length_encodeReInsPIReDownload_singleParams (F : ReInsPIReFamily) (N W κ : ℕ)
    (ans : Fin (F.singleParams N W κ).numBlocks →
      AsymRLWECt (F.singleParams N W κ).d (F.singleParams N W κ).qA (F.singleParams N W κ).qB) :
    (encodeReInsPIReDownload (F.singleParams N W κ) ans).length = reinspireDownloadBits F W κ := by
  have h := (reinspire_communication_bits_eq (F.singleParams N W κ)
    ⟨⟨⟨fun _ => 0⟩, ⟨fun _ => 0⟩⟩, fun _ _ => 0⟩ ans).2
  simpa [reinspireDownloadBits] using h

/-- `reinspireOfflineOnline` sends `0` setup upload bits. -/
theorem hasSetupUploadBound_reinspireOfflineOnline (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W : ℕ) : (reinspireOfflineOnline F N W).HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [reinspireOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `reinspireOfflineOnline` sends `0` offline hint bits, so `clientInit_db_indep_of_hintBound_zero`
applies. -/
theorem hasHintBound_reinspireOfflineOnline (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W : ℕ) : (reinspireOfflineOnline F N W).HasHintBound 0 := by
  intro κ D crs cst0 setupWire sst0 hintWire _ _ hhint
  simp only [reinspireOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hhint
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hhint)).2]

private theorem reinspireOfflineOnline_wireBounds (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W Q : ℕ) :
    (reinspireOfflineOnline F N W).HasUploadBound Q (reinspireUploadBits F N) ∧
      (reinspireOfflineOnline F N W).HasDownloadBound Q (reinspireDownloadBits F W) := by
  have htrace : ∀ κ D (is : Fin Q → Fin N)
      (tr : ExecutionTrace (reinspireOfflineOnline F N W) κ Q),
      tr ∈ (ProbComp.eval ((reinspireOfflineOnline F N W).runTrace κ D Q is)).support →
      ∀ k : Fin Q, (tr.queryWires k).length ≤ reinspireUploadBits F N κ ∧
        (tr.answerWires k).length ≤ reinspireDownloadBits F W κ := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨a, _, r1, _, r2, _, st, hst, rfl⟩
    have hb := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (B_up := reinspireUploadBits F N κ) (B_down := reinspireDownloadBits F W κ)
      (fun _ _ _ _ _ _ _ qW hq => by
        simp only [reinspireOfflineOnline] at hq
        supp_cases hq with ⟨s, _, kb, _, e, _, rfl, rfl, rfl⟩
        exact ⟨(length_reinspireQueryWord F N W κ _ _).le,
          (length_encodeReInsPIReDownload_singleParams F N W κ _).le⟩)
      Q le_rfl st hst
    exact fun k => ⟨hb.1 k, hb.2 k⟩
  exact ⟨fun κ D is tr htr k => (htrace κ D is tr htr k).1,
    fun κ D is tr htr k => (htrace κ D is tr htr k).2⟩

/-- Exact per-query upload bound `2 * ℓ * 2 * d * clog 2 q + N * clog 2 q` (via
`reinspire_communication_bits_eq`). -/
theorem hasUploadBound_reinspireOfflineOnline (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W Q : ℕ) : (reinspireOfflineOnline F N W).HasUploadBound Q (reinspireUploadBits F N) :=
  (reinspireOfflineOnline_wireBounds F N W Q).1

/-- Exact per-query download bound `⌈W / d⌉ * d * (clog 2 qA + clog 2 qB)` (via
`reinspire_communication_bits_eq`). -/
theorem hasDownloadBound_reinspireOfflineOnline (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W Q : ℕ) : (reinspireOfflineOnline F N W).HasDownloadBound Q (reinspireDownloadBits F W) :=
  (reinspireOfflineOnline_wireBounds F N W Q).2

/-! ### 4. Unbounded-Query Exact Correctness -/

private theorem exists_int_of_mem_support_reinspireCbdSamp {q η : ℕ} {x : ZMod q}
    (hx : x ∈ (ProbComp.eval (reinspireCbdSamp q η)).support) :
    ∃ z : ℤ, |z| ≤ η ∧ (z : ZMod q) = x := by
  simp only [reinspireCbdSamp] at hx
  supp_cases hx with ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  have h := (ProbComp.mem_support_sampleCenteredBinomial_iff η z).mp hz
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

/-- Every supported secret of `reinspireSecretSamp` lifts to an integer polynomial bounded by
`F.secretBound κ` (centered lift for uniform secrets). -/
theorem exists_int_of_mem_support_reinspireSecretSamp (F : ReInsPIReFamily) (κ : ℕ)
    [NeZero (F.q κ)] {s : Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ)}
    (hs : s ∈ (ProbComp.eval (reinspireSecretSamp F κ)).support) :
    ∃ s_int : Negacyclic ℤ (2 ^ F.m κ), (∀ i, |s_int.coeffs i| ≤ F.secretBound κ) ∧
      castPoly (q := F.q κ) s_int = Negacyclic.ofCoeffs (s 0) := by
  unfold reinspireSecretSamp at hs
  cases hη : F.ηS with
  | none =>
    refine ⟨Negacyclic.ofCoeffs fun i => (s 0 i).valMinAbs, fun i => ?_, ?_⟩
    · simp only [ReInsPIReFamily.secretBound, hη]
      rw [← Int.natCast_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (s 0 i)
    · ext i
      simp [ZMod.coe_valMinAbs]
  | some η =>
    simp only [hη, ProbComp.mem_support_replicateFin_iff] at hs
    choose z hzb hzeq using fun i => exists_int_of_mem_support_reinspireCbdSamp (hs 0 i)
    refine ⟨Negacyclic.ofCoeffs z, fun i => ?_, ?_⟩
    · simpa [ReInsPIReFamily.secretBound, hη] using hzb i
    · ext i
      simp [hzeq]

private theorem exists_int_of_mem_support_reinspireKskErrSamp (F : ReInsPIReFamily) (κ : ℕ)
    {e : Negacyclic (ZMod (F.q κ)) (2 ^ F.m κ)}
    (he : e ∈ (ProbComp.eval (reinspireKskErrSamp F κ)).support) :
    ∃ e_int : Negacyclic ℤ (2 ^ F.m κ), (∀ i, |e_int.coeffs i| ≤ F.ηKsk κ) ∧
      castPoly (q := F.q κ) e_int = e := by
  simp only [reinspireKskErrSamp] at he
  supp_cases he with ⟨v, hv, rfl⟩
  rw [ProbComp.mem_support_replicateFin_iff] at hv
  choose z hzb hzeq using fun i => exists_int_of_mem_support_reinspireCbdSamp (hv i)
  refine ⟨Negacyclic.ofCoeffs z, fun i => hzb i, ?_⟩
  ext i
  simp [hzeq]

private theorem exists_noise_of_mem_support_reinspireKskSamp {d q ℓ b B : ℕ} [NeZero q]
    {errSamp : ProbComp (Negacyclic (ZMod q) d)}
    (herr : ∀ e ∈ (ProbComp.eval errSamp).support, ∃ e_int : Negacyclic ℤ d,
      (∀ i, |e_int.coeffs i| ≤ B) ∧ castPoly (q := q) e_int = e)
    {s s_in : Negacyclic (ZMod q) d} {ksk : KeySwitchKey d q ℓ}
    (hk : ksk ∈ (ProbComp.eval (reinspireKskSamp ℓ b errSamp s s_in)).support) :
    ∃ e_int : Fin ℓ → Negacyclic ℤ d,
      (∀ j, (ksk.entries j).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j)) ∧
      ∀ j i, |(e_int j).coeffs i| ≤ B := by
  simp only [reinspireKskSamp] at hk
  supp_cases hk with ⟨f, hf, rfl⟩
  rw [ProbComp.mem_support_pi_iff] at hf
  have hj : ∀ j : Fin ℓ, ∃ e_int : Negacyclic ℤ d, (∀ i, |e_int.coeffs i| ≤ B) ∧
      (f j).2 - (f j).1 * s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly e_int := fun j => by
    have h := hf j
    supp_cases h with ⟨a, e, he, hfj⟩
    obtain ⟨e_int, hb, rfl⟩ := herr e he
    refine ⟨e_int, hb, ?_⟩
    rw [hfj]
    dsimp only
    rw [add_assoc, add_sub_cancel_left]
  choose e_int hb hph using hj
  exact ⟨e_int, fun j => hph j, hb⟩

private theorem isKeyBundle_of_mem_support (F : ReInsPIReFamily) (κ : ℕ) [NeZero (F.q κ)]
    {s : Negacyclic (ZMod (F.q κ)) (2 ^ F.m κ)} {kb : KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ)}
    (hkb : kb ∈ (ProbComp.eval
      (reinspireKeyBundleSamp (F.bDec κ) (F.ℓ κ) (reinspireKskErrSamp F κ) s)).support) :
    ∃ e5 eNeg : Fin (F.ℓ κ) → Negacyclic ℤ (2 ^ F.m κ),
      IsKeyBundle (F.bDec κ) s kb e5 eNeg ∧ (∀ j i, |(e5 j).coeffs i| ≤ F.ηKsk κ) ∧
        (∀ j i, |(eNeg j).coeffs i| ≤ F.ηKsk κ) := by
  simp only [reinspireKeyBundleSamp] at hkb
  supp_cases hkb with ⟨k5, h5, kN, hN, rfl⟩
  have herr := fun e he => exists_int_of_mem_support_reinspireKskErrSamp F κ (e := e) he
  obtain ⟨e5, h5ph, h5b⟩ := exists_noise_of_mem_support_reinspireKskSamp herr h5
  obtain ⟨eN, hNph, hNb⟩ := exists_noise_of_mem_support_reinspireKskSamp herr hN
  exact ⟨e5, eN, ⟨h5ph, hNph⟩, h5b, hNb⟩

/-- One supported online round reconstructs `D idx` (via `reinspire_correct`). -/
private theorem reinspire_decode_answer_eq (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W : ℕ) (hmargin : F.ValidMargin N W) (κ : ℕ) (D : Fin N → Fin W → ZMod F.p)
    (a : Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ))
    (s : Fin 1 → Fin (2 ^ F.m κ) → ZMod (F.q κ))
    (hs : s ∈ (ProbComp.eval (reinspireSecretSamp F κ)).support)
    (kb : KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ))
    (hkb : kb ∈ (ProbComp.eval (reinspireKeyBundleSamp (F.bDec κ) (F.ℓ κ)
      (reinspireKskErrSamp F κ) (Negacyclic.ofCoeffs (s 0)))).support)
    (e : Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ))
    (he : e ∈ (ProbComp.eval (reinspireQueryErrSamp F N κ)).support) (idx : Fin N) :
    reinspireDecode (F.singleParams N W κ) (Negacyclic.ofCoeffs (s 0))
      (reinspireAnswer (F.singleParams N W κ) (fun _ => D) (fun _ => a)
        ⟨kb, fun _ => (encryptLWEQueries (Negacyclic.ofCoeffs (s 0)) a
          (fun r => e r ⟨0, Nat.two_pow_pos _⟩) (reinspireMsg F N κ idx)).bodies⟩)
      ⟨0, Nat.zero_lt_one⟩ = D idx := by
  obtain ⟨hval, hnoise⟩ := hmargin κ
  obtain ⟨s_int, hs_bd, hs_eq⟩ := exists_int_of_mem_support_reinspireSecretSamp F κ hs
  obtain ⟨e5, eNeg, hkbv, he5, heNeg⟩ := isKeyBundle_of_mem_support F κ hkb
  simp only [reinspireQueryErrSamp, ProbComp.mem_support_replicateFin_iff] at he
  choose ez hezb hezeq using fun r =>
    exists_int_of_mem_support_reinspireCbdSamp (he r ⟨0, Nat.two_pow_pos _⟩)
  have hmax : (F.singleParams N W κ).maxHeight = N :=
    Finset.sup_const (s := (Finset.univ : Finset (Fin 1))) Finset.univ_nonempty N
  have hqry : (⟨kb, fun _ => (encryptLWEQueries (Negacyclic.ofCoeffs (s 0)) a
      (fun r => e r ⟨0, Nat.two_pow_pos _⟩) (reinspireMsg F N κ idx)).bodies⟩ :
        ReInsPIReQuery (F.singleParams N W κ)) =
      reinspireQuery (F.singleParams N W κ) (Negacyclic.ofCoeffs (s 0)) kb (fun _ => a)
        (fun _ => ez) (fun _ => idx) := by
    rw [reinspireQuery_eq]
    refine ReInsPIReQuery.ext rfl (funext fun _ => funext fun r => ?_)
    exact congrArg₂ (· + ·) (congrArg (_ + ·) (hezeq r).symm) rfl
  have hcorr := reinspire_correct (F.singleParams N W κ) hval (F.secretBound κ) (F.ηKsk κ)
    (F.ηE κ) s_int hs_bd kb e5 eNeg (by rw [hs_eq]; exact hkbv) he5 heNeg (fun _ => D)
    (fun _ => a) (fun _ => ez) (fun _ => hezb) (fun _ => idx) (by rw [hmax]; exact hnoise)
  dsimp only at hcorr
  rw [hs_eq] at hcorr
  rw [hqry]
  exact congrFun hcorr ⟨0, Nat.zero_lt_one⟩

/-- **Unbounded-query exact correctness of `reinspireOfflineOnline`** under `F.ValidMargin N W`:
every supported `Q`-query execution reconstructs every queried record exactly. -/
theorem isCorrect_reinspireOfflineOnline (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] (N W : ℕ)
    (hmargin : F.ValidMargin N W) : (reinspireOfflineOnline F N W).IsCorrect := by
  intro Q
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨a, _, r1, hr1, r2, hr2, st, hst, rfl⟩
  simp only [reinspireOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr1 hr2
  rcases Set.mem_singleton_iff.mp hr1 with rfl
  rcases Set.mem_singleton_iff.mp hr2 with rfl
  obtain ⟨hval, _⟩ := hmargin κ
  have : NeZero (F.singleParams N W κ).qA := ⟨hval.qAPos.ne'⟩
  have : NeZero (F.singleParams N W κ).qB := ⟨hval.qBPos.ne'⟩
  have : NeZero (F.singleParams N W κ).q := inferInstanceAs (NeZero (F.q κ))
  have : NeZero (F.singleParams N W κ).qReq := inferInstanceAs (NeZero (F.q κ))
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := reinspireOfflineOnline F N W)
    (Inv := fun _ cst sst => cst = a ∧ sst = a) ⟨rfl, rfl⟩
    (fun k hk cst sst qs ⟨hcst, hsst⟩ cst' qst qW hq => by
      rcases hcst with rfl
      rcases hsst with rfl
      simp only [reinspireOfflineOnline] at hq
      supp_cases hq with ⟨s, hs, kb, hkb, e, he, rfl, rfl, rfl⟩
      dsimp only [reinspireOfflineOnline, reinspireQueryWord]
      rw [decodeReInsPIReUpload_encode, decodeReInsPIReDownload_encode]
      exact ⟨⟨rfl, rfl⟩, reinspire_decode_answer_eq F N W hmargin κ D _ s hs kb hkb e he _⟩)
    Q le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

/-! ### 5. Concrete Adaptive `Q`-Query Privacy -/

/-- Stateless per-query wire law of `reinspireOfflineOnline` on CRS masks `a`. -/
@[expose] noncomputable def reinspireQueryWordLaw (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ : ℕ) (a : Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) (idx : Fin N) :
    ProbComp (List Bool) := do
  let s ← reinspireSecretSamp F κ
  let kb ← reinspireKeyBundleSamp (F.bDec κ) (F.ℓ κ) (reinspireKskErrSamp F κ)
    (Negacyclic.ofCoeffs (s 0))
  let e ← reinspireQueryErrSamp F N κ
  return reinspireQueryWord F N W κ kb
    (encryptLWEQueries (Negacyclic.ofCoeffs (s 0)) a (fun r => e r ⟨0, Nat.two_pow_pos _⟩)
      (reinspireMsg F N κ idx)).bodies

/-- Index-independent uniform query simulator: uniform key bundle and uniform bodies. -/
@[expose] noncomputable def reinspireSimQueryWord (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ : ℕ) : ProbComp (List Bool) := do
  let kb ← ProbComp.uniform (KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ))
  let b ← ProbComp.uniform (Fin N → ZMod (F.q κ))
  return reinspireQueryWord F N W κ kb b

private theorem reinspireOfflineOnline_stateless (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ : ℕ) :
    ∀ (crs : (reinspireOfflineOnline F N W).CRS κ)
      (cst0 : (reinspireOfflineOnline F N W).ClientSetupState κ)
      (_setupWire hintWire : List Bool) (idx : Fin N),
      let cst := (reinspireOfflineOnline F N W).clientInit κ cst0 crs hintWire
      (ProbComp.eval ((reinspireOfflineOnline F N W).query κ cst idx)).map
          (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (reinspireQueryWordLaw F N W κ crs idx)).map (fun qW => (cst, qW)) := by
  intro crs cst0 _setupWire hintWire idx
  simp [reinspireOfflineOnline, reinspireQueryWordLaw, pmf_norm]

/-- Per-slot hybrid distinguisher against the InspiRING client view `(kb, LWE queries)` with zero
plaintext: re-uses the challenge masks as CRS, adds the adaptively chosen one-hot plaintext, and
completes the `Q`-query hybrid with simulated prefix and real suffix queries. -/
@[expose] noncomputable def reinspireStepDist (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ Q : ℕ) (strat : AdaptiveQueryStrategy (reinspireOfflineOnline F N W) κ Q)
    (Adv : (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) (t : Fin Q)
    (v : KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ) × LWEQueries N (2 ^ F.m κ) (F.q κ)) :
    ProbComp Bool := do
  let hist ← OfflineOnlineCPIR.runIdealLoop (reinspireSimQueryWord F N W κ) t.val
  let q_t := reinspireQueryWord F N W κ v.1
    (v.2.bodies + reinspireMsg F N κ (strat.choose t v.2.masks [] hist))
  let qs ← OfflineOnlineCPIR.runStatelessSuffix (P := reinspireOfflineOnline F N W) v.2.masks []
    strat (reinspireQueryWordLaw F N W κ v.2.masks) (t.val + 1) (Q - (t.val + 1)) (by omega)
    (Fin.snoc hist q_t)
  Adv (v.2.masks, [], fun k => qs (Fin.cast (by omega) k))

/-- Concrete per-slot InspiRING key-decoupling (circular-security) advantage: real
`(kb(s), (A, A · s + e))` versus uniform `kb` with real Module-LWE samples. -/
@[expose] noncomputable def reinspireCircAdv (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ Q : ℕ) (strat : AdaptiveQueryStrategy (reinspireOfflineOnline F N W) κ Q)
    (Adv : (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) (t : Fin Q) : ℝ≥0 :=
  Game.advantage
    ((realBaseLaw (F.bDec κ) (F.ℓ κ) (F.secretLaw κ) (F.kskErrorLaw κ) (F.queryErrorLaw N κ)).bind
      fun x => ProbComp.eval (reinspireStepDist F N W κ Q strat Adv t
        (x.1, extractLWEQueries (Nat.two_pow_pos (F.m κ)).ne' 0 x.2)))
    ((hybridBaseLaw (F.ℓ κ) (F.secretLaw κ) (F.queryErrorLaw N κ)).bind
      fun x => ProbComp.eval (reinspireStepDist F N W κ Q strat Adv t
        (x.1, extractLWEQueries (Nat.two_pow_pos (F.m κ)).ne' 0 x.2)))

/-- Concrete per-slot rank-1 Module-LWE advantage (`F.secretLaw`, `F.queryErrorLaw N`). -/
@[expose] noncomputable def reinspireMLWEAdv (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ Q : ℕ) (strat : AdaptiveQueryStrategy (reinspireOfflineOnline F N W) κ Q)
    (Adv : (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) (t : Fin Q) : ℝ≥0 :=
  ModuleLWE.advantage (F.secretLaw κ) (F.queryErrorLaw N κ) fun A b => do
    let kb ← ProbComp.uniform (KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ))
    reinspireStepDist F N W κ Q strat Adv t
      (kb, extractLWEQueries (Nat.two_pow_pos (F.m κ)).ne' 0 (A, b))

private theorem encryptLWEQueries_bodies_add {Q d q : ℕ} (s : Negacyclic (ZMod q) d)
    (a : Fin Q → Fin d → ZMod q) (e msg : Fin Q → ZMod q) :
    (encryptLWEQueries s a e 0).bodies + msg = (encryptLWEQueries s a e msg).bodies := by
  funext r
  simp [encryptLWEQueries]

private theorem encryptLWEQueries_masks {Q d q : ℕ} (s : Negacyclic (ZMod q) d)
    (a : Fin Q → Fin d → ZMod q) (e msg : Fin Q → ZMod q) :
    (encryptLWEQueries s a e msg).masks = a := rfl

private theorem eval_reinspireQueryWordLaw (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ : ℕ) (a : (reinspireOfflineOnline F N W).CRS κ) (idx : Fin N) :
    ProbComp.eval (reinspireQueryWordLaw F N W κ a idx) =
      (F.secretLaw κ).bind fun s =>
        (keyBundleLaw (F.bDec κ) (F.ℓ κ) (F.kskErrorLaw κ) (Negacyclic.ofCoeffs (s 0))).bind
          fun kb => (F.queryErrorLaw N κ).bind fun e => PMF.pure (reinspireQueryWord F N W κ kb
            (encryptLWEQueries (Negacyclic.ofCoeffs (s 0)) a (fun r => e r ⟨0, Nat.two_pow_pos _⟩)
              (reinspireMsg F N κ idx)).bodies) := by
  simp only [reinspireQueryWordLaw, pmf_norm, eval_reinspireSecretSamp,
    eval_reinspireKeyBundleSamp, eval_reinspireKskErrSamp, eval_reinspireQueryErrSamp]

private theorem eval_reinspireSimQueryWord (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ : ℕ) :
    ProbComp.eval (reinspireSimQueryWord F N W κ) =
      (PMF.uniformOfFintype (KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ))).bind fun kb =>
        (PMF.uniformOfFintype (Fin N → ZMod (F.q κ))).bind fun b =>
          PMF.pure (reinspireQueryWord F N W κ kb b) := by
  simp only [reinspireSimQueryWord, pmf_norm, ProbComp.eval_uniform]

/-- Uniform `(kb, LWE queries)` view relabeled as `(masks, (kb, bodies))`. -/
private def reinspireViewEquiv (N d q ℓ : ℕ) :
    (Fin N → Fin d → ZMod q) × (KeyBundle d q ℓ × (Fin N → ZMod q)) ≃
      KeyBundle d q ℓ × LWEQueries N d q where
  toFun x := (x.2.1, ⟨x.1, x.2.2⟩)
  invFun v := (v.2.masks, (v.1, v.2.bodies))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniform_prod_bind {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (G : α × β → PMF γ) :
    (PMF.uniformOfFintype (α × β)).bind G =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => G (a, b) := by
  rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
  exact congrArg _ (funext fun _ => PMF.bind_map _ _ _)

private theorem eval_reinspire_sampleCRS (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ : ℕ) : ProbComp.eval ((reinspireOfflineOnline F N W).sampleCRS κ) =
      PMF.uniformOfFintype (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) :=
  ProbComp.eval_uniform (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ))

private theorem eval_reinspire_clientSetup (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ : ℕ) (a : (reinspireOfflineOnline F N W).CRS κ) :
    ProbComp.eval ((reinspireOfflineOnline F N W).clientSetup κ a) =
      @PMF.pure ((reinspireOfflineOnline F N W).ClientSetupState κ × List Bool) ((), []) :=
  ProbComp.eval_pure _

private theorem reinspire_hybridStep_real (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ Q : ℕ) (strat : AdaptiveQueryStrategy (reinspireOfflineOnline F N W) κ Q)
    (Adv : (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) (t : Fin Q) :
    (reinspireOfflineOnline F N W).hybridStepGame κ Q strat (reinspireQueryWordLaw F N W κ)
        (fun _ => reinspireSimQueryWord F N W κ) Adv t false =
      (clientViewLaw (F.bDec κ) (F.ℓ κ) (F.secretLaw κ) (F.kskErrorLaw κ) (F.queryErrorLaw N κ)
        0).bind fun v => ProbComp.eval (reinspireStepDist F N W κ Q strat Adv t v) := by
  simp only [OfflineOnlineCPIR.hybridStepGame, clientViewLaw, reinspireStepDist,
    Bool.false_eq_true, ↓reduceIte, pmf_norm, eval_reinspire_sampleCRS, eval_reinspire_clientSetup,
    eval_reinspireQueryWordLaw,
    encryptLWEQueries_bodies_add, encryptLWEQueries_masks]
  pmf_swap

private theorem reinspire_hybridStep_ideal (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ Q : ℕ) (strat : AdaptiveQueryStrategy (reinspireOfflineOnline F N W) κ Q)
    (Adv : (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) (t : Fin Q) :
    (reinspireOfflineOnline F N W).hybridStepGame κ Q strat (reinspireQueryWordLaw F N W κ)
        (fun _ => reinspireSimQueryWord F N W κ) Adv t true =
      (uniformViewLaw (F.m κ) N (F.q κ) (F.ℓ κ)).bind fun v =>
        ProbComp.eval (reinspireStepDist F N W κ Q strat Adv t v) := by
  have hsplit : (uniformViewLaw (F.m κ) N (F.q κ) (F.ℓ κ)).bind
      (fun v => ProbComp.eval (reinspireStepDist F N W κ Q strat Adv t v)) =
      (PMF.uniformOfFintype ((Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) ×
        (KeyBundle (2 ^ F.m κ) (F.q κ) (F.ℓ κ) × (Fin N → ZMod (F.q κ))))).bind fun x =>
          ProbComp.eval (reinspireStepDist F N W κ Q strat Adv t
            (reinspireViewEquiv N (2 ^ F.m κ) (F.q κ) (F.ℓ κ) x)) :=
    (PMF.uniformOfFintype_bind_bijective
      (reinspireViewEquiv N (2 ^ F.m κ) (F.q κ) (F.ℓ κ)).bijective
      fun _ => rfl).symm
  rw [hsplit]
  simp only [uniform_prod_bind, OfflineOnlineCPIR.hybridStepGame, reinspireStepDist,
    reinspireViewEquiv, Equiv.coe_fn_mk, ↓reduceIte, pmf_norm, eval_reinspire_sampleCRS,
    eval_reinspire_clientSetup, eval_reinspireSimQueryWord]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  pmf_hoist (ProbComp.eval (OfflineOnlineCPIR.runIdealLoop (reinspireSimQueryWord F N W κ) t.val))
  refine congrArg (PMF.bind _) (funext fun hist => ?_)
  refine congrArg (PMF.bind _) (funext fun kb => ?_)
  exact (PMF.uniformOfFintype_bind_equiv
    (Equiv.addRight (reinspireMsg F N κ (strat.choose t a [] hist))) _).symm

/-- Per-slot hybrid bound: replacing slot `t` by the simulator costs at most the concrete
circular-security advantage plus the concrete Module-LWE advantage
(`InspiRING.keyBundle_and_queries_advantage_le` at zero plaintext). -/
theorem reinspireOfflineOnline_step_advantage_le (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)]
    (N W κ Q : ℕ) (strat : AdaptiveQueryStrategy (reinspireOfflineOnline F N W) κ Q)
    (Adv : (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) (t : Fin Q) :
    Game.advantage
        ((reinspireOfflineOnline F N W).hybridStepGame κ Q strat (reinspireQueryWordLaw F N W κ)
          (fun _ => reinspireSimQueryWord F N W κ) Adv t false)
        ((reinspireOfflineOnline F N W).hybridStepGame κ Q strat (reinspireQueryWordLaw F N W κ)
          (fun _ => reinspireSimQueryWord F N W κ) Adv t true) ≤
      reinspireCircAdv F N W κ Q strat Adv t + reinspireMLWEAdv F N W κ Q strat Adv t := by
  rw [reinspire_hybridStep_real, reinspire_hybridStep_ideal]
  exact keyBundle_and_queries_advantage_le (F.bDec κ) (F.secretLaw κ) (F.kskErrorLaw κ)
    (F.queryErrorLaw N κ) 0 (reinspireStepDist F N W κ Q strat Adv t)

/-- **Concrete `Q`-query adaptive privacy of `reinspireOfflineOnline`** on the shared CRS masks:
`multiQueryAdvantage` is bounded by `∑ t, (reinspireCircAdv + reinspireMLWEAdv)` for `strat₀` plus
the corresponding sum for `strat₁`; each term is the concrete game underlying
`InspiRING.AutomorphCircularSecure` resp. `DecisionModuleLWEWith` at `F.secretLaw κ`,
`F.kskErrorLaw κ`, `F.queryErrorLaw N κ`. -/
theorem reinspireOfflineOnline_multiQueryAdvantage_le (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (N W κ Q : ℕ) (D : Fin N → Fin W → ZMod F.p)
    (strat₀ strat₁ : AdaptiveQueryStrategy (reinspireOfflineOnline F N W) κ Q)
    (Adv : (Fin N → Fin (2 ^ F.m κ) → ZMod (F.q κ)) × List Bool × (Fin Q → List Bool) →
      ProbComp Bool) :
    (reinspireOfflineOnline F N W).multiQueryAdvantage κ D Q strat₀ strat₁ Adv ≤
      (∑ t : Fin Q,
        (reinspireCircAdv F N W κ Q strat₀ Adv t + reinspireMLWEAdv F N W κ Q strat₀ Adv t)) +
      (∑ t : Fin Q,
        (reinspireCircAdv F N W κ Q strat₁ Adv t + reinspireMLWEAdv F N W κ Q strat₁ Adv t)) :=
  (OfflineOnlineCPIR.stateless_multiQueryAdvantage_le
    (sim := fun _ => reinspireSimQueryWord F N W κ)
    (reinspireOfflineOnline_stateless F N W κ)).trans
    (add_le_add
      (Finset.sum_le_sum fun t _ =>
        reinspireOfflineOnline_step_advantage_le F N W κ Q strat₀ Adv t)
      (Finset.sum_le_sum fun t _ =>
        reinspireOfflineOnline_step_advantage_le F N W κ Q strat₁ Adv t))

/-! ### 6. Asymptotic Multi-Query Privacy of the Stateless Bridge -/

/-- **Asymptotic uniform strict-PPT `Q`-query adaptive privacy** of the stateless bridge
`(reinspireSingleServerCPIR F N W).toOfflineOnline` (zero setup upload, zero hint, fresh per-query
masks), lifted from `reinspire_isPartitionedCPIR_of_automorphCircularSecure` under our novel
`InspiRING.AutomorphCircularSecure` assumption and rank-1 `DecisionModuleLWEWith`, using finite
index dispatch (`IsPPTOn.finite_cases`) for the joint query sampler. -/
theorem reinspireSingleServerCPIR_toOfflineOnline_isMultiQueryCompPrivate (F : ReInsPIReFamily)
    [∀ κ, NeZero (F.q κ)] (N W : ℕ) (hF : F.IsPolyTime) (hmargin : F.ValidMargin N W)
    (hcirc : InspiRING.AutomorphCircularSecure F.m (fun _ => N) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ) (fun κ => F.queryErrorLaw N κ))
    (hlwe : DecisionModuleLWEWith (fun _ => N) (fun _ => 1) (fun κ => 2 ^ F.m κ) F.q
      (fun κ => F.secretLaw κ) (fun κ => F.queryErrorLaw N κ))
    (encIdx : Fin N ↪ List Bool) (D : Fin N → Fin W → ZMod F.p) (Q : ℕ) :
    (reinspireSingleServerCPIR F N W).toOfflineOnline.IsMultiQueryCompPrivate
      (fun _ => encUnit) encIdx D Q := by
  obtain ⟨_, hpriv, hppt⟩ := reinspire_isPartitionedCPIR_of_automorphCircularSecure F
    (P := 1) (fun _ => N) W hF (fun _ => hmargin) (fun _ => hcirc) (fun _ => hlwe)
  have hpriv' : (reinspireSingleServerCPIR F N W).IsCompPrivate := by
    simpa only [reinspirePartitionedCPIR_proto] using hpriv 0
  have hjoint : IsPPTOn (encProd encUnary encIdx) encBits
      (fun p : ℕ × Fin N => Prod.snd <$> (reinspireSingleServerCPIR F N W).query p.1 p.2) := by
    refine IsPPTOn.finite_cases (tag := fun p : ℕ × Fin N => p.2) (tagEncoding := encIdx)
      (branch := fun i p => Prod.snd <$> (reinspireSingleServerCPIR F N W).query p.1 i)
      (by fun_prop) fun i => ?_
    have h : IsPPTOn (encProd encUnary encIdx) encBits (fun p : ℕ × Fin N =>
        ((reinspirePartitionedCPIR F (fun _ => N) W).proto 0).serverQuery p.1 i) :=
      (hppt 0 i).preprocess (by fun_prop)
    simpa only [reinspirePartitionedCPIR_proto, SingleServerCPIR.serverQuery_eq] using h
  exact SingleServerCPIR.toOfflineOnline_isMultiQueryCompPrivate_of_isCompPrivate hpriv' hjoint D Q

end Cslib.Crypto.Protocols.PIR.Computational
