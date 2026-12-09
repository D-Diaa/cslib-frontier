/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DualLPN
public import CslibFrontier.Crypto.Protocols.MPC.DPF
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Tactic.SuppCases

/-!
# A pseudorandom correlation generator for subfield VOLE

PCG
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability

variable {κ d t M : ℕ}

/-- One block of the seeds of `pcgGen`: a uniform offset `point` in the block and the two keys of
the GGM-tree DPF (`treeDPF`, `Out = BitString κ`) for the point function with value `Δ` at it.
The sender holds `point` and `senderKey`, the receiver holds `receiverKey`. -/
structure PCGBlock (κ d : ℕ) where
  /-- The offset of the block's error coordinate. -/
  point : BitString d
  /-- The sender's DPF key (party `false`). -/
  senderKey : DPFTreeKey κ d (BitString κ)
  /-- The receiver's DPF key (party `true`). -/
  receiverKey : DPFTreeKey κ d (BitString κ)

/-- The seeds of both parties: the receiver's global key `delta` and `t` blocks. -/
structure PCGSeeds (κ d t : ℕ) where
  /-- The receiver's global key `Δ`. -/
  delta : BitString κ
  /-- The blocks, one for each block of the regular error. -/
  blocks : Fin t → PCGBlock κ d

/-- Sample one block for the payload `Δ`. -/
noncomputable def pcgBlockGen
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (Δ : BitString κ) : ProbComp (PCGBlock κ d) := do
  let point ← ProbComp.uniform (BitString d)
  let keys ← (treeDPF prg id).gen point Δ
  return { point, senderKey := keys.1, receiverKey := keys.2 }

/-- Seed generation for a given global key `Δ`: `t` independent blocks. -/
noncomputable def pcgGenWithDelta
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (t : ℕ) (Δ : BitString κ) : ProbComp (PCGSeeds κ d t) := do
  let blocks ← OracleComp.replicateFin t (pcgBlockGen prg Δ)
  return { delta := Δ, blocks }

/-- **Seed generation** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 3, `Gen`, with the
regular error): a uniform global key `Δ` and `t` independent blocks. -/
noncomputable def pcgGen
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (t : ℕ) : ProbComp (PCGSeeds κ d t) := do
  let Δ ← ProbComp.uniform (BitString κ)
  pcgGenWithDelta prg t Δ

/-- The sender's bits `u = e · H`, for the code whose column of block `j` at offset `x` is
`H j x`: the XOR over the blocks of the columns at their offsets. -/
def pcgSenderBits (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) :
    Fin M → Bool :=
  fun m => ∑ j, H j (s.blocks j).point m

/-- Compress a `BitString κ`-valued vector on the positions with the code `H`. -/
def pcgCompress (H : Fin t → BitString d → Fin M → Bool) (f : Fin t → BitString d → BitString κ) :
    Fin M → BitString κ :=
  fun m => ∑ j, ∑ x, if H j x m then f j x else 0

/-- **Expansion** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 3, `Expand`). The sender
computes `u = e · H` and `v = H` applied to the full-domain evaluation of its keys; the receiver
computes `w = H` applied to the evaluation of its keys. Elements of `𝔽₂` are the constant words
of `BitString κ`, so the subfield VOLE correlation is a `VOLECorrelation (BitString κ) M` whose
`u` is constant in each coordinate. -/
noncomputable def pcgExpand
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) :
    VOLECorrelation (BitString κ) M where
  u m := fun _ => pcgSenderBits H s m
  v := pcgCompress H fun j x => (treeDPF prg id).eval false (s.blocks j).senderKey x
  delta := s.delta
  w := pcgCompress H fun j x => (treeDPF prg id).eval true (s.blocks j).receiverKey x

/-- **Correctness for a given global key**: every expansion of seeds from `pcgGenWithDelta` is a
valid VOLE correlation, for every code `H`. -/
theorem pcgExpand_valid_of_mem_support_withDelta
    {prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))}
    (H : Fin t → BitString d → Fin M → Bool) {Δ : BitString κ} {s : PCGSeeds κ d t}
    (hs : s ∈ (ProbComp.eval (pcgGenWithDelta prg t Δ)).support) :
    (pcgExpand prg H s).Valid := by
  supp_cases hs [pcgGenWithDelta] with ⟨blocks, hblocks, rfl⟩
  have hkeys (j : Fin t) : ((blocks j).senderKey, (blocks j).receiverKey) ∈
      (ProbComp.eval ((treeDPF prg id).gen (blocks j).point Δ)).support := by
    have hj := (ProbComp.mem_support_replicateFin_iff _ _ _).mp hblocks j
    simp only [pcgBlockGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hj
    obtain ⟨point, -, keys, hk, hb⟩ := hj
    rw [hb]
    exact hk
  intro m
  have hsum : (pcgExpand prg H ⟨Δ, blocks⟩).v m + (pcgExpand prg H ⟨Δ, blocks⟩).w m =
      (pcgExpand prg H ⟨Δ, blocks⟩).u m * Δ := by
    calc _ = ∑ j, ∑ x, if H j x m then pointFn (blocks j).point Δ x else 0 := by
          simp only [pcgExpand, pcgCompress, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
          rw [← treeDPF_correct prg id _ _ x _ _ (hkeys j)]
          split_ifs <;> simp
      _ = ∑ j, if H j (blocks j).point m then Δ else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (blocks j).point (fun x _ hx => by simp [pointFn, hx])
            (by simp)]
          simp
      _ = _ := by
          have hmul (b c : Bool) : (if b then c else 0) = b * c := by cases b <;> cases c <;> rfl
          funext i
          simp only [pcgExpand, pcgSenderBits, Finset.sum_apply, Pi.mul_apply, Finset.sum_mul,
            ite_apply, Pi.zero_apply, hmul]
  have hvv (a : BitString κ) : a + a = 0 := funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    cases a i <;> rfl
  show (pcgExpand prg H ⟨Δ, blocks⟩).w m = (pcgExpand prg H ⟨Δ, blocks⟩).u m * Δ +
    (pcgExpand prg H ⟨Δ, blocks⟩).v m
  rw [← hsum, add_comm _ ((pcgExpand prg H ⟨Δ, blocks⟩).w m), add_assoc, hvv, add_zero]

/-! ### Words and the security steps -/

section Words

variable (generator : List Bool → List Bool) (C : RegularCode) (delta : ℕ → List Bool)

/-- The code `C` at parameter `n` as bits: the `m`-th bit of the column of block `j` at offset
`x`. -/
def pcgCode (n : ℕ) :
    Fin (C.blocks n) → BitString (C.blockDepth n) → Fin (C.length n) → Bool :=
  fun j x m => (C.column n j (List.ofFn x)).getD m false

/-- The receiver's DPF key words, concatenated. -/
def pcgReceiverKeyWord (s : PCGSeeds κ d t) : List Bool :=
  (List.ofFn fun j => encodeDPFTreeKey (s.blocks j).receiverKey).flatten

/-- The sender's seed as a word: its DPF key words, each followed by its offset. -/
def pcgSenderSeedWord (s : PCGSeeds κ d t) : List Bool :=
  (List.ofFn fun j =>
    encodeDPFTreeKey (s.blocks j).senderKey ++ List.ofFn (s.blocks j).point).flatten

/-- The seeds at parameter `n`: DPF seed length `n`, the PRG `wordPRG generator n`, the global key
`delta n` and the blocks of the code `C`. -/
noncomputable def pcgSeedsAt (n : ℕ) : ProbComp (PCGSeeds n (C.blockDepth n) (C.blocks n)) :=
  pcgGenWithDelta (wordPRG generator n) (C.blocks n) (BitString.ofList n (delta n))

/-- The receiver's seed together with the sender's output `u = e · H`, as a word. -/
noncomputable def pcgReceiverView (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (pcgSeedsAt generator C delta n)).map fun s =>
    pcgReceiverKeyWord s ++ List.ofFn (pcgSenderBits (pcgCode C n) s)

/-- The sender's seed, as a word. -/
noncomputable def pcgSenderView (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (pcgSeedsAt generator C delta n)).map pcgSenderSeedWord

/-- One block as a word: party `b`'s key word followed by a uniform offset. -/
private noncomputable def pcgUnit (b : Bool) (n : ℕ) : ProbComp (List Bool) :=
  treeDPFSampledKeyWord generator b (fun n => BitString.sampleList (C.blockDepth n))
    (fun _ r => r) (fun n _ => delta n) (fun _ r => r) n

private theorem eval_pcgUnit (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (b : Bool)
    (n : ℕ) (hdelta : (delta n).length = n) :
    ProbComp.eval (pcgUnit generator C delta b n) =
      (ProbComp.eval (pcgBlockGen (d := C.blockDepth n) (wordPRG generator n)
        (BitString.ofList n (delta n)))).map fun blk =>
          encodeDPFTreeKey (if b then blk.receiverKey else blk.senderKey) ++ List.ofFn blk.point := by
  simp only [pcgUnit, treeDPFSampledKeyWord, pcgBlockGen, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform, PMF.bind_map,
    PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [Function.comp_apply, eval_treeDPFKeyWord generator hlen b (fun _ => List.ofFn x)
    (fun _ => delta n) n (C.blockDepth n) (List.length_ofFn) hdelta, BitString.ofList_ofFn]
  simp only [eval_treeDPFKeyProg, PMF.map_comp, PMF.bind_map, Function.comp_def, PMF.pure_map]

end Words

end Cslib.Crypto.Protocols.VOLE
