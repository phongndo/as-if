import AsIf.RISCV.FlashAttnVAccRVV

/-!
A paged lookup feeding the value-accumulate lane function of the attention
leaves. The folds repeat the RVV lane function over blocks read through a page
table or from contiguous memory. Two theorems are congruence of folds whose
inputs agree. The third applies the lane equality for finite values to one
paged read. No theorem runs machine code, despite the module name.
-/

namespace AsIf.Optimizations.PagedPrefixELF

open AsIf AsIf.RISCV.ISA AsIf.RISCV.FlashAttnVAccRVV

/-- Memory, a block table and the bytes per page. -/
structure PagedKV where
  pool       : Memory
  blockTable : Nat → Nat
  pageStride : Nat

/-- Address of lane `i` in logical block `blk`. -/
def pagedAddr (kv : PagedKV) (blk tokOff i : Nat) : Nat :=
  kv.blockTable blk * kv.pageStride + tokOff + 4 * i

/-- Each lane of the first `numBlocks` blocks holds the word stored contiguously. -/
def CoherentWith (kv : PagedKV) (contig : Memory) (numBlocks tokOff lanes : Nat) : Prop :=
  ∀ blk < numBlocks, ∀ i < lanes,
    readD kv.pool (pagedAddr kv blk tokOff i) =
      readD contig (blk * kv.pageStride + tokOff + 4 * i)

/-- Accumulate one lane over `n` paged blocks. -/
def pagedAttnFold (kv : PagedKV) (alpha w : Nat → DWord) (tokOff i : Nat) :
    Nat → DWord → DWord
  | 0, acc => acc
  | blk + 1, acc =>
    let prev := pagedAttnFold kv alpha w tokOff i blk acc
    flashAttnVAccLaneRvv (alpha blk) (w blk) prev (readD kv.pool (pagedAddr kv blk tokOff i))

/-- Accumulate one lane over `n` contiguous blocks. -/
def contigAttnFold (contig : Memory) (pageStride : Nat) (alpha w : Nat → DWord)
    (tokOff i : Nat) : Nat → DWord → DWord
  | 0, acc => acc
  | blk + 1, acc =>
    let prev := contigAttnFold contig pageStride alpha w tokOff i blk acc
    flashAttnVAccLaneRvv (alpha blk) (w blk) prev (readD contig (blk * pageStride + tokOff + 4 * i))

/-- Equal stored words give equal folds. -/
theorem paged_kv_fold_eq_contiguous (kv : PagedKV) (contig : Memory)
    (alpha w : Nat → DWord) (tokOff lanes : Nat) :
    ∀ n, CoherentWith kv contig n tokOff lanes →
      ∀ i < lanes, ∀ acc,
        pagedAttnFold kv alpha w tokOff i n acc =
          contigAttnFold contig kv.pageStride alpha w tokOff i n acc
  | 0, _, _, _, _ => rfl
  | n + 1, hcoh, i, hi, acc => by
    simp only [pagedAttnFold, contigAttnFold]
    have hcoh_prev : CoherentWith kv contig n tokOff lanes :=
      fun blk hb j hj => hcoh blk (by omega) j hj
    rw [paged_kv_fold_eq_contiguous kv contig alpha w tokOff lanes n hcoh_prev i hi acc]
    rw [hcoh n (by omega) i hi]

/-- Tables that agree on the first blocks give equal folds over those blocks. -/
theorem paged_prefix_sharing_bit_exact (pool : Memory) (pageStride : Nat)
    (tblA tblB : Nat → Nat) (alpha w : Nat → DWord) (tokOff i : Nat) :
    ∀ prefixBlocks,
      (∀ blk < prefixBlocks, tblA blk = tblB blk) →
      ∀ acc,
        pagedAttnFold ⟨pool, tblA, pageStride⟩ alpha w tokOff i prefixBlocks acc =
          pagedAttnFold ⟨pool, tblB, pageStride⟩ alpha w tokOff i prefixBlocks acc
  | 0, _, _ => rfl
  | m + 1, hshare, acc => by
    simp only [pagedAttnFold, pagedAddr]
    rw [paged_prefix_sharing_bit_exact pool pageStride tblA tblB alpha w tokOff i m
          (fun b hb => hshare b (by omega)) acc]
    rw [hshare m (by omega)]

/-- For one paged word, the RVV, NEON and x86 lane functions agree when the inputs
and both products are finite. -/
theorem paged_kv_step_three_isa_equiv (kv : PagedKV) (blk tokOff i : Nat)
    (alpha w acc : DWord)
    (ha : AsIf.AArch64.EFTDot2NEON.isFinite32 alpha)
    (hw : AsIf.AArch64.EFTDot2NEON.isFinite32 w)
    (ho : AsIf.AArch64.EFTDot2NEON.isFinite32 acc)
    (hv : AsIf.AArch64.EFTDot2NEON.isFinite32 (readD kv.pool (pagedAddr kv blk tokOff i)))
    (hp1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 alpha acc))
    (hp2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 w (readD kv.pool (pagedAddr kv blk tokOff i)))) :
    let v := readD kv.pool (pagedAddr kv blk tokOff i)
    flashAttnVAccLaneRvv alpha w acc v =
      AsIf.AArch64.FlashAttnVAccNEON.flashAttnVAccLaneNeon alpha w acc v ∧
    AsIf.AArch64.FlashAttnVAccNEON.flashAttnVAccLaneNeon alpha w acc v =
      AsIf.X86.FlashAttnVAcc.flashAttnVAccLaneX86 alpha w acc v :=
  three_isa_flash_attn_vacc_equiv alpha w acc (readD kv.pool (pagedAddr kv blk tokOff i))
    ha hw ho hv hp1 hp2

end AsIf.Optimizations.PagedPrefixELF
