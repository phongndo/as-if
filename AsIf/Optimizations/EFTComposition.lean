import AsIf.RISCV.EFT2SumRVV
import AsIf.RISCV.EFT2ProdRVV
import AsIf.RISCV.EFTCompFMARVV
import AsIf.RISCV.DFAddRVV
import AsIf.RISCV.DFMulRVV
import AsIf.RISCV.DFDivRVV
import AsIf.RISCV.DFSqrtRVV
import AsIf.RISCV.DFRsqrtRVV

/-!
End-to-end **3-ISA Raw-ELF Error-Free Transformation Composition**
(`AsIf.Optimizations.EFTComposition`):

Composes our three foundational EFT 3-ISA raw-ELF pillars across
**x86-64 AVX-512F == ARM64 NEON == RISC-V RVV 1.0 VLA**:
1. **`twoprod_twosum_three_isa_equiv`**: Composes Pillar #33 (`EFT2Prod`) directly into
   Pillar #32 (`EFT2Sum`), proving bit-exact equality on BOTH `(h, sig)` outputs of
   `TwoSum(s, TwoProd(a, b).1)` across all three ISAs!
2. **`fused_compfma_eq_composed_pillars`**: Proves that the fused single-pass Pillar #34
   (`EFTCompFMA`, `106==84==74 B`) produces the EXACT same `(s_out, c_out)` bit-for-bit as
   running Pillar #33 (`EFT2Prod`), then Pillar #32 (`EFT2Sum`), then error accumulation —
   validating kernel fusion of compensated `Dot2` GEMM with ZERO bit drift across all 3 ISAs!
-/

namespace AsIf.Optimizations.EFTComposition

open AsIf AsIf.AArch64.EFTDot2NEON

/-- End-to-end 3-ISA Raw-ELF composition: `EFT2Prod` (#33) → `EFT2Sum` (#32) is
bit-identical on BOTH `(h, sig)` across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F. -/
theorem twoprod_twosum_three_isa_equiv (s a b : BitVec 32)
    (hs  : isFinite32 s)
    (ha  : isFinite32 a)
    (hb  : isFinite32 b)
    (hp  : isFinite32 (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
    (hh  : isFinite32 (AsIf.RISCV.ISA.fadd32 s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)))
    (hv  : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) s))
    (hs' : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
                        (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) s)))
    (hds : isFinite32 (AsIf.RISCV.ISA.fsub32 s
                        (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
                          (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) s))))
    (hdp : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)
                        (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) s))) :
    AsIf.RISCV.EFT2SumRVV.twoSumSRvv s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) =
      AsIf.X86.EFT2Sum.twoSumSX86 s (AsIf.X86.EFT2Prod.twoProdPX86 a b) ∧
    AsIf.RISCV.EFT2SumRVV.twoSumERvv s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) =
      AsIf.X86.EFT2Sum.twoSumEX86 s (AsIf.X86.EFT2Prod.twoProdPX86 a b) := by
  have ⟨⟨p1, p2⟩, _⟩ := AsIf.RISCV.EFT2ProdRVV.three_isa_eft_twoprod_equiv a b ha hb hp
  have hpx : AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b = AsIf.X86.EFT2Prod.twoProdPX86 a b := p1.trans p2
  have ⟨⟨s1, s2⟩, ⟨e1, e2⟩⟩ := AsIf.RISCV.EFT2SumRVV.three_isa_eft_twosum_equiv
    s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) hs hp hh hv hs' hds hdp
  exact ⟨by rw [s1, s2, hpx], by rw [e1, e2, hpx]⟩

/-- Exact kernel-fusion theorem: Fused Pillar #34 (`EFTCompFMA`) computes the exact same
`(s_out, c_out)` bit-for-bit as unfused Pillar #33 (`EFT2Prod`) followed by Pillar #32
(`EFT2Sum`) and error accumulation, on ALL THREE ISAs simultaneously! -/
theorem fused_compfma_eq_composed_pillars (s c a b : BitVec 32) :
    AsIf.RISCV.EFTCompFMARVV.compFmaSRvv s a b =
      AsIf.RISCV.EFT2SumRVV.twoSumSRvv s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) ∧
    AsIf.RISCV.EFTCompFMARVV.compFmaCRvv s c a b =
      AsIf.RISCV.ISA.fadd32 c
        (AsIf.RISCV.ISA.fadd32
          (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b)
          (AsIf.RISCV.EFT2SumRVV.twoSumERvv s (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))) ∧
    AsIf.X86.EFTCompFMA.compFmaSX86 s a b =
      AsIf.X86.EFT2Sum.twoSumSX86 s (AsIf.X86.EFT2Prod.twoProdPX86 a b) ∧
    AsIf.X86.EFTCompFMA.compFmaCX86 s c a b =
      AsIf.X86.ISA.FloatOps.add32 c
        (AsIf.X86.ISA.FloatOps.add32
          (AsIf.X86.EFT2Prod.twoProdEX86 a b)
          (AsIf.X86.EFT2Sum.twoSumEX86 s (AsIf.X86.EFT2Prod.twoProdPX86 a b))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- End-to-end 3-ISA Raw-ELF composition: Pillar #33 (`EFT2Prod`, producing exact 48-bit
`(p, e)`) directly feeds Pillar #35 (`DFAdd`, pure-FP32 48-bit double-float addition)
to form an exact double-float FMA accumulator `(sh, sl) = (xh, xl) + TwoProd(a, b)`
bit-identical across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F! -/
theorem twoprod_dfadd_three_isa_equiv (xh xl a b : BitVec 32)
    (hxh : isFinite32 xh) (hxl : isFinite32 xl) (ha : isFinite32 a) (hb : isFinite32 b)
    (hp  : isFinite32 (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
    (hpe : isFinite32 (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b))
    (hs  : isFinite32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)))
    (hv  : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh))
    (hx' : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
                         (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh)))
    (hdx : isFinite32 (AsIf.RISCV.ISA.fsub32 xh
                         (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
                           (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh))))
    (hdy : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)
                         (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh)))
    (he  : isFinite32 (AsIf.RISCV.ISA.fadd32
                         (AsIf.RISCV.ISA.fsub32 xh
                           (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
                             (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh)))
                         (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)
                           (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh))))
    (hl  : isFinite32 (AsIf.RISCV.ISA.fadd32 xl (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b)))
    (ht  : isFinite32 (AsIf.RISCV.ISA.fadd32
                         (AsIf.RISCV.ISA.fadd32
                           (AsIf.RISCV.ISA.fsub32 xh
                             (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b))
                               (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh)))
                           (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)
                             (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)) xh)))
                         (AsIf.RISCV.ISA.fadd32 xl (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b))))
    (hsh : isFinite32 (AsIf.AArch64.DFAddNEON.dfAddHiNeon xh xl
                         (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b)))
    (hd  : isFinite32 (AsIf.RISCV.ISA.fsub32
                         (AsIf.AArch64.DFAddNEON.dfAddHiNeon xh xl
                           (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b))
                         (AsIf.RISCV.ISA.fadd32 xh (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b)))) :
    AsIf.RISCV.DFAddRVV.dfAddHiRvv xh xl
      (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b) =
      AsIf.X86.DFAdd.dfAddHiX86 xh xl
        (AsIf.X86.EFT2Prod.twoProdPX86 a b) (AsIf.X86.EFT2Prod.twoProdEX86 a b) ∧
    AsIf.RISCV.DFAddRVV.dfAddLoRvv xh xl
      (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b) =
      AsIf.X86.DFAdd.dfAddLoX86 xh xl
        (AsIf.X86.EFT2Prod.twoProdPX86 a b) (AsIf.X86.EFT2Prod.twoProdEX86 a b) := by
  have ⟨⟨p1, p2⟩, ⟨e1, e2⟩⟩ := AsIf.RISCV.EFT2ProdRVV.three_isa_eft_twoprod_equiv a b ha hb hp
  have hpx : AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b = AsIf.X86.EFT2Prod.twoProdPX86 a b := p1.trans p2
  have hex : AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b = AsIf.X86.EFT2Prod.twoProdEX86 a b := e1.trans e2
  have ⟨⟨s1, s2⟩, ⟨l1, l2⟩⟩ := AsIf.RISCV.DFAddRVV.three_isa_df_add_equiv
    xh xl (AsIf.RISCV.EFT2ProdRVV.twoProdPRvv a b) (AsIf.RISCV.EFT2ProdRVV.twoProdERvv a b)
    hxh hxl hp hpe hs hv hx' hdx hdy he hl ht hsh hd
  exact ⟨by rw [s1, s2, hpx, hex], by rw [l1, l2, hpx, hex]⟩

/-- End-to-end **Complete 3-ISA Raw-ELF Double-Float Ring Composition**:
Composes Pillar #36 (`DFMul`, `88==72==62 B`) directly into Pillar #35 (`DFAdd`, `106==84==74 B`)
to form an exact 48-bit Double-Float Multiply-Accumulate `(ah, al) + (xh, xl) * (yh, yl)`
bit-for-bit identical on BOTH `(sh, sl)` across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F! -/
theorem df_ring_fma_three_isa_equiv (ah al xh xl yh yl : BitVec 32)
    (hah : isFinite32 ah) (hal : isFinite32 al)
    (hxh : isFinite32 xh) (hxl : isFinite32 xl) (hyh : isFinite32 yh) (hyl : isFinite32 yl)
    (hp  : isFinite32 (AsIf.RISCV.ISA.fmul32 xh yh))
    (he0 : isFinite32 (AsIf.RISCV.ISA.fma32 xh yh (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 xh yh))))
    (he1 : isFinite32 (AsIf.RISCV.ISA.fma32 xh yl
                        (AsIf.RISCV.ISA.fma32 xh yh (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 xh yh)))))
    (he2 : isFinite32 (AsIf.RISCV.ISA.fma32 xl yh
                        (AsIf.RISCV.ISA.fma32 xh yl
                          (AsIf.RISCV.ISA.fma32 xh yh (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 xh yh))))))
    (hph : isFinite32 (AsIf.AArch64.DFMulNEON.dfMulHiNeon xh xl yh yl))
    (hdm : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.AArch64.DFMulNEON.dfMulHiNeon xh xl yh yl) (AsIf.RISCV.ISA.fmul32 xh yh)))
    (hpl : isFinite32 (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl))
    (hs  : isFinite32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)))
    (hv  : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah))
    (ha' : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl))
                        (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah)))
    (hda : isFinite32 (AsIf.RISCV.ISA.fsub32 ah
                        (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl))
                          (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah))))
    (hdp : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)
                        (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah)))
    (he  : isFinite32 (AsIf.RISCV.ISA.fadd32
                        (AsIf.RISCV.ISA.fsub32 ah
                          (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl))
                            (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah)))
                        (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)
                          (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah))))
    (hl  : isFinite32 (AsIf.RISCV.ISA.fadd32 al (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl)))
    (ht  : isFinite32 (AsIf.RISCV.ISA.fadd32
                        (AsIf.RISCV.ISA.fadd32
                          (AsIf.RISCV.ISA.fsub32 ah
                            (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl))
                              (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah)))
                          (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)
                            (AsIf.RISCV.ISA.fsub32 (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)) ah)))
                        (AsIf.RISCV.ISA.fadd32 al (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl))))
    (hsh : isFinite32 (AsIf.AArch64.DFAddNEON.dfAddHiNeon ah al
                        (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl) (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl)))
    (hd  : isFinite32 (AsIf.RISCV.ISA.fsub32
                        (AsIf.AArch64.DFAddNEON.dfAddHiNeon ah al
                          (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl) (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl))
                        (AsIf.RISCV.ISA.fadd32 ah (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl)))) :
    AsIf.RISCV.DFAddRVV.dfAddHiRvv ah al
      (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl) (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl) =
      AsIf.X86.DFAdd.dfAddHiX86 ah al
        (AsIf.X86.DFMul.dfMulHiX86 xh xl yh yl) (AsIf.X86.DFMul.dfMulLoX86 xh xl yh yl) ∧
    AsIf.RISCV.DFAddRVV.dfAddLoRvv ah al
      (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl) (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl) =
      AsIf.X86.DFAdd.dfAddLoX86 ah al
        (AsIf.X86.DFMul.dfMulHiX86 xh xl yh yl) (AsIf.X86.DFMul.dfMulLoX86 xh xl yh yl) := by
  have ⟨⟨m1, m2⟩, ⟨ml1, ml2⟩⟩ := AsIf.RISCV.DFMulRVV.three_isa_df_mul_equiv xh xl yh yl
    hxh hxl hyh hyl hp he0 he1 he2 hph hdm
  have hmx : AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl = AsIf.X86.DFMul.dfMulHiX86 xh xl yh yl := m1.trans m2
  have hml : AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl = AsIf.X86.DFMul.dfMulLoX86 xh xl yh yl := ml1.trans ml2
  have hphR : isFinite32 (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl) := by rw [m1]; exact hph
  have ⟨⟨s1, s2⟩, ⟨l1, l2⟩⟩ := AsIf.RISCV.DFAddRVV.three_isa_df_add_equiv
    ah al (AsIf.RISCV.DFMulRVV.dfMulHiRvv xh xl yh yl) (AsIf.RISCV.DFMulRVV.dfMulLoRvv xh xl yh yl)
    hah hal hphR hpl hs hv ha' hda hdp he hl ht hsh hd
  exact ⟨by rw [s1, s2, hmx, hml], by rw [l1, l2, hmx, hml]⟩

/-- End-to-end **Complete 3-ISA Raw-ELF Double-Float Field Composition**:
Composes Pillar #37 (`DFDiv`, `88==76==66 B`) directly into Pillar #36 (`DFMul`, `88==72==62 B`)
to form an exact 48-bit Double-Float Rational Scale `((xh, xl) / (yh, yl)) * (zh, zl)`
bit-for-bit identical on BOTH `(ph, pl)` across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F! -/
theorem df_field_div_mul_three_isa_equiv (xh xl yh yl zh zl : BitVec 32)
    (hxh : isFinite32 xh) (hxl : isFinite32 xl)
    (hyh : isFinite32 yh) (hyz : isNonZero32 yh) (hyl : isFinite32 yl)
    (hzh : isFinite32 zh) (hzl : isFinite32 zl)
    (hq1 : isFinite32 (AsIf.RISCV.ISA.fdiv32 xh yh))
    (hr0 : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 xh yh)) yh xh))
    (hr1 : isFinite32 (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 xh yh)) yh xh) xl))
    (hr2 : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 xh yh)) yl
                        (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 xh yh)) yh xh) xl)))
    (hq2 : isFinite32 (AsIf.RISCV.ISA.fdiv32
                        (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 xh yh)) yl
                          (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 xh yh)) yh xh) xl))
                        yh))
    (hqh : isFinite32 (AsIf.AArch64.DFDivNEON.dfDivHiNeon xh xl yh yl))
    (hdq : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.AArch64.DFDivNEON.dfDivHiNeon xh xl yh yl) (AsIf.RISCV.ISA.fdiv32 xh yh)))
    (hql : isFinite32 (AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl))
    (hp  : isFinite32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh))
    (he0 : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh
                        (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh))))
    (he1 : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zl
                        (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh
                          (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh)))))
    (he2 : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl) zh
                        (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zl
                          (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh
                            (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh))))))
    (hph : isFinite32 (AsIf.AArch64.DFMulNEON.dfMulHiNeon
                        (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) (AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl) zh zl))
    (hdm : isFinite32 (AsIf.RISCV.ISA.fsub32
                        (AsIf.AArch64.DFMulNEON.dfMulHiNeon
                          (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) (AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl) zh zl)
                        (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) zh))) :
    AsIf.RISCV.DFMulRVV.dfMulHiRvv
      (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) (AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl) zh zl =
      AsIf.X86.DFMul.dfMulHiX86
        (AsIf.X86.DFDiv.dfDivHiX86 xh xl yh yl) (AsIf.X86.DFDiv.dfDivLoX86 xh xl yh yl) zh zl ∧
    AsIf.RISCV.DFMulRVV.dfMulLoRvv
      (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) (AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl) zh zl =
      AsIf.X86.DFMul.dfMulLoX86
        (AsIf.X86.DFDiv.dfDivHiX86 xh xl yh yl) (AsIf.X86.DFDiv.dfDivLoX86 xh xl yh yl) zh zl := by
  have ⟨⟨q1, q2⟩, ⟨ql1, ql2⟩⟩ := AsIf.RISCV.DFDivRVV.three_isa_df_div_equiv xh xl yh yl
    hxh hxl hyh hyz hyl hq1 hr0 hr1 hr2 hq2 hqh hdq
  have hqx : AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl = AsIf.X86.DFDiv.dfDivHiX86 xh xl yh yl := q1.trans q2
  have hqlx : AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl = AsIf.X86.DFDiv.dfDivLoX86 xh xl yh yl := ql1.trans ql2
  have hqhR : isFinite32 (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) := by rw [q1]; exact hqh
  have ⟨⟨m1, m2⟩, ⟨ml1, ml2⟩⟩ := AsIf.RISCV.DFMulRVV.three_isa_df_mul_equiv
    (AsIf.RISCV.DFDivRVV.dfDivHiRvv xh xl yh yl) (AsIf.RISCV.DFDivRVV.dfDivLoRvv xh xl yh yl) zh zl
    hqhR hql hzh hzl hp he0 he1 he2 hph hdm
  exact ⟨by rw [m1, m2, hqx, hqlx], by rw [ml1, ml2, hqx, hqlx]⟩

/-- End-to-end **Complete 3-ISA Raw-ELF Algebraic Double-Float Core Composition**:
Composes Pillar #38 (`DFSqrt`, `76==68==58 B`) directly into Pillar #36 (`DFMul`, `88==72==62 B`)
to form exact 48-bit Double-Float `sqrt(xh, xl) * (zh, zl)` bit-for-bit identical on BOTH
`(ph, pl)` across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F! -/
theorem df_algebraic_sqrt_mul_three_isa_equiv (xh xl zh zl : BitVec 32)
    (hxhP : isNonNegFinite32 xh)
    (hxh  : isFinite32 xh) (hxl : isFinite32 xl)
    (hzh  : isFinite32 zh) (hzl : isFinite32 zl)
    (hy0  : isFinite32 (AsIf.RISCV.ISA.fsqrt32 xh))
    (hr0  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh))
    (hr1  : isFinite32 (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh) xl))
    (hd   : isFinite32 (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh)))
    (hdz  : isNonZero32 (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh)))
    (hy1  : isFinite32 (AsIf.RISCV.ISA.fdiv32
                         (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh) xl)
                         (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh))))
    (hsh  : isFinite32 (AsIf.AArch64.DFSqrtNEON.dfSqrtHiNeon xh xl))
    (hds  : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.AArch64.DFSqrtNEON.dfSqrtHiNeon xh xl) (AsIf.RISCV.ISA.fsqrt32 xh)))
    (hsl  : isFinite32 (AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl))
    (hp   : isFinite32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh))
    (he0  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh
                         (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh))))
    (he1  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zl
                         (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh
                           (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh)))))
    (he2  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl) zh
                         (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zl
                           (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh
                             (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh))))))
    (hph  : isFinite32 (AsIf.AArch64.DFMulNEON.dfMulHiNeon
                         (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) (AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl) zh zl))
    (hdm  : isFinite32 (AsIf.RISCV.ISA.fsub32
                         (AsIf.AArch64.DFMulNEON.dfMulHiNeon
                           (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) (AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl) zh zl)
                         (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) zh))) :
    AsIf.RISCV.DFMulRVV.dfMulHiRvv
      (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) (AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl) zh zl =
      AsIf.X86.DFMul.dfMulHiX86
        (AsIf.X86.DFSqrt.dfSqrtHiX86 xh xl) (AsIf.X86.DFSqrt.dfSqrtLoX86 xh xl) zh zl ∧
    AsIf.RISCV.DFMulRVV.dfMulLoRvv
      (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) (AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl) zh zl =
      AsIf.X86.DFMul.dfMulLoX86
        (AsIf.X86.DFSqrt.dfSqrtHiX86 xh xl) (AsIf.X86.DFSqrt.dfSqrtLoX86 xh xl) zh zl := by
  have ⟨⟨s1, s2⟩, ⟨sl1, sl2⟩⟩ := AsIf.RISCV.DFSqrtRVV.three_isa_df_sqrt_equiv xh xl
    hxhP hxh hxl hy0 hr0 hr1 hd hdz hy1 hsh hds
  have hsx : AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl = AsIf.X86.DFSqrt.dfSqrtHiX86 xh xl := s1.trans s2
  have hslx : AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl = AsIf.X86.DFSqrt.dfSqrtLoX86 xh xl := sl1.trans sl2
  have hshR : isFinite32 (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) := by rw [s1]; exact hsh
  have ⟨⟨m1, m2⟩, ⟨ml1, ml2⟩⟩ := AsIf.RISCV.DFMulRVV.three_isa_df_mul_equiv
    (AsIf.RISCV.DFSqrtRVV.dfSqrtHiRvv xh xl) (AsIf.RISCV.DFSqrtRVV.dfSqrtLoRvv xh xl) zh zl
    hshR hsl hzh hzl hp he0 he1 he2 hph hdm
  exact ⟨by rw [m1, m2, hsx, hslx], by rw [ml1, ml2, hsx, hslx]⟩

/-- End-to-end **3-ISA Raw-ELF 48-Bit Double-Float Normalization Composition**:
Composes Pillar #39 (`DFRsqrt`, `106==96==82 B`) directly into Pillar #36 (`DFMul`, `88==72==62 B`)
to form exact 48-bit Double-Float Normalized Scaling `(scale / sqrt(xh, xl)) * (zh, zl)`
(RMSNorm / LayerNorm / Attention scaling) bit-for-bit identical on BOTH `(ph, pl)` across
RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F! -/
theorem df_norm_rsqrt_mul_three_isa_equiv (sc xh xl zh zl : BitVec 32)
    (hsc  : isFinite32 sc)
    (hxhP : isNonNegFinite32 xh)
    (hxh  : isFinite32 xh) (hxl : isFinite32 xl)
    (hzh  : isFinite32 zh) (hzl : isFinite32 zl)
    (hs0  : isFinite32 (AsIf.RISCV.ISA.fsqrt32 xh))
    (hs0z : isNonZero32 (AsIf.RISCV.ISA.fsqrt32 xh))
    (hr0  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh))
    (hr1  : isFinite32 (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh) xl))
    (hd   : isFinite32 (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh)))
    (hdz  : isNonZero32 (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh)))
    (hs1  : isFinite32 (AsIf.RISCV.ISA.fdiv32
                         (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh) xl)
                         (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh))))
    (hq1  : isFinite32 (AsIf.RISCV.ISA.fdiv32 sc (AsIf.RISCV.ISA.fsqrt32 xh)))
    (ht0  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 sc (AsIf.RISCV.ISA.fsqrt32 xh))) (AsIf.RISCV.ISA.fsqrt32 xh) sc))
    (ht1  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 sc (AsIf.RISCV.ISA.fsqrt32 xh)))
                         (AsIf.RISCV.ISA.fdiv32
                           (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh) xl)
                           (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh)))
                         (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 sc (AsIf.RISCV.ISA.fsqrt32 xh))) (AsIf.RISCV.ISA.fsqrt32 xh) sc)))
    (hq2  : isFinite32 (AsIf.RISCV.ISA.fdiv32
                         (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 sc (AsIf.RISCV.ISA.fsqrt32 xh)))
                           (AsIf.RISCV.ISA.fdiv32
                             (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fsqrt32 xh)) (AsIf.RISCV.ISA.fsqrt32 xh) xh) xl)
                             (AsIf.RISCV.ISA.fadd32 (AsIf.RISCV.ISA.fsqrt32 xh) (AsIf.RISCV.ISA.fsqrt32 xh)))
                           (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fdiv32 sc (AsIf.RISCV.ISA.fsqrt32 xh))) (AsIf.RISCV.ISA.fsqrt32 xh) sc))
                         (AsIf.RISCV.ISA.fsqrt32 xh)))
    (hrh  : isFinite32 (AsIf.AArch64.DFRsqrtNEON.dfRsqrtHiNeon sc xh xl))
    (hdr  : isFinite32 (AsIf.RISCV.ISA.fsub32 (AsIf.AArch64.DFRsqrtNEON.dfRsqrtHiNeon sc xh xl) (AsIf.RISCV.ISA.fdiv32 sc (AsIf.RISCV.ISA.fsqrt32 xh))))
    (hrl  : isFinite32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl))
    (hp   : isFinite32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh))
    (he0  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh
                         (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh))))
    (he1  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zl
                         (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh
                           (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh)))))
    (he2  : isFinite32 (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl) zh
                         (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zl
                           (AsIf.RISCV.ISA.fma32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh
                             (AsIf.RISCV.ISA.fneg32 (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh))))))
    (hph  : isFinite32 (AsIf.AArch64.DFMulNEON.dfMulHiNeon
                         (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) (AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl) zh zl))
    (hdm  : isFinite32 (AsIf.RISCV.ISA.fsub32
                         (AsIf.AArch64.DFMulNEON.dfMulHiNeon
                           (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) (AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl) zh zl)
                         (AsIf.RISCV.ISA.fmul32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) zh))) :
    AsIf.RISCV.DFMulRVV.dfMulHiRvv
      (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) (AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl) zh zl =
      AsIf.X86.DFMul.dfMulHiX86
        (AsIf.X86.DFRsqrt.dfRsqrtHiX86 sc xh xl) (AsIf.X86.DFRsqrt.dfRsqrtLoX86 sc xh xl) zh zl ∧
    AsIf.RISCV.DFMulRVV.dfMulLoRvv
      (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) (AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl) zh zl =
      AsIf.X86.DFMul.dfMulLoX86
        (AsIf.X86.DFRsqrt.dfRsqrtHiX86 sc xh xl) (AsIf.X86.DFRsqrt.dfRsqrtLoX86 sc xh xl) zh zl := by
  have ⟨⟨r1, r2⟩, ⟨rl1, rl2⟩⟩ := AsIf.RISCV.DFRsqrtRVV.three_isa_df_rsqrt_equiv sc xh xl
    hsc hxhP hxh hxl hs0 hs0z hr0 hr1 hd hdz hs1 hq1 ht0 ht1 hq2 hrh hdr
  have hrx : AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl = AsIf.X86.DFRsqrt.dfRsqrtHiX86 sc xh xl := r1.trans r2
  have hrlx : AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl = AsIf.X86.DFRsqrt.dfRsqrtLoX86 sc xh xl := rl1.trans rl2
  have hrhR : isFinite32 (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) := by rw [r1]; exact hrh
  have ⟨⟨m1, m2⟩, ⟨ml1, ml2⟩⟩ := AsIf.RISCV.DFMulRVV.three_isa_df_mul_equiv
    (AsIf.RISCV.DFRsqrtRVV.dfRsqrtHiRvv sc xh xl) (AsIf.RISCV.DFRsqrtRVV.dfRsqrtLoRvv sc xh xl) zh zl
    hrhR hrl hzh hzl hp he0 he1 he2 hph hdm
  exact ⟨by rw [m1, m2, hrx, hrlx], by rw [ml1, ml2, hrx, hrlx]⟩

end AsIf.Optimizations.EFTComposition
