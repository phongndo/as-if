import AsIf.RISCV.CrossEntropyBwdRVV
import AsIf.RISCV.SwiGLUBwdRVV
import AsIf.RISCV.MomentumSGDRVV
import AsIf.RISCV.AXPBYRVV
import AsIf.RISCV.EFT2SumRVV

/-!
End-to-end **3-ISA Raw-ELF Transformer Backward + Optimizer + Compensated EFT Composition**
(`AsIf.Optimizations.TransformerBwdComposition`):

Composes our raw-ELF 3-ISA equivalence pillars across **x86-64 AVX-512F == ARM64 NEON ==
RISC-V RVV 1.0 VLA** into multi-stage training and compensated accumulation pipelines:
1. **`ce_swiglu_bwd_three_isa_equiv`**: Composes Pillar #26 (`CrossEntropyBwd`) directly into
   Pillar #30 (`SwiGLUBwd`), proving bit-exact equality on BOTH `(dgate, dup)` gradients across
   all three ISAs!
2. **`swiglu_momentum_sgd_three_isa_equiv`**: Composes Pillar #30 (`SwiGLUBwd`) directly into
   Pillar #29 (`MomentumSGD`), proving bit-exact equality on BOTH updated velocity `v_out` and
   updated weight `w_out` across all three ISAs!
3. **`axpby_twosum_three_isa_equiv`**: Composes Pillar #31 (`AXPBY`) directly into Milestone
   Pillar #32 (`EFT2Sum`, Knuth's exact `TwoSum`), proving bit-exact equality on BOTH the
   rounded accumulator `s` and the exact compensated rounding residual `e` across all three ISAs!
-/

namespace AsIf.Optimizations.TransformerBwdComposition

open AsIf AsIf.AArch64.EFTDot2NEON

/-- End-to-end 3-ISA Raw-ELF composition: `CrossEntropyBwd` (#26) → `SwiGLUBwd` (#30)
is bit-identical on BOTH `(dgate, dup)` across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F. -/
theorem ce_swiglu_bwd_three_isa_equiv (scale p y gate up : BitVec 32)
    (hs   : isFinite32 scale)
    (hp   : isFinite32 p)
    (hy   : isFinite32 y)
    (hg   : isFinite32 gate)
    (hu   : isFinite32 up)
    (hsub : isFinite32 (AsIf.RISCV.ISA.fsub32 p y))
    (hdy  : isFinite32 (AsIf.RISCV.CrossEntropyBwdRVV.ceBwdRvv scale p y)) :
    AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv
        (AsIf.RISCV.CrossEntropyBwdRVV.ceBwdRvv scale p y) up =
      AsIf.X86.SwiGLUBwd.swigluDGateX86
        (AsIf.X86.CrossEntropyBwd.ceBwdX86 scale p y) up ∧
    AsIf.RISCV.SwiGLUBwdRVV.swigluDUpRvv
        (AsIf.RISCV.CrossEntropyBwdRVV.ceBwdRvv scale p y) gate =
      AsIf.X86.SwiGLUBwd.swigluDUpX86
        (AsIf.X86.CrossEntropyBwd.ceBwdX86 scale p y) gate := by
  have ⟨c1, c2⟩ := AsIf.RISCV.CrossEntropyBwdRVV.three_isa_ce_bwd_equiv scale p y hs hp hy hsub
  have hcx : AsIf.RISCV.CrossEntropyBwdRVV.ceBwdRvv scale p y =
      AsIf.X86.CrossEntropyBwd.ceBwdX86 scale p y := c1.trans c2
  have ⟨⟨g1, g2⟩, ⟨u1, u2⟩⟩ := AsIf.RISCV.SwiGLUBwdRVV.three_isa_swiglu_bwd_equiv
    (AsIf.RISCV.CrossEntropyBwdRVV.ceBwdRvv scale p y) gate up hdy hg hu
  exact ⟨by rw [g1, g2, hcx], by rw [u1, u2, hcx]⟩

/-- End-to-end 3-ISA Raw-ELF composition: `SwiGLUBwd` (#30) → `MomentumSGD` (#29)
is bit-identical on BOTH `(v_out, w_out)` across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F. -/
theorem swiglu_momentum_sgd_three_isa_equiv (mu lr w v dy up : BitVec 32)
    (hmu  : isFinite32 mu)
    (hlr  : isFinite32 lr)
    (hw   : isFinite32 w)
    (hv   : isFinite32 v)
    (hdy  : isFinite32 dy)
    (hu   : isFinite32 up)
    (hg   : isFinite32 (AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv dy up))
    (hmv  : isFinite32 (AsIf.RISCV.ISA.fmul32 mu v))
    (hv'  : isFinite32 (AsIf.RISCV.MomentumSGDRVV.momentumVelRvv mu v
              (AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv dy up)))
    (hlv  : isFinite32 (AsIf.RISCV.ISA.fmul32 lr
              (AsIf.RISCV.MomentumSGDRVV.momentumVelRvv mu v
                (AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv dy up)))) :
    AsIf.RISCV.MomentumSGDRVV.momentumVelRvv mu v
        (AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv dy up) =
      AsIf.X86.MomentumSGD.momentumVelX86 mu v
        (AsIf.X86.SwiGLUBwd.swigluDGateX86 dy up) ∧
    AsIf.RISCV.MomentumSGDRVV.momentumWeightRvv mu lr w v
        (AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv dy up) =
      AsIf.X86.MomentumSGD.momentumWeightX86 mu lr w v
        (AsIf.X86.SwiGLUBwd.swigluDGateX86 dy up) := by
  have ⟨⟨g1, g2⟩, _⟩ := AsIf.RISCV.SwiGLUBwdRVV.three_isa_swiglu_bwd_equiv dy dy up hdy hdy hu
  have hgx : AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv dy up =
      AsIf.X86.SwiGLUBwd.swigluDGateX86 dy up := g1.trans g2
  have ⟨⟨v1, v2⟩, ⟨w1, w2⟩⟩ := AsIf.RISCV.MomentumSGDRVV.three_isa_momentum_sgd_equiv
    mu lr w v (AsIf.RISCV.SwiGLUBwdRVV.swigluDGateRvv dy up) hmu hlr hw hv hg hmv hv' hlv
  exact ⟨by rw [v1, v2, hgx], by rw [w1, w2, hgx]⟩

/-- End-to-end 3-ISA Raw-ELF composition: `AXPBY` (#31) → Knuth `EFT2Sum` (#32)
is bit-identical on BOTH `(s, e)` compensated outputs across
RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F. -/
theorem axpby_twosum_three_isa_equiv (acc alpha beta x y : BitVec 32)
    (hacc : isFinite32 acc)
    (ha   : isFinite32 alpha)
    (hb   : isFinite32 beta)
    (hx   : isFinite32 x)
    (hy   : isFinite32 y)
    (hax  : isFinite32 (AsIf.RISCV.ISA.fmul32 alpha x))
    (hby  : isFinite32 (AsIf.RISCV.ISA.fmul32 beta y))
    (hupd : isFinite32 (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y))
    (hs   : isFinite32 (AsIf.RISCV.ISA.fadd32 acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y)))
    (hbb  : isFinite32 (AsIf.RISCV.ISA.fsub32
              (AsIf.RISCV.ISA.fadd32 acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y)) acc))
    (haa  : isFinite32 (AsIf.RISCV.ISA.fsub32
              (AsIf.RISCV.ISA.fadd32 acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y))
              (AsIf.RISCV.ISA.fsub32
                (AsIf.RISCV.ISA.fadd32 acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y)) acc)))
    (hda  : isFinite32 (AsIf.RISCV.ISA.fsub32 acc
              (AsIf.RISCV.ISA.fsub32
                (AsIf.RISCV.ISA.fadd32 acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y))
                (AsIf.RISCV.ISA.fsub32
                  (AsIf.RISCV.ISA.fadd32 acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y)) acc))))
    (hdb  : isFinite32 (AsIf.RISCV.ISA.fsub32
              (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y)
              (AsIf.RISCV.ISA.fsub32
                (AsIf.RISCV.ISA.fadd32 acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y)) acc))) :
    AsIf.RISCV.EFT2SumRVV.twoSumSRvv acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y) =
      AsIf.X86.EFT2Sum.twoSumSX86 acc (AsIf.X86.AXPBY.axpbyX86 alpha beta x y) ∧
    AsIf.RISCV.EFT2SumRVV.twoSumERvv acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y) =
      AsIf.X86.EFT2Sum.twoSumEX86 acc (AsIf.X86.AXPBY.axpbyX86 alpha beta x y) := by
  have ⟨a1, a2⟩ := AsIf.RISCV.AXPBYRVV.three_isa_axpby_equiv alpha beta x y ha hb hx hy hax hby
  have haxp : AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y =
      AsIf.X86.AXPBY.axpbyX86 alpha beta x y := a1.trans a2
  have ⟨⟨s1, s2⟩, ⟨e1, e2⟩⟩ := AsIf.RISCV.EFT2SumRVV.three_isa_eft_twosum_equiv
    acc (AsIf.RISCV.AXPBYRVV.axpbyRvv alpha beta x y) hacc hupd hs hbb haa hda hdb
  exact ⟨by rw [s1, s2, haxp], by rw [e1, e2, haxp]⟩

end AsIf.Optimizations.TransformerBwdComposition
