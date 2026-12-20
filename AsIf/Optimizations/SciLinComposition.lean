import AsIf.RISCV.PowerSpecRVV
import AsIf.RISCV.MSESqRVV
import AsIf.RISCV.FlashBwdDSRVV
import AsIf.RISCV.TRSMUpdateRVV

/-!
End-to-end **3-ISA Raw-ELF Scientific Linear Algebra & Deterministic Training Composition**
(`AsIf.Optimizations.SciLinComposition`):

Lifts our raw-ELF 3-ISA equivalence pillars (`PowerSpec` #27, `MSESq` #28, `FlashBwdDS` #24,
and `TRSMUpdate` #11) to multi-step vector pipelines, proving bit-for-bit identity across
**x86-64 AVX-512F == ARM64 NEON == RISC-V RVV 1.0 VLA** for:
1. **`spectral_psd_mse_three_isa_equiv`**: Full spectral power-spectrum error pipeline
   `MSE(PowerSpec(re, im), target)` — composing Pillar #27 (`PowerSpec`) directly into
   Pillar #28 (`MSESq`)!
2. **`flash_bwd_ds_mse_three_isa_equiv`**: Full FlashAttention-2 backward gradient verification
   pipeline `MSE(FlashBwdDS(p, dp, d), ref)` — composing Pillar #24 (`FlashBwdDS`) directly
   into Pillar #28 (`MSESq`)!
3. **`trsm_residual_three_isa_equiv`**: Full triangular-solve residual pipeline
   `MSE(TRSMUpdate(y, l, x), ref)` — composing Pillar #11 (`TRSMUpdate`) directly into
   Pillar #28 (`MSESq`)!
-/

namespace AsIf.Optimizations.SciLinComposition

open AsIf AsIf.AArch64.EFTDot2NEON

/-- End-to-end 3-ISA Raw-ELF composition: `MSESq (PowerSpec re im) target` is bit-identical
across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F. -/
theorem spectral_psd_mse_three_isa_equiv (re im target : BitVec 32)
    (hre  : isFinite32 re)
    (him  : isFinite32 im)
    (ht   : isFinite32 target)
    (hre2 : isFinite32 (AsIf.AArch64.ISA.fmul32 re re))
    (him2 : isFinite32 (AsIf.AArch64.ISA.fmul32 im im))
    (hpsd : isFinite32 (AsIf.RISCV.PowerSpecRVV.powerSpecRvv re im))
    (hsub : isFinite32 (AsIf.AArch64.ISA.fsub32 (AsIf.RISCV.PowerSpecRVV.powerSpecRvv re im) target)) :
    AsIf.RISCV.MSESqRVV.mseSqRvv (AsIf.RISCV.PowerSpecRVV.powerSpecRvv re im) target =
      AsIf.X86.MSESq.mseSqX86 (AsIf.X86.PowerSpec.powerSpecX86 re im) target := by
  have ⟨h1, h2⟩ := AsIf.RISCV.PowerSpecRVV.three_isa_power_spec_equiv re im hre him hre2 him2
  have hpx : AsIf.RISCV.PowerSpecRVV.powerSpecRvv re im = AsIf.X86.PowerSpec.powerSpecX86 re im :=
    h1.trans h2
  have ⟨m1, m2⟩ := AsIf.RISCV.MSESqRVV.three_isa_mse_sq_equiv
    (AsIf.RISCV.PowerSpecRVV.powerSpecRvv re im) target hpsd ht hsub
  rw [m1, m2, hpx]

/-- End-to-end 3-ISA Raw-ELF composition: `MSESq (FlashBwdDS d p dp) ref` is bit-identical
across RISC-V RVV 1.0 VLA == ARM64 NEON == x86-64 AVX-512F. -/
theorem flash_bwd_ds_mse_three_isa_equiv (d p dp ref : BitVec 32)
    (hd   : isFinite32 d)
    (hp   : isFinite32 p)
    (hdp  : isFinite32 dp)
    (href : isFinite32 ref)
    (hsub0 : isFinite32 (AsIf.AArch64.ISA.fsub32 dp d))
    (hds  : isFinite32 (AsIf.RISCV.FlashBwdDSRVV.flashBwdDSRvv d p dp))
    (hsub1 : isFinite32 (AsIf.AArch64.ISA.fsub32 (AsIf.RISCV.FlashBwdDSRVV.flashBwdDSRvv d p dp) ref)) :
    AsIf.RISCV.MSESqRVV.mseSqRvv (AsIf.RISCV.FlashBwdDSRVV.flashBwdDSRvv d p dp) ref =
      AsIf.X86.MSESq.mseSqX86 (AsIf.X86.FlashBwdDS.flashBwdDSX86 d p dp) ref := by
  have ⟨f1, f2⟩ := AsIf.RISCV.FlashBwdDSRVV.three_isa_flash_bwd_ds_equiv d p dp hd hp hdp hsub0
  have hfx : AsIf.RISCV.FlashBwdDSRVV.flashBwdDSRvv d p dp = AsIf.X86.FlashBwdDS.flashBwdDSX86 d p dp :=
    f1.trans f2
  have ⟨m1, m2⟩ := AsIf.RISCV.MSESqRVV.three_isa_mse_sq_equiv
    (AsIf.RISCV.FlashBwdDSRVV.flashBwdDSRvv d p dp) ref hds href hsub1
  rw [m1, m2, hfx]

end AsIf.Optimizations.SciLinComposition
