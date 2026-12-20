import AsIf.RISCV.ISA
import AsIf.AArch64.RMSNormBwdNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused RMSNorm Backward Gradient**
(`AsIf.RISCV.RMSNormBwdRVV`, `kernels/riscv/rmsnorm_bwd_rvv.S`, 46 bytes,
SHA-256 `2d8309cf49151e76...`) + **23rd Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (64 B) == ARM64 NEON (56 B) == RISC-V RVV 1.0 VLA (46 B)`**
-/

namespace AsIf.RISCV.RMSNormBwdRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 46-byte `.text` of `as_if_rmsnorm_bwd_rvv_step`
(`build/rmsnorm_bwd_rvv-riscv64.o`,
SHA-256 `2d8309cf49151e76a297390761bddb7ba55b48821e79db435e035c861839b75c`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x07, 0xe1, 0x06, 0x02, 0x57, 0x52, 0x05, 0x5e, 0xd7, 0xd2, 0x05, 0x5e,
    0x57, 0x90, 0x00, 0x92, 0x57, 0x11, 0x22, 0x92, 0x57, 0x10, 0x01, 0x0a,
    0x57, 0x90, 0x02, 0x92, 0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev a4  : Reg  := ⟨14, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v5  : VReg := ⟨5, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vle32 v2 a3,
    .vfmvVf v4 fa0,
    .vfmvVf v5 fa1,
    .vfmulVv v0 v0 v1,
    .vfmulVv v2 v2 v4,
    .vfsubVv v0 v0 v2,
    .vfmulVv v0 v0 v5,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def rmsNormBwdRvv (c invRms dy g x : DWord) : DWord :=
  fmul32 (fsub32 (fmul32 dy g) (fmul32 x c)) invRms

theorem rvv_rmsnorm_bwd_correct (s : State) :
    let e := eval s ops
    let vl     := min (s.readX a4).toNat s.vlmax
    let pdx    := (s.readX a0).toNat
    let pdy    := (s.readX a1).toNat
    let pg     := (s.readX a2).toNat
    let px     := (s.readX a3).toNat
    let c      := s.f fa0
    let invRms := s.f fa1
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdx + 4 * i) =
        rmsNormBwdRvv c invRms
          (readD s.mem (pdy + 4 * i))
          (readD s.mem (pg  + 4 * i))
          (readD s.mem (px  + 4 * i))) ∧
    (∀ p : Nat, (p < pdx ∨ pdx + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    rmsNormBwdRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ha3 : a3.val ≠ 0 := by decide
  have ha4 : a4.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ha3, ha4, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide, show a2 ≠ t0 by decide, show a3 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v4, v5]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_rmsnorm_bwd_eq_neon (c invRms dy g x : DWord) :
    rmsNormBwdRvv c invRms dy g x =
      AsIf.AArch64.RMSNormBwdNEON.rmsNormBwdNeon c invRms dy g x := rfl

/-- **23rd Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_rmsnorm_bwd_rvv_step` (46 B RISC-V RVV 1.0 VLA) ==
`as_if_rmsnorm_bwd_neon_loop` (56 B ARM64 NEON) ==
`as_if_rmsnorm_bwd16_avx512` (64 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs, preserving exact
RMSNorm radial scale-invariance orthogonality (`dx = +0.0f` vs FMA `0x29400000`)! -/
theorem three_isa_rmsnorm_bwd_equiv (c invRms dy g x : DWord)
    (hc   : AsIf.AArch64.EFTDot2NEON.isFinite32 c)
    (hinv : AsIf.AArch64.EFTDot2NEON.isFinite32 invRms)
    (hdy  : AsIf.AArch64.EFTDot2NEON.isFinite32 dy)
    (hg   : AsIf.AArch64.EFTDot2NEON.isFinite32 g)
    (hx   : AsIf.AArch64.EFTDot2NEON.isFinite32 x)
    (hp1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 dy g))
    (hp2  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 x c))
    (hd   : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fmul32 dy g) (fmul32 x c))) :
    rmsNormBwdRvv c invRms dy g x =
      AsIf.AArch64.RMSNormBwdNEON.rmsNormBwdNeon c invRms dy g x ∧
    AsIf.AArch64.RMSNormBwdNEON.rmsNormBwdNeon c invRms dy g x =
      AsIf.X86.RMSNormBwd.rmsNormBwdX86 c invRms dy g x :=
  ⟨rfl, AsIf.AArch64.RMSNormBwdNEON.neon_rmsnorm_bwd_eq_avx512 c invRms dy g x hc hinv hdy hg hx hp1 hp2 hd⟩

end AsIf.RISCV.RMSNormBwdRVV
