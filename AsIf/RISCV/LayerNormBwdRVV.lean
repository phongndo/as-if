import AsIf.RISCV.ISA
import AsIf.AArch64.LayerNormBwdNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused LayerNorm Backward Gradient**
(`AsIf.RISCV.LayerNormBwdRVV`, `kernels/riscv/layernorm_bwd_rvv.S`, 46 bytes,
SHA-256 `14baae938d904023...`) + **25th Complete 3-ISA Raw-Binary Equivalence Pillar
(QUARTER-CENTURY MILESTONE!)**:

  **`x86-64 AVX-512F (64 B) == ARM64 NEON (56 B) == RISC-V RVV 1.0 VLA (46 B)`**
-/

namespace AsIf.RISCV.LayerNormBwdRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 46-byte `.text` of `as_if_layernorm_bwd_rvv_step`
(`build/layernorm_bwd_rvv-riscv64.o`,
SHA-256 `14baae938d90402339a1715a4c0c95b20d1246527e74b0d26852308582dd2ec6`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0xd7, 0x51, 0x05, 0x5e, 0x57, 0xd2, 0x05, 0x5e, 0xd7, 0x52, 0x06, 0x5e,
    0x57, 0x90, 0x01, 0x0a, 0xd7, 0x10, 0x12, 0x92, 0x57, 0x90, 0x00, 0x0a,
    0x57, 0x90, 0x02, 0x92, 0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev fa2 : FReg := ⟨12, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v5  : VReg := ⟨5, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vfmvVf v3 fa0,
    .vfmvVf v4 fa1,
    .vfmvVf v5 fa2,
    .vfsubVv v0 v0 v3,
    .vfmulVv v1 v1 v4,
    .vfsubVv v0 v0 v1,
    .vfmulVv v0 v0 v5,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def layerNormBwdRvv (c1 c2 invStd g xhat : DWord) : DWord :=
  fmul32 (fsub32 (fsub32 g c1) (fmul32 xhat c2)) invStd

theorem rvv_layernorm_bwd_correct (s : State) :
    let e := eval s ops
    let vl     := min (s.readX a3).toNat s.vlmax
    let pdx    := (s.readX a0).toNat
    let pg     := (s.readX a1).toNat
    let px     := (s.readX a2).toNat
    let c1     := s.f fa0
    let c2     := s.f fa1
    let invStd := s.f fa2
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdx + 4 * i) =
        layerNormBwdRvv c1 c2 invStd
          (readD s.mem (pg + 4 * i))
          (readD s.mem (px + 4 * i))) ∧
    (∀ p : Nat, (p < pdx ∨ pdx + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    layerNormBwdRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ha3 : a3.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ha3, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide, show a2 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v3, v4, v5]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_layernorm_bwd_eq_neon (c1 c2 invStd g xhat : DWord) :
    layerNormBwdRvv c1 c2 invStd g xhat =
      AsIf.AArch64.LayerNormBwdNEON.layerNormBwdNeon c1 c2 invStd g xhat := rfl

/-- **25th Complete 3-ISA Raw-Binary Equivalence Theorem (QUARTER-CENTURY MILESTONE!)**:
`as_if_layernorm_bwd_rvv_step` (46 B RISC-V RVV 1.0 VLA) ==
`as_if_layernorm_bwd_neon_loop` (56 B ARM64 NEON) ==
`as_if_layernorm_bwd16_avx512` (64 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs, preserving exact
LayerNorm radial zero-gradient invariance (`dx = +0.0f` vs FMA `-2^-46 = 0xa8800000`)! -/
theorem three_isa_layernorm_bwd_equiv (c1 c2 invStd g xhat : DWord)
    (hc1  : AsIf.AArch64.EFTDot2NEON.isFinite32 c1)
    (hc2  : AsIf.AArch64.EFTDot2NEON.isFinite32 c2)
    (hinv : AsIf.AArch64.EFTDot2NEON.isFinite32 invStd)
    (hg   : AsIf.AArch64.EFTDot2NEON.isFinite32 g)
    (hx   : AsIf.AArch64.EFTDot2NEON.isFinite32 xhat)
    (hs1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 g c1))
    (hp1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 xhat c2))
    (hs2  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fsub32 g c1) (fmul32 xhat c2))) :
    layerNormBwdRvv c1 c2 invStd g xhat =
      AsIf.AArch64.LayerNormBwdNEON.layerNormBwdNeon c1 c2 invStd g xhat ∧
    AsIf.AArch64.LayerNormBwdNEON.layerNormBwdNeon c1 c2 invStd g xhat =
      AsIf.X86.LayerNormBwd.layerNormBwdX86 c1 c2 invStd g xhat :=
  ⟨rfl, AsIf.AArch64.LayerNormBwdNEON.neon_layernorm_bwd_eq_avx512 c1 c2 invStd g xhat hc1 hc2 hinv hg hx hs1 hp1 hs2⟩

end AsIf.RISCV.LayerNormBwdRVV
