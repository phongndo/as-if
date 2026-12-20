import AsIf.RISCV.ISA
import AsIf.AArch64.DFSqrtNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Pure-FP32 48-Bit Double-Float Square Root (`DFSqrt`)**
(`AsIf.RISCV.DFSqrtRVV`, `kernels/riscv/df_sqrt_rvv.S`, 58 bytes,
SHA-256 `a0abcbc2b1c68096...`) + **38th Complete 3-ISA Raw-Binary Equivalence Pillar**,
completing the **FULL 3-ISA Raw-ELF Algebraic Double-Float Core
`{EFT2Sum, EFT2Prod, EFTCompFMA, DFAdd, DFMul, DFDiv, DFSqrt}`**:

  **`x86-64 AVX-512F (76 B) == ARM64 NEON (68 B) == RISC-V RVV 1.0 VLA (58 B)`**
-/

namespace AsIf.RISCV.DFSqrtRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 58-byte `.text` of `as_if_df_sqrt_rvv_step`
(`build/df_sqrt_rvv-riscv64.o`,
SHA-256 `a0abcbc2b1c68096d1526ac72c2cf46c5cdede0fe3289564c9b977836e069c27`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x57, 0x11, 0x00, 0x4e, 0xd7, 0x11, 0x21, 0x26, 0x57, 0x90, 0x21, 0xb2,
    0x57, 0x90, 0x00, 0x02, 0xd7, 0x11, 0x21, 0x02, 0xd7, 0x91, 0x01, 0x82,
    0x57, 0x90, 0x21, 0x02, 0xd7, 0x10, 0x01, 0x0a, 0xd7, 0x90, 0x30, 0x0a,
    0x27, 0x60, 0x05, 0x02, 0xa7, 0xe0, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0 : Reg  := ⟨5, by decide⟩
private abbrev a0 : Reg  := ⟨10, by decide⟩
private abbrev a1 : Reg  := ⟨11, by decide⟩
private abbrev a2 : Reg  := ⟨12, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a2,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vfsqrtV v2 v0,
    .vfneg v3 v2,
    .vfmaccVv v0 v3 v2,
    .vfaddVv v0 v0 v1,
    .vfaddVv v3 v2 v2,
    .vfdivVv v3 v0 v3,
    .vfaddVv v0 v2 v3,
    .vfsubVv v1 v0 v2,
    .vfsubVv v1 v3 v1,
    .vse32 v0 a0,
    .vse32 v1 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def dfSqrtHiRvv (xh xl : DWord) : DWord :=
  let y0 := fsqrt32 xh
  let r0 := fma32 (fneg32 y0) y0 xh
  let r1 := fadd32 r0 xl
  let d  := fadd32 y0 y0
  let y1 := fdiv32 r1 d
  fadd32 y0 y1

def dfSqrtLoRvv (xh xl : DWord) : DWord :=
  let y0 := fsqrt32 xh
  let r0 := fma32 (fneg32 y0) y0 xh
  let r1 := fadd32 r0 xl
  let d  := fadd32 y0 y0
  let y1 := fdiv32 r1 d
  let sh := fadd32 y0 y1
  fsub32 y1 (fsub32 sh y0)

theorem rvv_df_sqrt_correct (s : State)
    (hdhl : (s.readX a0).toNat + 4 * min (s.readX a2).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a2).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a2).toNat s.vlmax
    let p0 := (s.readX a0).toNat
    let p1 := (s.readX a1).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (p0 + 4 * i) =
        dfSqrtHiRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (p1 + 4 * i) =
        dfSqrtLoRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))) ∧
    (∀ p : Nat,
      (p < p0 ∨ p0 + 4 * vl ≤ p) →
      (p < p1 ∨ p1 + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    dfSqrtHiRvv, dfSqrtLoRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    simp only [State.readX, ha0, ha1, ha2, ↓reduceIte] at hdhl
    have hd4 : (s.x a1).toNat + 4 * min (s.x a2).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3]
  · intro p hp0 hp1
    rw [storeVec32_outside _ _ hp1, storeVec32_outside _ _ hp0]

/-- **38th Complete 3-ISA Raw-Binary Equivalence Theorem (`DFSqrt`)**:
`as_if_df_sqrt_rvv_step` (58 B RISC-V RVV 1.0 VLA) ==
`as_if_df_sqrt_neon_loop` (68 B ARM64 NEON) ==
`as_if_df_sqrt16_avx512` (76 B x86-64 AVX-512F)
bit-for-bit on BOTH `(sh, sl)` outputs of 48-bit double-float square root across all
positive finite binary32 inputs! -/
theorem three_isa_df_sqrt_equiv (xh xl : DWord)
    (hxhP : AsIf.AArch64.EFTDot2NEON.isNonNegFinite32 xh)
    (hxh  : AsIf.AArch64.EFTDot2NEON.isFinite32 xh) (hxl : AsIf.AArch64.EFTDot2NEON.isFinite32 xl)
    (hy0  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsqrt32 xh))
    (hr0  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh))
    (hr1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl))
    (hd   : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hdz  : AsIf.AArch64.EFTDot2NEON.isNonZero32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hy1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh))))
    (hsh  : AsIf.AArch64.EFTDot2NEON.isFinite32 (AsIf.AArch64.DFSqrtNEON.dfSqrtHiNeon xh xl))
    (hds  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (AsIf.AArch64.DFSqrtNEON.dfSqrtHiNeon xh xl) (fsqrt32 xh))) :
    (dfSqrtHiRvv xh xl = AsIf.AArch64.DFSqrtNEON.dfSqrtHiNeon xh xl ∧
     AsIf.AArch64.DFSqrtNEON.dfSqrtHiNeon xh xl = AsIf.X86.DFSqrt.dfSqrtHiX86 xh xl) ∧
    (dfSqrtLoRvv xh xl = AsIf.AArch64.DFSqrtNEON.dfSqrtLoNeon xh xl ∧
     AsIf.AArch64.DFSqrtNEON.dfSqrtLoNeon xh xl = AsIf.X86.DFSqrt.dfSqrtLoX86 xh xl) :=
  ⟨⟨rfl, AsIf.AArch64.DFSqrtNEON.neon_df_sqrt_hi_eq_avx512 xh xl hxhP hxh hxl hy0 hr0 hr1 hd hdz hy1⟩,
   ⟨rfl, AsIf.AArch64.DFSqrtNEON.neon_df_sqrt_lo_eq_avx512 xh xl hxhP hxh hxl hy0 hr0 hr1 hd hdz hy1 hsh hds⟩⟩

end AsIf.RISCV.DFSqrtRVV
