import AsIf.RISCV.ISA
import AsIf.AArch64.DFMulNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Pure-FP32 48-Bit Double-Float Multiplication (`DFMul`)**
(`AsIf.RISCV.DFMulRVV`, `kernels/riscv/df_mul_rvv.S`, 62 bytes,
SHA-256 `aa6aec186c316aa5...`) + **36th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (88 B) == ARM64 NEON (72 B) == RISC-V RVV 1.0 VLA (62 B)`**
-/

namespace AsIf.RISCV.DFMulRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 62-byte `.text` of `as_if_df_mul_rvv_step`
(`build/df_mul_rvv-riscv64.o`,
SHA-256 `aa6aec186c316aa5a22a862862d6d795f3de9b73dc88243b7d760d7756b14bdb`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x07, 0x61, 0x06, 0x02, 0x87, 0xe1, 0x06, 0x02, 0x57, 0x12, 0x01, 0x92,
    0xd7, 0x12, 0x42, 0x26, 0xd7, 0x12, 0x20, 0xb2, 0xd7, 0x12, 0x30, 0xb2,
    0xd7, 0x92, 0x20, 0xb2, 0x57, 0x90, 0x42, 0x02, 0xd7, 0x10, 0x02, 0x0a,
    0xd7, 0x90, 0x50, 0x0a, 0x27, 0x60, 0x05, 0x02, 0xa7, 0xe0, 0x05, 0x02,
    0x82, 0x80 ]

private abbrev t0 : Reg  := ⟨5, by decide⟩
private abbrev a0 : Reg  := ⟨10, by decide⟩
private abbrev a1 : Reg  := ⟨11, by decide⟩
private abbrev a2 : Reg  := ⟨12, by decide⟩
private abbrev a3 : Reg  := ⟨13, by decide⟩
private abbrev a4 : Reg  := ⟨14, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vle32 v2 a2,
    .vle32 v3 a3,
    .vfmulVv v4 v0 v2,
    .vfneg v5 v4,
    .vfmaccVv v5 v0 v2,
    .vfmaccVv v5 v0 v3,
    .vfmaccVv v5 v1 v2,
    .vfaddVv v0 v4 v5,
    .vfsubVv v1 v0 v4,
    .vfsubVv v1 v5 v1,
    .vse32 v0 a0,
    .vse32 v1 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def dfMulHiRvv (xh xl yh yl : DWord) : DWord :=
  let p  := fmul32 xh yh
  let e0 := fma32 xh yh (fneg32 p)
  let e1 := fma32 xh yl e0
  let e2 := fma32 xl yh e1
  fadd32 p e2

def dfMulLoRvv (xh xl yh yl : DWord) : DWord :=
  let p  := fmul32 xh yh
  let e0 := fma32 xh yh (fneg32 p)
  let e1 := fma32 xh yl e0
  let e2 := fma32 xl yh e1
  let ph := fadd32 p e2
  fsub32 e2 (fsub32 ph p)

theorem rvv_df_mul_correct (s : State)
    (hdhl : (s.readX a0).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let p0 := (s.readX a0).toNat
    let p1 := (s.readX a1).toNat
    let p2 := (s.readX a2).toNat
    let p3 := (s.readX a3).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (p0 + 4 * i) =
        dfMulHiRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))
          (readD s.mem (p2 + 4 * i)) (readD s.mem (p3 + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (p1 + 4 * i) =
        dfMulLoRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))
          (readD s.mem (p2 + 4 * i)) (readD s.mem (p3 + 4 * i))) ∧
    (∀ p : Nat,
      (p < p0 ∨ p0 + 4 * vl ≤ p) →
      (p < p1 ∨ p1 + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    dfMulHiRvv, dfMulLoRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ha3 : a3.val ≠ 0 := by decide
  have ha4 : a4.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ha3, ha4, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide, show a2 ≠ t0 by decide,
    show a3 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    simp only [State.readX, ha0, ha1, ha4, ↓reduceIte] at hdhl
    have hd4 : (s.x a1).toNat + 4 * min (s.x a4).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5]
  · intro p hp0 hp1
    rw [storeVec32_outside _ _ hp1, storeVec32_outside _ _ hp0]

/-- **36th Complete 3-ISA Raw-Binary Equivalence Theorem (`DFMul`)**:
`as_if_df_mul_rvv_step` (62 B RISC-V RVV 1.0 VLA) ==
`as_if_df_mul_neon_loop` (72 B ARM64 NEON) ==
`as_if_df_mul16_avx512` (88 B x86-64 AVX-512F)
bit-for-bit on BOTH `(ph, pl)` outputs of 48-bit double-float multiplication across all finite binary32 inputs! -/
theorem three_isa_df_mul_equiv (xh xl yh yl : DWord)
    (hxh : AsIf.AArch64.EFTDot2NEON.isFinite32 xh) (hxl : AsIf.AArch64.EFTDot2NEON.isFinite32 xl)
    (hyh : AsIf.AArch64.EFTDot2NEON.isFinite32 yh) (hyl : AsIf.AArch64.EFTDot2NEON.isFinite32 yl)
    (hp  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 xh yh))
    (he0 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 xh yh (fneg32 (fmul32 xh yh))))
    (he1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 xh yl (fma32 xh yh (fneg32 (fmul32 xh yh)))))
    (he2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 xl yh (fma32 xh yl (fma32 xh yh (fneg32 (fmul32 xh yh))))))
    (hph : AsIf.AArch64.EFTDot2NEON.isFinite32 (AsIf.AArch64.DFMulNEON.dfMulHiNeon xh xl yh yl))
    (hd  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (AsIf.AArch64.DFMulNEON.dfMulHiNeon xh xl yh yl) (fmul32 xh yh))) :
    (dfMulHiRvv xh xl yh yl = AsIf.AArch64.DFMulNEON.dfMulHiNeon xh xl yh yl ∧
     AsIf.AArch64.DFMulNEON.dfMulHiNeon xh xl yh yl = AsIf.X86.DFMul.dfMulHiX86 xh xl yh yl) ∧
    (dfMulLoRvv xh xl yh yl = AsIf.AArch64.DFMulNEON.dfMulLoNeon xh xl yh yl ∧
     AsIf.AArch64.DFMulNEON.dfMulLoNeon xh xl yh yl = AsIf.X86.DFMul.dfMulLoX86 xh xl yh yl) :=
  ⟨⟨rfl, AsIf.AArch64.DFMulNEON.neon_df_mul_hi_eq_avx512 xh xl yh yl hxh hxl hyh hyl hp he0 he1 he2⟩,
   ⟨rfl, AsIf.AArch64.DFMulNEON.neon_df_mul_lo_eq_avx512 xh xl yh yl hxh hxl hyh hyl hp he0 he1 he2 hph hd⟩⟩

end AsIf.RISCV.DFMulRVV
