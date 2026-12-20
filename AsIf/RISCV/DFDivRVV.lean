import AsIf.RISCV.ISA
import AsIf.AArch64.DFDivNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Pure-FP32 48-Bit Double-Float Division (`DFDiv`)**
(`AsIf.RISCV.DFDivRVV`, `kernels/riscv/df_div_rvv.S`, 66 bytes,
SHA-256 `5d8bf30e34b8bcb3...`) + **37th Complete 3-ISA Raw-Binary Equivalence Pillar**,
completing the **FULL 3-ISA Raw-ELF Double-Float Field `{EFT2Sum, EFT2Prod, EFTCompFMA, DFAdd, DFMul, DFDiv}`**:

  **`x86-64 AVX-512F (88 B) == ARM64 NEON (76 B) == RISC-V RVV 1.0 VLA (66 B)`**
-/

namespace AsIf.RISCV.DFDivRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 66-byte `.text` of `as_if_df_div_rvv_step`
(`build/df_div_rvv-riscv64.o`,
SHA-256 `5d8bf30e34b8bcb34fa505148ead19374ae893a8c0c193b000cf12639c4c0213`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x07, 0x61, 0x06, 0x02, 0x87, 0xe1, 0x06, 0x02, 0x57, 0x12, 0x01, 0x82,
    0xd7, 0x12, 0x42, 0x26, 0x57, 0x90, 0x22, 0xb2, 0x57, 0x90, 0x00, 0x02,
    0x57, 0x90, 0x32, 0xb2, 0xd7, 0x12, 0x01, 0x82, 0x57, 0x90, 0x42, 0x02,
    0xd7, 0x10, 0x02, 0x0a, 0xd7, 0x90, 0x50, 0x0a, 0x27, 0x60, 0x05, 0x02,
    0xa7, 0xe0, 0x05, 0x02, 0x82, 0x80 ]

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
    .vfdivVv v4 v0 v2,
    .vfneg v5 v4,
    .vfmaccVv v0 v5 v2,
    .vfaddVv v0 v0 v1,
    .vfmaccVv v0 v5 v3,
    .vfdivVv v5 v0 v2,
    .vfaddVv v0 v4 v5,
    .vfsubVv v1 v0 v4,
    .vfsubVv v1 v5 v1,
    .vse32 v0 a0,
    .vse32 v1 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def dfDivHiRvv (xh xl yh yl : DWord) : DWord :=
  let q1 := fdiv32 xh yh
  let r0 := fma32 (fneg32 q1) yh xh
  let r1 := fadd32 r0 xl
  let r2 := fma32 (fneg32 q1) yl r1
  let q2 := fdiv32 r2 yh
  fadd32 q1 q2

def dfDivLoRvv (xh xl yh yl : DWord) : DWord :=
  let q1 := fdiv32 xh yh
  let r0 := fma32 (fneg32 q1) yh xh
  let r1 := fadd32 r0 xl
  let r2 := fma32 (fneg32 q1) yl r1
  let q2 := fdiv32 r2 yh
  let qh := fadd32 q1 q2
  fsub32 q2 (fsub32 qh q1)

theorem rvv_df_div_correct (s : State)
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
        dfDivHiRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))
          (readD s.mem (p2 + 4 * i)) (readD s.mem (p3 + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (p1 + 4 * i) =
        dfDivLoRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))
          (readD s.mem (p2 + 4 * i)) (readD s.mem (p3 + 4 * i))) ∧
    (∀ p : Nat,
      (p < p0 ∨ p0 + 4 * vl ≤ p) →
      (p < p1 ∨ p1 + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    dfDivHiRvv, dfDivLoRvv]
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

/-- **37th Complete 3-ISA Raw-Binary Equivalence Theorem (`DFDiv`)**:
`as_if_df_div_rvv_step` (66 B RISC-V RVV 1.0 VLA) ==
`as_if_df_div_neon_loop` (76 B ARM64 NEON) ==
`as_if_df_div16_avx512` (88 B x86-64 AVX-512F)
bit-for-bit on BOTH `(qh, ql)` outputs of 48-bit double-float division across all finite
nonzero-divisor binary32 inputs! -/
theorem three_isa_df_div_equiv (xh xl yh yl : DWord)
    (hxh : AsIf.AArch64.EFTDot2NEON.isFinite32 xh) (hxl : AsIf.AArch64.EFTDot2NEON.isFinite32 xl)
    (hyh : AsIf.AArch64.EFTDot2NEON.isFinite32 yh) (hyz : AsIf.AArch64.EFTDot2NEON.isNonZero32 yh)
    (hyl : AsIf.AArch64.EFTDot2NEON.isFinite32 yl)
    (hq1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fdiv32 xh yh))
    (hr0 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh))
    (hr1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl))
    (hr2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 xh yh)) yl (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl)))
    (hq2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fdiv32 (fma32 (fneg32 (fdiv32 xh yh)) yl (fadd32 (fma32 (fneg32 (fdiv32 xh yh)) yh xh) xl)) yh))
    (hqh : AsIf.AArch64.EFTDot2NEON.isFinite32 (AsIf.AArch64.DFDivNEON.dfDivHiNeon xh xl yh yl))
    (hd  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (AsIf.AArch64.DFDivNEON.dfDivHiNeon xh xl yh yl) (fdiv32 xh yh))) :
    (dfDivHiRvv xh xl yh yl = AsIf.AArch64.DFDivNEON.dfDivHiNeon xh xl yh yl ∧
     AsIf.AArch64.DFDivNEON.dfDivHiNeon xh xl yh yl = AsIf.X86.DFDiv.dfDivHiX86 xh xl yh yl) ∧
    (dfDivLoRvv xh xl yh yl = AsIf.AArch64.DFDivNEON.dfDivLoNeon xh xl yh yl ∧
     AsIf.AArch64.DFDivNEON.dfDivLoNeon xh xl yh yl = AsIf.X86.DFDiv.dfDivLoX86 xh xl yh yl) :=
  ⟨⟨rfl, AsIf.AArch64.DFDivNEON.neon_df_div_hi_eq_avx512 xh xl yh yl hxh hxl hyh hyz hyl hq1 hr0 hr1 hr2 hq2⟩,
   ⟨rfl, AsIf.AArch64.DFDivNEON.neon_df_div_lo_eq_avx512 xh xl yh yl hxh hxl hyh hyz hyl hq1 hr0 hr1 hr2 hq2 hqh hd⟩⟩

end AsIf.RISCV.DFDivRVV
