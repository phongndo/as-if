import AsIf.RISCV.ISA
import AsIf.AArch64.SwiGLUResNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused SwiGLU Gated-MLP Residual Epilogue**
(`AsIf.RISCV.SwiGLUResRVV`, `kernels/riscv/swiglu_res_rvv.S`, 30 bytes,
SHA-256 `139b1a1ce2d45e04...`) + **16th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (40 B) == ARM64 NEON (40 B) == RISC-V RVV 1.0 VLA (30 B)`**
-/

namespace AsIf.RISCV.SwiGLUResRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_swiglu_res_rvv_step`
(`build/swiglu_res_rvv-riscv64.o`,
SHA-256 `139b1a1ce2d45e04b87bb2f70c9136f613b0b7274d45b71fa130eed56251dce5`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x07, 0x61, 0x06, 0x02, 0xd7, 0x10, 0x11, 0x92, 0x57, 0x90, 0x00, 0x02,
    0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0 : Reg  := ⟨5, by decide⟩
private abbrev a0 : Reg  := ⟨10, by decide⟩
private abbrev a1 : Reg  := ⟨11, by decide⟩
private abbrev a2 : Reg  := ⟨12, by decide⟩
private abbrev a3 : Reg  := ⟨13, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vle32 v2 a2,
    .vfmulVv v1 v1 v2,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def swigluResLaneRvv (res gate up : DWord) : DWord :=
  fadd32 res (fmul32 gate up)

theorem rvv_swiglu_res_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a3).toNat s.vlmax
    let pr := (s.readX a0).toNat
    let pg := (s.readX a1).toNat
    let pu := (s.readX a2).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pr + 4 * i) =
        swigluResLaneRvv
          (readD s.mem (pr + 4 * i)) (readD s.mem (pg + 4 * i)) (readD s.mem (pu + 4 * i))) ∧
    (∀ p : Nat, (p < pr ∨ pr + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    swigluResLaneRvv]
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
    simp [v0, v1, v2]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_swiglu_res_eq_neon (res gate up : DWord) :
    swigluResLaneRvv res gate up =
      AsIf.AArch64.SwiGLUResNEON.swigluResLaneNeon res gate up := rfl

/-- **16th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_swiglu_res_rvv_step` (30 B RISC-V RVV 1.0 VLA) ==
`as_if_swiglu_res_neon_loop` (40 B ARM64 NEON) ==
`as_if_swiglu_res16_avx512` (40 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_swiglu_res_equiv (res gate up : DWord)
    (hr : res.toNat % 0x80000000 < 0x7f800000)
    (hg : gate.toNat % 0x80000000 < 0x7f800000)
    (hu : up.toNat % 0x80000000 < 0x7f800000)
    (hp : (fmul32 gate up).toNat % 0x80000000 < 0x7f800000) :
    swigluResLaneRvv res gate up =
      AsIf.AArch64.SwiGLUResNEON.swigluResLaneNeon res gate up ∧
    AsIf.AArch64.SwiGLUResNEON.swigluResLaneNeon res gate up =
      AsIf.X86.SwiGLURes.swigluResLaneX86 res gate up :=
  ⟨rfl, AsIf.AArch64.SwiGLUResNEON.neon_swiglu_res_eq_avx512 res gate up hr hg hu hp⟩

end AsIf.RISCV.SwiGLUResRVV
