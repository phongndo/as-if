import AsIf.RISCV.ISA
import AsIf.AArch64.PowerSpecNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Complex Power Spectrum**
(`AsIf.RISCV.PowerSpecRVV`, `kernels/riscv/power_spec_rvv.S`, 30 bytes,
SHA-256 `8113595e735bf71c...`) + **27th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (40 B) == ARM64 NEON (40 B) == RISC-V RVV 1.0 VLA (30 B)`**
-/

namespace AsIf.RISCV.PowerSpecRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_power_spec_rvv_step`
(`build/power_spec_rvv-riscv64.o`,
SHA-256 `8113595e735bf71c7bc205b602002b83ac89fbccb4e56a08d3f8eecffd3efbff`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x10, 0x00, 0x92, 0xd7, 0x90, 0x10, 0x92, 0x57, 0x90, 0x00, 0x02,
    0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0 : Reg  := ⟨5, by decide⟩
private abbrev a0 : Reg  := ⟨10, by decide⟩
private abbrev a1 : Reg  := ⟨11, by decide⟩
private abbrev a2 : Reg  := ⟨12, by decide⟩
private abbrev a3 : Reg  := ⟨13, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vfmulVv v0 v0 v0,
    .vfmulVv v1 v1 v1,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def powerSpecRvv (re im : DWord) : DWord :=
  fadd32 (fmul32 re re) (fmul32 im im)

theorem rvv_power_spec_correct (s : State) :
    let e := eval s ops
    let vl   := min (s.readX a3).toNat s.vlmax
    let pout := (s.readX a0).toNat
    let pre  := (s.readX a1).toNat
    let pim  := (s.readX a2).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pout + 4 * i) =
        powerSpecRvv
          (readD s.mem (pre + 4 * i))
          (readD s.mem (pim + 4 * i))) ∧
    (∀ p : Nat, (p < pout ∨ pout + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    powerSpecRvv]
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
    simp [v0, v1]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_power_spec_eq_neon (re im : DWord) :
    powerSpecRvv re im = AsIf.AArch64.PowerSpecNEON.powerSpecNeon re im := rfl

/-- **27th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_power_spec_rvv_step` (30 B RISC-V RVV 1.0 VLA) ==
`as_if_power_spec_neon_loop` (40 B ARM64 NEON) ==
`as_if_power_spec16_avx512` (40 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs, preserving exact
90-degree rotation / swap symmetry (`0x40000b52` vs FMA `0x40000b53`!)! -/
theorem three_isa_power_spec_equiv (re im : DWord)
    (hre  : AsIf.AArch64.EFTDot2NEON.isFinite32 re)
    (him  : AsIf.AArch64.EFTDot2NEON.isFinite32 im)
    (hre2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 re re))
    (him2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 im im)) :
    powerSpecRvv re im = AsIf.AArch64.PowerSpecNEON.powerSpecNeon re im ∧
    AsIf.AArch64.PowerSpecNEON.powerSpecNeon re im =
      AsIf.X86.PowerSpec.powerSpecX86 re im :=
  ⟨rfl, AsIf.AArch64.PowerSpecNEON.neon_power_spec_eq_avx512 re im hre him hre2 him2⟩

end AsIf.RISCV.PowerSpecRVV
