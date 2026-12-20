import AsIf.RISCV.ISA
import AsIf.AArch64.MoETop2MergeNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Deterministic Top-2 Mixture-of-Experts
Weighted Dispatch Merge** (`AsIf.RISCV.MoETop2MergeRVV`,
`kernels/riscv/moe_top2_merge_rvv.S`, 38 bytes, SHA-256 `86f9021e6e081fa1...`) +
**17th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (52 B) == ARM64 NEON (48 B) == RISC-V RVV 1.0 VLA (38 B)`**
-/

namespace AsIf.RISCV.MoETop2MergeRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 38-byte `.text` of `as_if_moe_top2_merge_rvv_step`
(`build/moe_top2_merge_rvv-riscv64.o`,
SHA-256 `86f9021e6e081fa1d5fd4e680607f53057808bc1122d5097e3ad67fab77e53ff`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0xd7, 0xd1, 0x05, 0x5e, 0x57, 0x10, 0x20, 0x92,
    0xd7, 0x90, 0x30, 0x92, 0x57, 0x90, 0x00, 0x02, 0x27, 0x60, 0x05, 0x02,
    0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vfmvVf v2 fa0,
    .vfmvVf v3 fa1,
    .vfmulVv v0 v2 v0,
    .vfmulVv v1 v3 v1,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def moeTop2LaneRvv (w0 w1 e0 e1 : DWord) : DWord :=
  fadd32 (fmul32 w0 e0) (fmul32 w1 e1)

theorem rvv_moe_top2_merge_correct (s : State) :
    let e := eval s ops
    let vl   := min (s.readX a3).toNat s.vlmax
    let pdst := (s.readX a0).toNat
    let pe0  := (s.readX a1).toNat
    let pe1  := (s.readX a2).toNat
    let w0   := s.f fa0
    let w1   := s.f fa1
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdst + 4 * i) =
        moeTop2LaneRvv w0 w1 (readD s.mem (pe0 + 4 * i)) (readD s.mem (pe1 + 4 * i))) ∧
    (∀ p : Nat, (p < pdst ∨ pdst + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    moeTop2LaneRvv]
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
    simp [v0, v1, v2, v3]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_moe_top2_merge_eq_neon (w0 w1 e0 e1 : DWord) :
    moeTop2LaneRvv w0 w1 e0 e1 =
      AsIf.AArch64.MoETop2MergeNEON.moeTop2LaneNeon w0 w1 e0 e1 := rfl

/-- **17th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_moe_top2_merge_rvv_step` (38 B RISC-V RVV 1.0 VLA) ==
`as_if_moe_top2_merge_neon_loop` (48 B ARM64 NEON) ==
`as_if_moe_top2_merge16_avx512` (52 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_moe_top2_merge_equiv (w0 w1 e0 e1 : DWord)
    (hw0 : w0.toNat % 0x80000000 < 0x7f800000)
    (hw1 : w1.toNat % 0x80000000 < 0x7f800000)
    (he0 : e0.toNat % 0x80000000 < 0x7f800000)
    (he1 : e1.toNat % 0x80000000 < 0x7f800000)
    (hp0 : (fmul32 w0 e0).toNat % 0x80000000 < 0x7f800000)
    (hp1 : (fmul32 w1 e1).toNat % 0x80000000 < 0x7f800000) :
    moeTop2LaneRvv w0 w1 e0 e1 =
      AsIf.AArch64.MoETop2MergeNEON.moeTop2LaneNeon w0 w1 e0 e1 ∧
    AsIf.AArch64.MoETop2MergeNEON.moeTop2LaneNeon w0 w1 e0 e1 =
      AsIf.X86.MoETop2Merge.moeTop2LaneX86 w0 w1 e0 e1 :=
  ⟨rfl, AsIf.AArch64.MoETop2MergeNEON.neon_moe_top2_merge_eq_avx512
          w0 w1 e0 e1 hw0 hw1 he0 he1 hp0 hp1⟩

end AsIf.RISCV.MoETop2MergeRVV
