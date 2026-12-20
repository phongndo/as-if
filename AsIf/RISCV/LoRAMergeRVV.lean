import AsIf.RISCV.ISA
import AsIf.AArch64.LoRAMergeNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Deterministic LoRA Low-Rank Adapter
Residual Merge** (`AsIf.RISCV.LoRAMergeRVV`, `kernels/riscv/lora_merge_rvv.S`, 30 bytes,
SHA-256 `45a0bf4f57c78b16...`) + **18th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (40 B) == ARM64 NEON (40 B) == RISC-V RVV 1.0 VLA (30 B)`**
-/

namespace AsIf.RISCV.LoRAMergeRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_lora_merge_rvv_step`
(`build/lora_merge_rvv-riscv64.o`,
SHA-256 `45a0bf4f57c78b165e0952dbb243d4fab8ee0a35a2962b117ca3f0e4b88275fe`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0xd7, 0x90, 0x20, 0x92, 0x57, 0x90, 0x00, 0x02,
    0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vfmvVf v2 fa0,
    .vfmulVv v1 v2 v1,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def loraMergeLaneRvv (alpha base delta : DWord) : DWord :=
  fadd32 base (fmul32 alpha delta)

theorem rvv_lora_merge_correct (s : State) :
    let e := eval s ops
    let vl    := min (s.readX a3).toNat s.vlmax
    let pdst  := (s.readX a0).toNat
    let pbase := (s.readX a1).toNat
    let pdel  := (s.readX a2).toNat
    let alpha := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdst + 4 * i) =
        loraMergeLaneRvv alpha (readD s.mem (pbase + 4 * i)) (readD s.mem (pdel + 4 * i))) ∧
    (∀ p : Nat, (p < pdst ∨ pdst + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    loraMergeLaneRvv]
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

theorem rvv_lora_merge_eq_neon (alpha base delta : DWord) :
    loraMergeLaneRvv alpha base delta =
      AsIf.AArch64.LoRAMergeNEON.loraMergeLaneNeon alpha base delta := rfl

/-- **18th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_lora_merge_rvv_step` (30 B RISC-V RVV 1.0 VLA) ==
`as_if_lora_merge_neon_loop` (40 B ARM64 NEON) ==
`as_if_lora_merge16_avx512` (40 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_lora_merge_equiv (alpha base delta : DWord)
    (ha : alpha.toNat % 0x80000000 < 0x7f800000)
    (hb : base.toNat % 0x80000000 < 0x7f800000)
    (hd : delta.toNat % 0x80000000 < 0x7f800000)
    (hp : (fmul32 alpha delta).toNat % 0x80000000 < 0x7f800000) :
    loraMergeLaneRvv alpha base delta =
      AsIf.AArch64.LoRAMergeNEON.loraMergeLaneNeon alpha base delta ∧
    AsIf.AArch64.LoRAMergeNEON.loraMergeLaneNeon alpha base delta =
      AsIf.X86.LoRAMerge.loraMergeLaneX86 alpha base delta :=
  ⟨rfl, AsIf.AArch64.LoRAMergeNEON.neon_lora_merge_eq_avx512 alpha base delta ha hb hd hp⟩

end AsIf.RISCV.LoRAMergeRVV
