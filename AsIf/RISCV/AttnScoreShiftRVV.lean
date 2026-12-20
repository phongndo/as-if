import AsIf.RISCV.ISA
import AsIf.AArch64.AttnScoreShiftNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused FlashAttention / Softmax Score-Scale +
Shift-Max Update** (`AsIf.RISCV.AttnScoreShiftRVV`, `kernels/riscv/attn_score_shift_rvv.S`,
30 bytes, SHA-256 `cf9a92c791f32cb5...`) + **14th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (40 B) == ARM64 NEON (40 B) == RISC-V RVV 1.0 VLA (30 B)`**
-/

namespace AsIf.RISCV.AttnScoreShiftRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_attn_score_shift_rvv_step`
(`build/attn_score_shift-riscv64.o`,
SHA-256 `cf9a92c791f32cb5253201dce9438235fd8e1e7ef8140d3ce54b56168712ed46`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x57, 0x51, 0x05, 0x5e,
    0xd7, 0xd1, 0x05, 0x5e, 0x57, 0x10, 0x20, 0x92, 0x57, 0x90, 0x01, 0x0a,
    0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a2,
    .vle32 v0 a1,
    .vfmvVf v2 fa0,
    .vfmvVf v3 fa1,
    .vfmulVv v0 v2 v0,
    .vfsubVv v0 v0 v3,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def attnScoreLaneRvv (invSqrtD rowMax qk : DWord) : DWord :=
  fsub32 (fmul32 invSqrtD qk) rowMax

theorem rvv_attn_score_shift_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a2).toNat s.vlmax
    let pdst := (s.readX a0).toNat
    let pqk  := (s.readX a1).toNat
    let invSqrtD := s.f fa0
    let rowMax   := s.f fa1
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdst + 4 * i) = attnScoreLaneRvv invSqrtD rowMax (readD s.mem (pqk + 4 * i))) ∧
    (∀ p : Nat, (p < pdst ∨ pdst + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    attnScoreLaneRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v2, v3]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_attn_score_shift_eq_neon (invSqrtD rowMax qk : DWord) :
    attnScoreLaneRvv invSqrtD rowMax qk =
      AsIf.AArch64.AttnScoreShiftNEON.attnScoreLaneNeon invSqrtD rowMax qk := rfl

/-- **14th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_attn_score_shift_rvv_step` (30 B RISC-V RVV 1.0 VLA) ==
`as_if_attn_score_shift_neon_loop` (40 B ARM64 NEON) ==
`as_if_attn_score_shift16_avx512` (40 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_attn_score_shift_equiv (invSqrtD rowMax qk : DWord)
    (hs  : invSqrtD.toNat % 0x80000000 < 0x7f800000)
    (hm  : rowMax.toNat % 0x80000000 < 0x7f800000)
    (hqk : qk.toNat % 0x80000000 < 0x7f800000)
    (hp  : (fmul32 invSqrtD qk).toNat % 0x80000000 < 0x7f800000) :
    attnScoreLaneRvv invSqrtD rowMax qk =
      AsIf.AArch64.AttnScoreShiftNEON.attnScoreLaneNeon invSqrtD rowMax qk ∧
    AsIf.AArch64.AttnScoreShiftNEON.attnScoreLaneNeon invSqrtD rowMax qk =
      AsIf.X86.AttnScoreShift.attnScoreLaneX86 invSqrtD rowMax qk :=
  ⟨rfl, AsIf.AArch64.AttnScoreShiftNEON.neon_attn_score_shift_eq_avx512 invSqrtD rowMax qk hs hm hqk hp⟩

end AsIf.RISCV.AttnScoreShiftRVV
