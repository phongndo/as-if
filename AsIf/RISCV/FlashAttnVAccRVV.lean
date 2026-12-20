import AsIf.RISCV.ISA
import AsIf.AArch64.FlashAttnVAccNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Deterministic FlashAttention-2 Online
Value-Accumulate Step** (`AsIf.RISCV.FlashAttnVAccRVV`,
`kernels/riscv/flash_attn_vacc_rvv.S`, 38 bytes, SHA-256 `6768e6ea9cab6771...`) +
**19th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (52 B) == ARM64 NEON (48 B) == RISC-V RVV 1.0 VLA (38 B)`**

Completing the ENTIRE FlashAttention-2 streaming inner loop (together with `AttnScoreShift`
Pillar #14 and `OnlineRescale` Pillar #5) across all 3 ISAs directly from raw ELF bytes!
-/

namespace AsIf.RISCV.FlashAttnVAccRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 38-byte `.text` of `as_if_flash_attn_vacc_rvv_step`
(`build/flash_attn_vacc_rvv-riscv64.o`,
SHA-256 `6768e6ea9cab6771c96a3ebfa8b503171511cd88f5a7e9fd4dc86d09f57267b2`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0xd7, 0xd1, 0x05, 0x5e, 0x57, 0x10, 0x20, 0x92,
    0xd7, 0x90, 0x30, 0x92, 0x57, 0x90, 0x00, 0x02, 0x27, 0x60, 0x05, 0x02,
    0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a2,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vfmvVf v2 fa0,
    .vfmvVf v3 fa1,
    .vfmulVv v0 v2 v0,
    .vfmulVv v1 v3 v1,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def flashAttnVAccLaneRvv (alpha prob acc v : DWord) : DWord :=
  fadd32 (fmul32 alpha acc) (fmul32 prob v)

theorem rvv_flash_attn_vacc_correct (s : State) :
    let e := eval s ops
    let vl    := min (s.readX a2).toNat s.vlmax
    let pacc  := (s.readX a0).toNat
    let pv    := (s.readX a1).toNat
    let alpha := s.f fa0
    let prob  := s.f fa1
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pacc + 4 * i) =
        flashAttnVAccLaneRvv alpha prob (readD s.mem (pacc + 4 * i)) (readD s.mem (pv + 4 * i))) ∧
    (∀ p : Nat, (p < pacc ∨ pacc + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    flashAttnVAccLaneRvv]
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
    simp [v0, v1, v2, v3]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_flash_attn_vacc_eq_neon (alpha prob acc v : DWord) :
    flashAttnVAccLaneRvv alpha prob acc v =
      AsIf.AArch64.FlashAttnVAccNEON.flashAttnVAccLaneNeon alpha prob acc v := rfl

/-- **19th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_flash_attn_vacc_rvv_step` (38 B RISC-V RVV 1.0 VLA) ==
`as_if_flash_attn_vacc_neon_loop` (48 B ARM64 NEON) ==
`as_if_flash_attn_vacc16_avx512` (52 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_flash_attn_vacc_equiv (alpha prob acc v : DWord)
    (hal : alpha.toNat % 0x80000000 < 0x7f800000)
    (hpr : prob.toNat % 0x80000000 < 0x7f800000)
    (hac : acc.toNat % 0x80000000 < 0x7f800000)
    (hv  : v.toNat % 0x80000000 < 0x7f800000)
    (hp0 : (fmul32 alpha acc).toNat % 0x80000000 < 0x7f800000)
    (hp1 : (fmul32 prob v).toNat % 0x80000000 < 0x7f800000) :
    flashAttnVAccLaneRvv alpha prob acc v =
      AsIf.AArch64.FlashAttnVAccNEON.flashAttnVAccLaneNeon alpha prob acc v ∧
    AsIf.AArch64.FlashAttnVAccNEON.flashAttnVAccLaneNeon alpha prob acc v =
      AsIf.X86.FlashAttnVAcc.flashAttnVAccLaneX86 alpha prob acc v :=
  ⟨rfl, AsIf.AArch64.FlashAttnVAccNEON.neon_flash_attn_vacc_eq_avx512
          alpha prob acc v hal hpr hac hv hp0 hp1⟩

end AsIf.RISCV.FlashAttnVAccRVV
