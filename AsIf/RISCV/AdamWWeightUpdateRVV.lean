import AsIf.RISCV.ISA
import AsIf.AArch64.AdamWWeightUpdateNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Deterministic AdamW Pass-2 Decoupled
Weight-Decay + Parameter Update** (`AsIf.RISCV.AdamWWeightUpdateRVV`,
`kernels/riscv/adamw_weight_update_rvv.S`, 38 bytes, SHA-256 `6fd216f5798142da...`) +
**15th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (52 B) == ARM64 NEON (48 B) == RISC-V RVV 1.0 VLA (38 B)`**

Together with `AdamWMoments` (Pillar #13), ALL of AdamW (Pass-1 EMA moments + Pass-2
decoupled weight-decay parameter update) is now formally proved bit-identical across
x86-64 AVX-512F, ARM64 NEON, and RISC-V RVV 1.0 VLA directly from raw ELF bytes!
-/

namespace AsIf.RISCV.AdamWWeightUpdateRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 38-byte `.text` of `as_if_adamw_weight_update_rvv_step`
(`build/adamw_weight_update-riscv64.o`,
SHA-256 `6fd216f5798142dae0a1351b0ee590eba9eb56e611a9f65c7cf60c77a78e11d8`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0xd7, 0xd1, 0x05, 0x5e, 0x57, 0x10, 0x20, 0x92,
    0xd7, 0x90, 0x30, 0x92, 0x57, 0x90, 0x00, 0x0a, 0x27, 0x60, 0x05, 0x02,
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
    .vfsubVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def adamwUpdateLaneRvv (wdScale lrHat w step : DWord) : DWord :=
  fsub32 (fmul32 wdScale w) (fmul32 lrHat step)

theorem rvv_adamw_weight_update_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a2).toNat s.vlmax
    let pw  := (s.readX a0).toNat
    let pst := (s.readX a1).toNat
    let wdScale := s.f fa0
    let lrHat   := s.f fa1
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pw + 4 * i) =
        adamwUpdateLaneRvv wdScale lrHat (readD s.mem (pw + 4 * i)) (readD s.mem (pst + 4 * i))) ∧
    (∀ p : Nat, (p < pw ∨ pw + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    adamwUpdateLaneRvv]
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

theorem rvv_adamw_weight_update_eq_neon (wdScale lrHat w step : DWord) :
    adamwUpdateLaneRvv wdScale lrHat w step =
      AsIf.AArch64.AdamWWeightUpdateNEON.adamwUpdateLaneNeon wdScale lrHat w step := rfl

/-- **15th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_adamw_weight_update_rvv_step` (38 B RISC-V RVV 1.0 VLA) ==
`as_if_adamw_weight_update_neon_loop` (48 B ARM64 NEON) ==
`as_if_adamw_weight_update16_avx512` (52 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_adamw_weight_update_equiv (wdScale lrHat w step : DWord)
    (hwd : wdScale.toNat % 0x80000000 < 0x7f800000)
    (hlr : lrHat.toNat % 0x80000000 < 0x7f800000)
    (hw  : w.toNat % 0x80000000 < 0x7f800000)
    (hst : step.toNat % 0x80000000 < 0x7f800000)
    (hp0 : (fmul32 wdScale w).toNat % 0x80000000 < 0x7f800000)
    (hp1 : (fmul32 lrHat step).toNat % 0x80000000 < 0x7f800000) :
    adamwUpdateLaneRvv wdScale lrHat w step =
      AsIf.AArch64.AdamWWeightUpdateNEON.adamwUpdateLaneNeon wdScale lrHat w step ∧
    AsIf.AArch64.AdamWWeightUpdateNEON.adamwUpdateLaneNeon wdScale lrHat w step =
      AsIf.X86.AdamWWeightUpdate.adamwUpdateLaneX86 wdScale lrHat w step :=
  ⟨rfl, AsIf.AArch64.AdamWWeightUpdateNEON.neon_adamw_weight_update_eq_avx512
          wdScale lrHat w step hwd hlr hw hst hp0 hp1⟩

end AsIf.RISCV.AdamWWeightUpdateRVV
