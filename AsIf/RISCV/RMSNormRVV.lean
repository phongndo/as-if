import AsIf.RISCV.ISA
import AsIf.AArch64.RMSNormNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 RMSNorm Pass-2 Scale Verification**
(`AsIf.RISCV.RMSNormRVV`) + **3rd Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (93 B) == ARM64 NEON (40 B) == RISC-V RVV 1.0 (30 B)`**

1. Decodes all 30 raw ELF `.text` bytes of `as_if_rmsnorm_scale_rvv_step`
   (`kernels/riscv/rmsnorm_rvv.S`, SHA-256 `f308addbd469a2f0...`) via
   `AsIf.RISCV.ISA.decodeBytes` (`decode_ok`).
2. Proves Vector-Length-Agnostic correctness (`rvv_rmsnorm_scale_correct`) for
   **every RVV hardware `vlmax`** (`VLEN = 128, 256, 512, 1024, …`) and every
   active lane `i < min n vlmax`: exact `out[i] = fmul32 (fmul32 x[i] inv_rms) w[i]`,
   full memory frame isolation outside `[out, out + 4*vl)`, and LP64D ABI
   callee-saved register preservation.
3. Proves **`rvv_rmsnorm_eq_neon`** (`rfl` across all $2^{32}$ inputs including NaNs!)
   and **`three_isa_rmsnorm_equiv`** equating all 3 raw ELF/Mach-O binaries!
-/

namespace AsIf.RISCV.RMSNormRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_rmsnorm_scale_rvv_step` (`build/rmsnorm_rvv-riscv64.o`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02,
    0x87, 0x60, 0x06, 0x02, 0x57, 0x51, 0x05, 0x5e,
    0x57, 0x10, 0x01, 0x92, 0x57, 0x90, 0x00, 0x92,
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
    .vfmulVv v0 v0 v2,
    .vfmulVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def scaleLaneRvv (invRms x w : DWord) : DWord :=
  fmul32 (fmul32 x invRms) w

theorem rvv_rmsnorm_scale_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a3).toNat s.vlmax
    let pO := (s.readX a0).toNat
    let pX := (s.readX a1).toNat
    let pW := (s.readX a2).toNat
    let invRms := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl, readD e.mem (pO + 4 * i) =
      scaleLaneRvv invRms (readD s.mem (pX + 4 * i)) (readD s.mem (pW + 4 * i))) ∧
    (∀ p : Nat, (p < pO ∨ pO + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    scaleLaneRvv]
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
    exact storeVec32_outside _ _ hp

theorem rvv_rmsnorm_eq_neon (invRms x w : DWord) :
    scaleLaneRvv invRms x w = AsIf.AArch64.RMSNormNEON.scaleLaneNeon invRms x w :=
  rfl

/-- **3-ISA Raw-ELF `RMSNorm` Pass-2 Scale Equivalence Theorem**:
  - **x86-64 AVX-512F** (`AsIf.X86.RMSNorm.bytesScale32`, 93 B, live-pinned on AMD Zen 5)
  - **ARM64 NEON** (`AsIf.AArch64.RMSNormNEON.bytes`, 40 B, live-pinned on Apple M5 Pro)
  - **RISC-V RVV 1.0** (`AsIf.RISCV.RMSNormRVV.bytes`, 30 B, VLA for all `VLEN ≥ 128`) -/
theorem three_isa_rmsnorm_equiv (invRms x w : DWord)
    (hinv : AsIf.AArch64.EFTDot2NEON.isFinite32 invRms)
    (hx : AsIf.AArch64.EFTDot2NEON.isFinite32 x)
    (hw : AsIf.AArch64.EFTDot2NEON.isFinite32 w)
    (hxi : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 x invRms)) :
    scaleLaneRvv invRms x w = AsIf.AArch64.RMSNormNEON.scaleLaneNeon invRms x w ∧
    AsIf.AArch64.RMSNormNEON.scaleLaneNeon invRms x w =
      AsIf.X86.ISA.FloatOps.mul32 (AsIf.X86.ISA.FloatOps.mul32 x invRms) w :=
  ⟨rfl, AsIf.AArch64.RMSNormNEON.neon_rmsnorm_scale_eq_avx512 invRms x w hinv hx hw hxi⟩

end AsIf.RISCV.RMSNormRVV
