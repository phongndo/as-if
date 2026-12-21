import AsIf.RISCV.ISA
import AsIf.AArch64.FlashBwdDSNEON

/-!
Score gradient `p * (dp - di)` of the softmax backward pass, one e32,m1 step:
the 30 bytes of `as_if_flash_bwd_ds_rvv_step`
(`kernels/riscv/flash_bwd_ds_rvv.S`).

`rvv_flash_bwd_ds_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_flash_bwd_ds_equiv` adds the x86 lane function when the listed
inputs and intermediate results are finite. It equates lane arithmetic, not
whole calls.
-/

namespace AsIf.RISCV.FlashBwdDSRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_flash_bwd_ds_rvv_step`
(`build/flash_bwd_ds_rvv-riscv64.o`,
SHA-256 `816eb18d37b132cf1816f20692365964e2fc7d9afae26309649bdd78497079d4`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0xd7, 0x10, 0x11, 0x0a, 0x57, 0x90, 0x00, 0x92,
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
    .vfsubVv v1 v1 v2,
    .vfmulVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def flashBwdDSRvv (di p dp : DWord) : DWord :=
  fmul32 p (fsub32 dp di)

theorem rvv_flash_bwd_ds_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a3).toNat s.vlmax
    let pds := (s.readX a0).toNat
    let pp  := (s.readX a1).toNat
    let pdp := (s.readX a2).toNat
    let di  := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pds + 4 * i) =
        flashBwdDSRvv di (readD s.mem (pp + 4 * i)) (readD s.mem (pdp + 4 * i))) ∧
    (∀ p : Nat, (p < pds ∨ pds + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    flashBwdDSRvv]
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

theorem rvv_flash_bwd_ds_eq_neon (di p dp : DWord) :
    flashBwdDSRvv di p dp = AsIf.AArch64.FlashBwdDSNEON.flashBwdDSNeon di p dp := rfl

/-- The RVV, NEON and x86 lane functions agree under the listed finiteness
hypotheses. The first equality holds by definition. -/
theorem three_isa_flash_bwd_ds_equiv (di p dp : DWord)
    (hdi   : AsIf.AArch64.EFTDot2NEON.isFinite32 di)
    (hp    : AsIf.AArch64.EFTDot2NEON.isFinite32 p)
    (hdp   : AsIf.AArch64.EFTDot2NEON.isFinite32 dp)
    (hdiff : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 dp di)) :
    flashBwdDSRvv di p dp = AsIf.AArch64.FlashBwdDSNEON.flashBwdDSNeon di p dp ∧
    AsIf.AArch64.FlashBwdDSNEON.flashBwdDSNeon di p dp =
      AsIf.X86.FlashBwdDS.flashBwdDSX86 di p dp :=
  ⟨rfl, AsIf.AArch64.FlashBwdDSNEON.neon_flash_bwd_ds_eq_avx512 di p dp hdi hp hdp hdiff⟩

end AsIf.RISCV.FlashBwdDSRVV
