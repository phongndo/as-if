import AsIf.RISCV.ISA
import AsIf.AArch64.OnlineRescaleNEON

/-!
Rescale by a power of two and add, for online softmax, one e32,m1 step: the 30
bytes of `as_if_online_rescale_rvv_step`
(`kernels/riscv/online_rescale_rvv.S`).

`rvv_online_rescale_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_online_rescale_equiv` adds the x86 lane function when the scaled
accumulator stays normal and the tile is finite. It equates lane arithmetic, not
whole calls.
-/

namespace AsIf.RISCV.OnlineRescaleRVV

open AsIf AsIf.RISCV.ISA AsIf.OnlineSoftmax

/-- Exact 30-byte `.text` of `as_if_online_rescale_rvv_step`
(`build/online_rescale_rvv-riscv64.o`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02,
    0x87, 0xe0, 0x05, 0x02, 0x57, 0x51, 0x05, 0x5e,
    0x57, 0x10, 0x01, 0x92, 0x57, 0x90, 0x00, 0x02,
    0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a2,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vfmvVf v2 fa0,
    .vfmulVv v0 v0 v2,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def rescaleLaneRvv (scale acc tile : DWord) : DWord :=
  fadd32 (fmul32 acc scale) tile

theorem rvv_online_rescale_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a2).toNat s.vlmax
    let pA := (s.readX a0).toNat
    let pT := (s.readX a1).toNat
    let scale := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl, readD e.mem (pA + 4 * i) =
      rescaleLaneRvv scale (readD s.mem (pA + 4 * i)) (readD s.mem (pT + 4 * i))) ∧
    (∀ p : Nat, (p < pA ∨ pA + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    rescaleLaneRvv]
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
    simp [v0, v1, v2]
  · intro p hp
    exact storeVec32_outside _ _ hp

theorem rvv_online_rescale_eq_neon (scale acc tile : DWord) :
    rescaleLaneRvv scale acc tile = AsIf.AArch64.OnlineRescaleNEON.rescaleLaneNeon scale acc tile :=
  rfl

/-- The RVV, NEON and x86 lane functions agree while the scaled accumulator
stays normal and the tile is finite. The first equality holds by definition. -/
theorem three_isa_online_rescale_equiv (acc tile : DWord) {s : Nat} (hs : s ≤ 126)
    (ha_norm : Format.binary32.n + s * Format.binary32.n ≤ acc.toNat % Format.binary32.sign)
    (ha_fin : acc.toNat % Format.binary32.sign < Format.binary32.inf)
    (ht_fin : AsIf.AArch64.EFTDot2NEON.isFinite32 tile) :
    let sc := AsIf.AArch64.OnlineRescaleNEON.pow2Neg32 s
    rescaleLaneRvv sc acc tile = AsIf.AArch64.OnlineRescaleNEON.rescaleLaneNeon sc acc tile ∧
    AsIf.AArch64.OnlineRescaleNEON.rescaleLaneNeon sc acc tile =
      AsIf.X86.ISA.FloatOps.add32 (BitVec.ofNat 32 (scaleDown .binary32 acc.toNat s)) tile :=
  ⟨rfl, AsIf.AArch64.OnlineRescaleNEON.neon_online_rescale_eq_avx512 acc tile hs ha_norm ha_fin ht_fin⟩

end AsIf.RISCV.OnlineRescaleRVV
