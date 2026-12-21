import AsIf.RISCV.ISA
import AsIf.AArch64.TRSMUpdateNEON

/-!
Triangular-solve row update `y - l * x`, one e32,m1 step: the 30 bytes of
`as_if_trsm_update_rvv_step` (`kernels/riscv/trsm_update_rvv.S`).

`rvv_trsm_update_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_trsm_update_equiv` adds the x86 lane function when the listed
inputs and intermediate results are finite. It equates lane arithmetic, not
whole calls.
-/

namespace AsIf.RISCV.TRSMUpdateRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_trsm_update_rvv_step`
(`build/trsm_update_rvv-riscv64.o`,
SHA-256 `1bc4197011a964c9192c3e0c7ebd5525f719ae2ccd25eee83b9e8a96f891c41b`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0xd7, 0x90, 0x20, 0x92, 0x57, 0x90, 0x00, 0x0a,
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
    .vfmulVv v1 v2 v1,
    .vfsubVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def trsmLaneRvv (scale a b : DWord) : DWord :=
  fsub32 a (fmul32 scale b)

theorem rvv_trsm_update_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a2).toNat s.vlmax
    let pa := (s.readX a0).toNat
    let pb := (s.readX a1).toNat
    let sc := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pa + 4 * i) =
        trsmLaneRvv sc (readD s.mem (pa + 4 * i)) (readD s.mem (pb + 4 * i))) ∧
    (∀ p : Nat, (p < pa ∨ pa + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    trsmLaneRvv]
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

theorem rvv_trsm_update_eq_neon (scale a b : DWord) :
    trsmLaneRvv scale a b = AsIf.AArch64.TRSMUpdateNEON.trsmLaneNeon scale a b := rfl

/-- The RVV, NEON and x86 lane functions agree under the listed finiteness
hypotheses. The first equality holds by definition. -/
theorem three_isa_trsm_update_equiv (scale a b : DWord)
    (hs : scale.toNat % 0x80000000 < 0x7f800000)
    (ha : a.toNat % 0x80000000 < 0x7f800000)
    (hb : b.toNat % 0x80000000 < 0x7f800000)
    (hm : (fmul32 scale b).toNat % 0x80000000 < 0x7f800000) :
    trsmLaneRvv scale a b = AsIf.AArch64.TRSMUpdateNEON.trsmLaneNeon scale a b ∧
    AsIf.AArch64.TRSMUpdateNEON.trsmLaneNeon scale a b =
      AsIf.X86.TRSMUpdate.trsmLaneX86 scale a b :=
  ⟨rfl, AsIf.AArch64.TRSMUpdateNEON.neon_trsm_update_eq_avx512 scale a b hs ha hb hm⟩

end AsIf.RISCV.TRSMUpdateRVV
