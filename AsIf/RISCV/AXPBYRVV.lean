import AsIf.RISCV.ISA
import AsIf.AArch64.AXPBYNEON

/-!
Linear combination `alpha * x + beta * y`, one e32,m1 step: the 38 bytes of
`as_if_axpby_rvv_step` (`kernels/riscv/axpby_rvv.S`).

`rvv_axpby_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_axpby_equiv` adds the x86 lane function when the listed inputs and
intermediate results are finite. It equates lane arithmetic, not whole calls.
-/

namespace AsIf.RISCV.AXPBYRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 38-byte `.text` of `as_if_axpby_rvv_step`
(`build/axpby_rvv-riscv64.o`,
SHA-256 `6b854b8cb559a3bc4e097d1c220adbe690e3fbb5b81eadcd482cd72adf79dd14`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x57, 0x51, 0x05, 0x5e, 0xd7, 0xd1, 0x05, 0x5e,
    0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02, 0x57, 0x10, 0x20, 0x92,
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
    .vfmvVf v2 fa0,
    .vfmvVf v3 fa1,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vfmulVv v0 v2 v0,
    .vfmulVv v1 v3 v1,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def axpbyRvv (alpha beta x y : DWord) : DWord :=
  fadd32 (fmul32 alpha x) (fmul32 beta y)

theorem rvv_axpby_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a3).toNat s.vlmax
    let pd := (s.readX a0).toNat
    let px := (s.readX a1).toNat
    let py := (s.readX a2).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pd + 4 * i) =
        axpbyRvv (s.f fa0) (s.f fa1)
          (readD s.mem (px + 4 * i))
          (readD s.mem (py + 4 * i))) ∧
    (∀ p : Nat, (p < pd ∨ pd + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    axpbyRvv]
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

/-- The RVV, NEON and x86 lane functions agree under the listed finiteness
hypotheses. The first equality holds by definition. -/
theorem three_isa_axpby_equiv (alpha beta x y : DWord)
    (ha : AsIf.AArch64.EFTDot2NEON.isFinite32 alpha)
    (hb : AsIf.AArch64.EFTDot2NEON.isFinite32 beta)
    (hx : AsIf.AArch64.EFTDot2NEON.isFinite32 x)
    (hy : AsIf.AArch64.EFTDot2NEON.isFinite32 y)
    (h1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 alpha x))
    (h2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 beta y)) :
    axpbyRvv alpha beta x y = AsIf.AArch64.AXPBYNEON.axpbyNeon alpha beta x y ∧
    AsIf.AArch64.AXPBYNEON.axpbyNeon alpha beta x y =
      AsIf.X86.AXPBY.axpbyX86 alpha beta x y :=
  ⟨rfl, AsIf.AArch64.AXPBYNEON.neon_axpby_eq_avx512 alpha beta x y ha hb hx hy h1 h2⟩

end AsIf.RISCV.AXPBYRVV
