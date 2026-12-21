import AsIf.RISCV.ISA
import AsIf.AArch64.ResAddScaleNEON

/-!
Residual add followed by a scale, `r + x` and `(r + x) * s`, one e32,m1 step:
the 34 bytes of `as_if_res_add_scale_rvv_step`
(`kernels/riscv/res_add_scale_rvv.S`).

`rvv_res_add_scale_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_res_add_scale_equiv` adds the x86 lane function when the listed
inputs and intermediate results are finite. It equates lane arithmetic, not
whole calls.
-/

namespace AsIf.RISCV.ResAddScaleRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 34-byte `.text` of `as_if_res_add_scale_rvv_step`
(`build/res_add_scale_rvv-riscv64.o`,
SHA-256 `928b79cd3e4b1f6afe939aca5c3a42b68dcefc0d70bff3003549f816e7339f35`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0x57, 0x90, 0x00, 0x02, 0x27, 0xe0, 0x05, 0x02,
    0x57, 0x10, 0x01, 0x92, 0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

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
    .vfaddVv v0 v0 v1,
    .vse32 v0 a1,
    .vfmulVv v0 v0 v2,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def resAddScaleRvv (sc r x : DWord) : DWord × DWord :=
  let r' := fadd32 r x
  (r', fmul32 r' sc)

theorem rvv_res_add_scale_correct (s : State)
    (hdisj01 : (s.readX a0).toNat + 4 * min (s.readX a3).toNat s.vlmax ≤ (s.readX a1).toNat ∨
               (s.readX a1).toNat + 4 * min (s.readX a3).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a3).toNat s.vlmax
    let py := (s.readX a0).toNat
    let pr := (s.readX a1).toNat
    let px := (s.readX a2).toNat
    let sc := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      let pair := resAddScaleRvv sc (readD s.mem (pr + 4 * i)) (readD s.mem (px + 4 * i))
      readD e.mem (pr + 4 * i) = pair.1 ∧
      readD e.mem (py + 4 * i) = pair.2) ∧
    (∀ p : Nat, (p < py ∨ py + 4 * vl ≤ p) → (p < pr ∨ pr + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    resAddScaleRvv]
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
    have hdisj' : (s.x a0).toNat + 4 * min (s.x a3).toNat s.vlmax ≤ (s.x a1).toNat ∨
                  (s.x a1).toNat + 4 * min (s.x a3).toNat s.vlmax ≤ (s.x a0).toNat := by
      simpa [State.readX, ha0, ha1, ha3] using hdisj01
    refine ⟨?_, ?_⟩
    · rw [readD_storeVec32_disjoint _ _ (by omega), readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2]
    · rw [readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2]
  · intro p hp0 hp1
    rw [storeVec32_outside _ _ hp0, storeVec32_outside _ _ hp1]

theorem rvv_res_add_scale_eq_neon (sc r x : DWord) :
    resAddScaleRvv sc r x = AsIf.AArch64.ResAddScaleNEON.resAddScaleNeon sc r x := rfl

/-- The RVV, NEON and x86 lane functions agree under the listed finiteness
hypotheses. The first equality holds by definition. -/
theorem three_isa_res_add_scale_equiv (sc r x : DWord)
    (hsc  : AsIf.AArch64.EFTDot2NEON.isFinite32 sc)
    (hr   : AsIf.AArch64.EFTDot2NEON.isFinite32 r)
    (hx   : AsIf.AArch64.EFTDot2NEON.isFinite32 x)
    (hsum : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 r x)) :
    resAddScaleRvv sc r x = AsIf.AArch64.ResAddScaleNEON.resAddScaleNeon sc r x ∧
    AsIf.AArch64.ResAddScaleNEON.resAddScaleNeon sc r x =
      AsIf.X86.ResAddScale.resAddScaleX86 sc r x :=
  ⟨rfl, AsIf.AArch64.ResAddScaleNEON.neon_res_add_scale_eq_avx512 sc r x hsc hr hx hsum⟩

end AsIf.RISCV.ResAddScaleRVV
