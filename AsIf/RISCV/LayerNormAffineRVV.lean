import AsIf.RISCV.ISA
import AsIf.AArch64.LayerNormAffineNEON

/-!
LayerNorm affine pass `((x - mu) * inv_std) * gamma + beta`, one e32,m1 step:
the 46 bytes of `as_if_ln_affine_rvv_step`
(`kernels/riscv/layernorm_affine_rvv.S`).

`rvv_ln_affine_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_ln_affine_equiv` adds the x86 lane function when the listed inputs
and intermediate results are finite. It equates lane arithmetic, not whole
calls.
-/

namespace AsIf.RISCV.LayerNormAffineRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 46-byte `.text` of `as_if_ln_affine_rvv_step`
(`build/layernorm_affine_rvv-riscv64.o`,
SHA-256 `3c40f36f261ad3fee00a5b7b6337281bdee9b490bdc23cfd3ed05d558ecb1eb5`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x07, 0xe1, 0x06, 0x02, 0xd7, 0x51, 0x05, 0x5e, 0x57, 0xd2, 0x05, 0x5e,
    0x57, 0x90, 0x01, 0x0a, 0x57, 0x10, 0x02, 0x92, 0x57, 0x90, 0x00, 0x92,
    0x57, 0x10, 0x01, 0x02, 0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev a4  : Reg  := ⟨14, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vle32 v2 a3,
    .vfmvVf v3 fa0,
    .vfmvVf v4 fa1,
    .vfsubVv v0 v0 v3,
    .vfmulVv v0 v0 v4,
    .vfmulVv v0 v0 v1,
    .vfaddVv v0 v0 v2,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

/-- Lane function of the RVV leaf. Every operation is rounded separately. -/
def lnAffineLaneRvv (mu invStd x g b : DWord) : DWord :=
  fadd32 (fmul32 (fmul32 (fsub32 x mu) invStd) g) b

theorem rvv_ln_affine_correct (s : State) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let po := (s.readX a0).toNat
    let px := (s.readX a1).toNat
    let pg := (s.readX a2).toNat
    let pb := (s.readX a3).toNat
    let mu := s.f fa0
    let invStd := s.f fa1
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (po + 4 * i) =
        lnAffineLaneRvv mu invStd
          (readD s.mem (px + 4 * i))
          (readD s.mem (pg + 4 * i))
          (readD s.mem (pb + 4 * i))) ∧
    (∀ p : Nat, (p < po ∨ po + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    lnAffineLaneRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ha3 : a3.val ≠ 0 := by decide
  have ha4 : a4.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ha3, ha4, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide, show a2 ≠ t0 by decide, show a3 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4]
  · intro p hp
    exact storeVec32_outside _ _ hp

theorem rvv_ln_affine_eq_neon (mu invStd x g b : DWord) :
    lnAffineLaneRvv mu invStd x g b =
      AsIf.AArch64.LayerNormAffineNEON.lnAffineLaneNeon mu invStd x g b := rfl

/-- The RVV, NEON and x86 lane functions agree under the listed finiteness
hypotheses. The first equality holds by definition. -/
theorem three_isa_ln_affine_equiv (mu invStd x g b : DWord)
    (hmu : mu.toNat % 0x80000000 < 0x7f800000)
    (hinv : invStd.toNat % 0x80000000 < 0x7f800000)
    (hx : x.toNat % 0x80000000 < 0x7f800000)
    (hg : g.toNat % 0x80000000 < 0x7f800000)
    (hb : b.toNat % 0x80000000 < 0x7f800000)
    (hd : (fsub32 x mu).toNat % 0x80000000 < 0x7f800000)
    (hn : (fmul32 (fsub32 x mu) invStd).toNat % 0x80000000 < 0x7f800000)
    (hs : (fmul32 (fmul32 (fsub32 x mu) invStd) g).toNat % 0x80000000 < 0x7f800000) :
    lnAffineLaneRvv mu invStd x g b =
      AsIf.AArch64.LayerNormAffineNEON.lnAffineLaneNeon mu invStd x g b ∧
    AsIf.AArch64.LayerNormAffineNEON.lnAffineLaneNeon mu invStd x g b =
      AsIf.X86.LayerNormAffine.lnAffineLaneX86 mu invStd x g b :=
  ⟨rfl, AsIf.AArch64.LayerNormAffineNEON.neon_ln_affine_eq_avx512
    mu invStd x g b hmu hinv hx hg hb hd hn hs⟩

end AsIf.RISCV.LayerNormAffineRVV
