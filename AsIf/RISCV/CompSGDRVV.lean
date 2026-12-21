import AsIf.RISCV.ISA
import AsIf.AArch64.CompSGDNEON

/-!
SGD step with a TwoSum compensation term, one e32,m1 step: the 62 bytes of
`as_if_comp_sgd_rvv_step` (`kernels/riscv/comp_sgd_rvv.S`).

`rvv_comp_sgd_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_comp_sgd_equiv` adds the x86 lane function when the listed inputs
and intermediate results are finite. It equates lane arithmetic, not whole
calls.
-/

namespace AsIf.RISCV.CompSGDRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 62-byte `.text` of `as_if_comp_sgd_rvv_step`
(`build/comp_sgd_rvv-riscv64.o`,
SHA-256 `f8d55f3b0cf4919df5b303475bf8744980e39af7e29c522b6ccdc2163f511e16`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x07, 0x61, 0x06, 0x02, 0xd7, 0x53, 0x05, 0x5e, 0x57, 0x11, 0x71, 0x92,
    0x57, 0x91, 0x20, 0x02, 0xd7, 0x11, 0x01, 0x02, 0x57, 0x12, 0x30, 0x0a,
    0xd7, 0x12, 0x32, 0x0a, 0x57, 0x90, 0x02, 0x0a, 0x57, 0x11, 0x22, 0x0a,
    0x57, 0x10, 0x01, 0x02, 0xa7, 0x61, 0x05, 0x02, 0x27, 0xe0, 0x05, 0x02,
    0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v5  : VReg := ⟨5, by decide⟩
private abbrev v7  : VReg := ⟨7, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vle32 v2 a2,
    .vfmvVf v7 fa0,
    .vfmulVv v2 v7 v2,
    .vfaddVv v2 v2 v1,
    .vfaddVv v3 v0 v2,
    .vfsubVv v4 v3 v0,
    .vfsubVv v5 v3 v4,
    .vfsubVv v0 v0 v5,
    .vfsubVv v2 v2 v4,
    .vfaddVv v0 v0 v2,
    .vse32 v3 a0,
    .vse32 v0 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def compSgdLaneRvv (negLr w c g : DWord) : DWord × DWord :=
  let delta := fmul32 negLr g
  let y     := fadd32 delta c
  let wNew  := fadd32 w y
  let v     := fsub32 wNew w
  let wEff  := fsub32 wNew v
  let dw    := fsub32 w wEff
  let dy    := fsub32 y v
  let e     := fadd32 dw dy
  (wNew, e)

private theorem readD_storeVec32_disjoint (m : Memory) (base vl : Nat) (v : Nat → DWord) (p : Nat)
    (hp : p + 4 ≤ base ∨ base + 4 * vl ≤ p) :
    readD (storeVec32 m base vl v) p = readD m p := by
  unfold readD
  rw [storeVec32_outside _ _ (by omega), storeVec32_outside _ _ (by omega),
      storeVec32_outside _ _ (by omega), storeVec32_outside _ _ (by omega)]

theorem rvv_comp_sgd_correct (s : State)
    (hdwc : (s.readX a0).toNat + 4 * min (s.readX a3).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a3).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a3).toNat s.vlmax
    let pw := (s.readX a0).toNat
    let pc := (s.readX a1).toNat
    let pg := (s.readX a2).toNat
    let nl := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      let r := compSgdLaneRvv nl (readD s.mem (pw + 4 * i))
                                 (readD s.mem (pc + 4 * i))
                                 (readD s.mem (pg + 4 * i))
      readD e.mem (pw + 4 * i) = r.1 ∧
      readD e.mem (pc + 4 * i) = r.2) ∧
    (∀ p : Nat,
      (p < pw ∨ pw + 4 * vl ≤ p) →
      (p < pc ∨ pc + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    compSgdLaneRvv]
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
    have hdisj : (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat ∨
                 (s.x a1).toNat + 4 * min (s.x a3).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i := by
      simp only [State.readX, ha0, ha1, ha3, ↓reduceIte] at hdwc
      omega
    constructor
    · rw [readD_storeVec32_disjoint _ _ _ _ _ hdisj, readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2, v3, v4, v5, v7]
    · rw [readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2, v3, v4, v5, v7]
  · intro p hpw hpc
    rw [storeVec32_outside _ _ hpc, storeVec32_outside _ _ hpw]

theorem rvv_comp_sgd_eq_neon (negLr w c g : DWord) :
    compSgdLaneRvv negLr w c g = AsIf.AArch64.CompSGDNEON.compSgdLaneNeon negLr w c g := rfl

/-- The RVV, NEON and x86 lane functions agree under the listed finiteness
hypotheses. The first equality holds by definition. -/
theorem three_isa_comp_sgd_equiv (negLr w c g : DWord)
    (hnl : negLr.toNat % 0x80000000 < 0x7f800000)
    (hw  : w.toNat % 0x80000000 < 0x7f800000)
    (hc  : c.toNat % 0x80000000 < 0x7f800000)
    (hg  : g.toNat % 0x80000000 < 0x7f800000)
    (hd  : (fmul32 negLr g).toNat % 0x80000000 < 0x7f800000)
    (hy  : (fadd32 (fmul32 negLr g) c).toNat % 0x80000000 < 0x7f800000)
    (hwn : (fadd32 w (fadd32 (fmul32 negLr g) c)).toNat % 0x80000000 < 0x7f800000)
    (hv  : (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w).toNat % 0x80000000 < 0x7f800000)
    (hwe : (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c))
                   (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w)).toNat % 0x80000000 < 0x7f800000)
    (hdw : (fsub32 w (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c))
                             (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w))).toNat % 0x80000000 < 0x7f800000)
    (hdy : (fsub32 (fadd32 (fmul32 negLr g) c)
                   (fsub32 (fadd32 w (fadd32 (fmul32 negLr g) c)) w)).toNat % 0x80000000 < 0x7f800000) :
    compSgdLaneRvv negLr w c g = AsIf.AArch64.CompSGDNEON.compSgdLaneNeon negLr w c g ∧
    AsIf.AArch64.CompSGDNEON.compSgdLaneNeon negLr w c g =
      AsIf.X86.CompSGD.compSgdLaneX86 negLr w c g :=
  ⟨rfl, AsIf.AArch64.CompSGDNEON.neon_comp_sgd_eq_avx512 negLr w c g hnl hw hc hg hd hy hwn hv hwe hdw hdy⟩

end AsIf.RISCV.CompSGDRVV
