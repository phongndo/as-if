import AsIf.RISCV.ISA
import AsIf.AArch64.EFTDot2NEON

/-!
One compensated Dot2 step decoded from the 74 bytes of
`as_if_rvv_dot2_step`. This evaluator uses the maximal legal length.
See `AsIf.RISCV.VectorLength.dot2` for arbitrary legal selections.
The ARM and RVV lane models share arithmetic definitions, including
canonicalization of NaNs. Physical Arm NaN propagation can differ.
The x86 equality requires the listed intermediate finiteness hypotheses.
-/

namespace AsIf.RISCV.EFTDot2RVV

open AsIf AsIf.RISCV.ISA

/-- Exact 74-byte `.text` of `as_if_rvv_dot2_step` (`build/eft_dot2_rvv-riscv64.o`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x06, 0x02,
    0x87, 0xe0, 0x06, 0x02, 0x07, 0x61, 0x05, 0x02,
    0x87, 0xe1, 0x05, 0x02, 0x57, 0x92, 0x21, 0x92,
    0xd7, 0x12, 0x42, 0x26, 0xd7, 0x12, 0x31, 0xb2,
    0x57, 0x13, 0x02, 0x02, 0xd7, 0x13, 0x60, 0x0a,
    0x57, 0x94, 0x63, 0x0a, 0x57, 0x14, 0x04, 0x0a,
    0xd7, 0x93, 0x43, 0x0a, 0xd7, 0x93, 0x83, 0x02,
    0xd7, 0x92, 0x53, 0x02, 0xd7, 0x90, 0x12, 0x02,
    0x27, 0x63, 0x06, 0x02, 0xa7, 0xe0, 0x06, 0x02,
    0x82, 0x80 ]

private abbrev t0 : Reg := ⟨5, by decide⟩
private abbrev a0 : Reg := ⟨10, by decide⟩
private abbrev a1 : Reg := ⟨11, by decide⟩
private abbrev a2 : Reg := ⟨12, by decide⟩
private abbrev a3 : Reg := ⟨13, by decide⟩
private abbrev a4 : Reg := ⟨14, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩
private abbrev v7 : VReg := ⟨7, by decide⟩
private abbrev v8 : VReg := ⟨8, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a2,
    .vle32 v1 a3,
    .vle32 v2 a0,
    .vle32 v3 a1,
    .vfmulVv v4 v2 v3,
    .vfneg v5 v4,
    .vfmaccVv v5 v2 v3,
    .vfaddVv v6 v0 v4,
    .vfsubVv v7 v6 v0,
    .vfsubVv v8 v6 v7,
    .vfsubVv v8 v0 v8,
    .vfsubVv v7 v4 v7,
    .vfaddVv v7 v8 v7,
    .vfaddVv v5 v5 v7,
    .vfaddVv v1 v1 v5,
    .vse32 v6 a2,
    .vse32 v1 a3,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

/-- Exact RVV 1.0 `Dot2` lane specification. -/
def dot2RvvStepLane (s c a b : DWord) : DWord × DWord :=
  let p := fmul32 a b
  let pi := fma32 a b (fneg32 p)
  let sNew := fadd32 s p
  let v := fsub32 sNew s
  let e1 := fsub32 s (fsub32 sNew v)
  let e2 := fsub32 p v
  let sigma := fadd32 e1 e2
  let cNew := fadd32 c (fadd32 pi sigma)
  (sNew, cNew)

/-- End-to-end **Vector-Length-Agnostic Raw-ELF RISC-V RVV 1.0 `Dot2` Theorem**:
For arbitrary hardware `vlmax`, active count `vl = min (s.x a4).toNat s.vlmax`,
and disjoint output buffers `[a2, a2 + 4*vl)` and `[a3, a3 + 4*vl)`:
1. Every active lane `i < vl` in `a2` receives exact `sNew = (dot2RvvStepLane s_i c_i a_i b_i).1`;
2. Every active lane `i < vl` in `a3` receives exact `cNew = (dot2RvvStepLane s_i c_i a_i b_i).2`;
3. Every byte outside `[a2, a2 + 4*vl) ∪ [a3, a3 + 4*vl)` is untouched;
4. Every GPR except `t0` is preserved (LP64D ABI callee-saved compliance). -/
theorem rvv_dot2_step_correct (s : State)
    (hdisj : (s.readX a2).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a3).toNat ∨
             (s.readX a3).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a2).toNat) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let pA := (s.readX a0).toNat
    let pB := (s.readX a1).toNat
    let pS := (s.readX a2).toNat
    let pC := (s.readX a3).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl, readD e.mem (pS + 4 * i) =
      (dot2RvvStepLane (readD s.mem (pS + 4 * i)) (readD s.mem (pC + 4 * i))
                       (readD s.mem (pA + 4 * i)) (readD s.mem (pB + 4 * i))).1) ∧
    (∀ i < vl, readD e.mem (pC + 4 * i) =
      (dot2RvvStepLane (readD s.mem (pS + 4 * i)) (readD s.mem (pC + 4 * i))
                       (readD s.mem (pA + 4 * i)) (readD s.mem (pB + 4 * i))).2) ∧
    (∀ p : Nat, (p < pS ∨ pS + 4 * vl ≤ p) → (p < pC ∨ pC + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    dot2RvvStepLane]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ha3 : a3.val ≠ 0 := by decide
  have ha4 : a4.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ha3, ha4, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide, show a2 ≠ t0 by decide,
    show a3 ≠ t0 by decide]
  simp only [State.readX, ha2, ha3, ha4, ↓reduceIte] at hdisj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    rw [readD_storeVec32_disjoint _ _ (by omega)]
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · intro p hpS hpC
    rw [storeVec32_outside _ _ hpC, storeVec32_outside _ _ hpS]

/-- The shared lane definitions agree even on NaNs in the model. -/
theorem rvv_dot2_eq_neon_dot2 (s c a b : DWord) :
    dot2RvvStepLane s c a b = AsIf.AArch64.EFTDot2NEON.dot2NeonStepLane s c a b :=
  rfl

/-- Equality of lane expressions under finite intermediate hypotheses.
This gives no real-arithmetic guarantee if a product residual underflows. -/
theorem three_isa_dot2_equiv (s c a b : DWord)
    (hs : AsIf.AArch64.EFTDot2NEON.isFinite32 s)
    (hc : AsIf.AArch64.EFTDot2NEON.isFinite32 c)
    (ha : AsIf.AArch64.EFTDot2NEON.isFinite32 a)
    (hb : AsIf.AArch64.EFTDot2NEON.isFinite32 b)
    (hp : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 a b))
    (hpi : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 a b (fneg32 (fmul32 a b))))
    (hs1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 s (fmul32 a b)))
    (hv : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fadd32 s (fmul32 a b)) s))
    (hsv : AsIf.AArch64.EFTDot2NEON.isFinite32
      (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s)))
    (he1 : AsIf.AArch64.EFTDot2NEON.isFinite32
      (fsub32 s (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s))))
    (he2 : AsIf.AArch64.EFTDot2NEON.isFinite32
      (fsub32 (fmul32 a b) (fsub32 (fadd32 s (fmul32 a b)) s)))
    (hsig : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32
      (fsub32 s (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s)))
      (fsub32 (fmul32 a b) (fsub32 (fadd32 s (fmul32 a b)) s))))
    (hc1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 (fma32 a b (fneg32 (fmul32 a b)))
      (fadd32
        (fsub32 s (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s)))
        (fsub32 (fmul32 a b) (fsub32 (fadd32 s (fmul32 a b)) s))))) :
    dot2RvvStepLane s c a b = AsIf.AArch64.EFTDot2NEON.dot2NeonStepLane s c a b ∧
    AsIf.AArch64.EFTDot2NEON.dot2NeonStepLane s c a b = AsIf.X86.EFTDot2.dot2StepLane s c a b :=
  ⟨rfl, AsIf.AArch64.EFTDot2NEON.neon_dot2_step_eq_avx512 s c a b
          hs hc ha hb hp hpi hs1 hv hsv he1 he2 hsig hc1⟩

end AsIf.RISCV.EFTDot2RVV
