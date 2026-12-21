import AsIf.RISCV.ISA
import AsIf.AArch64.RoPENEON

/-!
Rotary embedding rotation of coordinate pairs, one e32,m1 step: the 54 bytes
of `as_if_rope_rvv_step` (`kernels/riscv/rope_rvv.S`).

`rvv_rope_correct` covers every `vlmax`,
with the maximal legal vector length that the model takes.

The RVV and NEON lane functions have the same definition.
`three_isa_rope_equiv` adds the x86 lane function when the listed inputs and
intermediate results are finite. It equates lane arithmetic, not whole calls.
-/

namespace AsIf.RISCV.RoPERVV

open AsIf AsIf.RISCV.ISA

/-- Exact 54-byte `.text` of `as_if_rope_rvv_step` (`build/rope_rvv-riscv64.o`,
SHA-256 `ff579aed33321b7855c0b4b69b30b5c5500cc33cefb0f7bad0982e724e3e46b4`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x05, 0x02,
    0x87, 0xe0, 0x05, 0x02, 0x07, 0x61, 0x06, 0x02,
    0x87, 0xe1, 0x06, 0x02, 0x57, 0x12, 0x01, 0x92,
    0xd7, 0x92, 0x11, 0x92, 0x57, 0x92, 0x42, 0x0a,
    0xd7, 0x92, 0x01, 0x92, 0x57, 0x13, 0x11, 0x92,
    0xd7, 0x12, 0x53, 0x02, 0x27, 0x62, 0x05, 0x02,
    0xa7, 0xe2, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0 : Reg  := ⟨5, by decide⟩
private abbrev a0 : Reg  := ⟨10, by decide⟩
private abbrev a1 : Reg  := ⟨11, by decide⟩
private abbrev a2 : Reg  := ⟨12, by decide⟩
private abbrev a3 : Reg  := ⟨13, by decide⟩
private abbrev a4 : Reg  := ⟨14, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩
private abbrev v3 : VReg := ⟨3, by decide⟩
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vle32 v2 a2,
    .vle32 v3 a3,
    .vfmulVv v4 v0 v2,
    .vfmulVv v5 v1 v3,
    .vfsubVv v4 v4 v5,
    .vfmulVv v5 v0 v3,
    .vfmulVv v6 v1 v2,
    .vfaddVv v5 v5 v6,
    .vse32 v4 a0,
    .vse32 v5 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

/-- Lane function of the RVV leaf. Every operation is rounded separately. -/
def ropePairRvv (x0 x1 c s : DWord) : DWord × DWord :=
  (fsub32 (fmul32 x0 c) (fmul32 x1 s),
   fadd32 (fmul32 x0 s) (fmul32 x1 c))

theorem rvv_rope_correct (s : State)
    (hdisj01 : (s.readX a0).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a1).toNat ∨
               (s.readX a1).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let p0 := (s.readX a0).toNat
    let p1 := (s.readX a1).toNat
    let pc := (s.readX a2).toNat
    let ps := (s.readX a3).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      let pair := ropePairRvv
        (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))
        (readD s.mem (pc + 4 * i)) (readD s.mem (ps + 4 * i))
      readD e.mem (p0 + 4 * i) = pair.1 ∧
      readD e.mem (p1 + 4 * i) = pair.2) ∧
    (∀ p : Nat, (p < p0 ∨ p0 + 4 * vl ≤ p) → (p < p1 ∨ p1 + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    ropePairRvv]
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
    have hdisj' : (s.x a0).toNat + 4 * min (s.x a4).toNat s.vlmax ≤ (s.x a1).toNat ∨
                  (s.x a1).toNat + 4 * min (s.x a4).toNat s.vlmax ≤ (s.x a0).toNat := by
      simpa [State.readX, ha0, ha1, ha4] using hdisj01
    refine ⟨?_, ?_⟩
    · rw [readD_storeVec32_disjoint _ _ (by omega), readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2, v3, v4, v5, v6]
    · rw [readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2, v3, v4, v5, v6]
  · intro p hp0 hp1
    rw [storeVec32_outside _ _ hp1, storeVec32_outside _ _ hp0]

theorem rvv_rope_eq_neon (x0 x1 c s : DWord) :
    ropePairRvv x0 x1 c s = AsIf.AArch64.RoPENEON.ropePairNeon x0 x1 c s :=
  rfl

/-- The RVV, NEON and x86 lane functions agree under the listed finiteness
hypotheses. The first equality holds by definition. -/
theorem three_isa_rope_equiv (x0 x1 c s : DWord)
    (h0 : AsIf.AArch64.EFTDot2NEON.isFinite32 x0)
    (h1 : AsIf.AArch64.EFTDot2NEON.isFinite32 x1)
    (hc : AsIf.AArch64.EFTDot2NEON.isFinite32 c)
    (hs : AsIf.AArch64.EFTDot2NEON.isFinite32 s)
    (hm0c : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 x0 c))
    (hm1s : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 x1 s))
    (hm0s : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 x0 s))
    (hm1c : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 x1 c)) :
    ropePairRvv x0 x1 c s = AsIf.AArch64.RoPENEON.ropePairNeon x0 x1 c s ∧
    AsIf.AArch64.RoPENEON.ropePairNeon x0 x1 c s = AsIf.X86.RoPE.ropePairX86 x0 x1 c s ∧
    ((AsIf.X86.RoPE.ropePairX86 x0 x1 c s).1.toNat,
     (AsIf.X86.RoPE.ropePairX86 x0 x1 c s).2.toNat) =
      AsIf.RoPE.ropePair .binary32 AsIf.RoPE.qnan32 x0.toNat x1.toNat c.toNat s.toNat := by
  have hna := AsIf.AArch64.RoPENEON.neon_rope_eq_avx512 x0 x1 c s h0 h1 hc hs hm0c hm1s hm0s hm1c
  have hm0c' : (AsIf.X86.ISA.FloatOps.mul32 x0 c).toNat % 0x80000000 < 0x7f800000 := by
    have h : fmul32 x0 c = AsIf.X86.ISA.FloatOps.mul32 x0 c :=
      AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 x0 c h0 hc
    rw [← h]; exact hm0c
  have hm1s' : (AsIf.X86.ISA.FloatOps.mul32 x1 s).toNat % 0x80000000 < 0x7f800000 := by
    have h : fmul32 x1 s = AsIf.X86.ISA.FloatOps.mul32 x1 s :=
      AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 x1 s h1 hs
    rw [← h]; exact hm1s
  have hm0s' : (AsIf.X86.ISA.FloatOps.mul32 x0 s).toNat % 0x80000000 < 0x7f800000 := by
    have h : fmul32 x0 s = AsIf.X86.ISA.FloatOps.mul32 x0 s :=
      AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 x0 s h0 hs
    rw [← h]; exact hm0s
  have hm1c' : (AsIf.X86.ISA.FloatOps.mul32 x1 c).toNat % 0x80000000 < 0x7f800000 := by
    have h : fmul32 x1 c = AsIf.X86.ISA.FloatOps.mul32 x1 c :=
      AsIf.AArch64.EFTDot2NEON.fmul32_eq_x86 x1 c h1 hc
    rw [← h]; exact hm1c
  exact ⟨rfl, hna, AsIf.X86.RoPE.ropePairX86_eq_spec x0 x1 c s h0 h1 hc hs hm0c' hm1s' hm0s' hm1c'⟩

end AsIf.RISCV.RoPERVV
