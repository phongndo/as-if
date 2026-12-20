import AsIf.RISCV.ISA
import AsIf.AArch64.CrossEntropyBwdNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Softmax-Cross-Entropy Backward Gradient**
(`AsIf.RISCV.CrossEntropyBwdRVV`, `kernels/riscv/ce_bwd_rvv.S`, 30 bytes,
SHA-256 `a9f3140a4013394e...`) + **26th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (40 B) == ARM64 NEON (40 B) == RISC-V RVV 1.0 VLA (30 B)`**
-/

namespace AsIf.RISCV.CrossEntropyBwdRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 30-byte `.text` of `as_if_ce_bwd_rvv_step`
(`build/ce_bwd_rvv-riscv64.o`,
SHA-256 `a9f3140a4013394ed8cdac446871314e4277f3b88455e8b6f59dc1d242f37a25`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0x57, 0x90, 0x00, 0x0a, 0x57, 0x10, 0x01, 0x92,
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
    .vfsubVv v0 v0 v1,
    .vfmulVv v0 v0 v2,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def ceBwdRvv (scale p y : DWord) : DWord :=
  fmul32 (fsub32 p y) scale

theorem rvv_ce_bwd_correct (s : State) :
    let e := eval s ops
    let vl    := min (s.readX a3).toNat s.vlmax
    let pdx   := (s.readX a0).toNat
    let pp    := (s.readX a1).toNat
    let py    := (s.readX a2).toNat
    let scale := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdx + 4 * i) =
        ceBwdRvv scale
          (readD s.mem (pp + 4 * i))
          (readD s.mem (py + 4 * i))) ∧
    (∀ p : Nat, (p < pdx ∨ pdx + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    ceBwdRvv]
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
    rw [storeVec32_outside _ _ hp]

theorem rvv_ce_bwd_eq_neon (scale p y : DWord) :
    ceBwdRvv scale p y = AsIf.AArch64.CrossEntropyBwdNEON.ceBwdNeon scale p y := rfl

/-- **26th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_ce_bwd_rvv_step` (30 B RISC-V RVV 1.0 VLA) ==
`as_if_ce_bwd_neon_loop` (40 B ARM64 NEON) ==
`as_if_ce_bwd16_avx512` (40 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs, preserving exact
Softmax-Cross-Entropy zero-loss gradient invariance (`+0.0f` vs FMA `+2^-46 = 0x28800000`)! -/
theorem three_isa_ce_bwd_equiv (scale p y : DWord)
    (hs : AsIf.AArch64.EFTDot2NEON.isFinite32 scale)
    (hp : AsIf.AArch64.EFTDot2NEON.isFinite32 p)
    (hy : AsIf.AArch64.EFTDot2NEON.isFinite32 y)
    (hd : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 p y)) :
    ceBwdRvv scale p y = AsIf.AArch64.CrossEntropyBwdNEON.ceBwdNeon scale p y ∧
    AsIf.AArch64.CrossEntropyBwdNEON.ceBwdNeon scale p y =
      AsIf.X86.CrossEntropyBwd.ceBwdX86 scale p y :=
  ⟨rfl, AsIf.AArch64.CrossEntropyBwdNEON.neon_ce_bwd_eq_avx512 scale p y hs hp hy hd⟩

end AsIf.RISCV.CrossEntropyBwdRVV
