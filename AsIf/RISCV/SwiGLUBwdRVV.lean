import AsIf.RISCV.ISA
import AsIf.AArch64.SwiGLUBwdNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Two-Output SwiGLU Bilinear Backward**
(`AsIf.RISCV.SwiGLUBwdRVV`, `kernels/riscv/swiglu_bwd_rvv.S`, 34 bytes,
SHA-256 `c441152b574d519c...`) + **MILESTONE 30th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (46 B) == ARM64 NEON (44 B) == RISC-V RVV 1.0 VLA (34 B)`**
-/

namespace AsIf.RISCV.SwiGLUBwdRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 34-byte `.text` of `as_if_swiglu_bwd_rvv_step`
(`build/swiglu_bwd_rvv-riscv64.o`,
SHA-256 `c441152b574d519cd60872a4d4d1ebf813be1230b3c2654eeb896f8a8c1e5056`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x07, 0x0d, 0x07, 0x60, 0x06, 0x02, 0x87, 0xe0, 0x06, 0x02,
    0x07, 0x61, 0x07, 0x02, 0x57, 0x11, 0x01, 0x92, 0xd7, 0x90, 0x00, 0x92,
    0x27, 0x61, 0x05, 0x02, 0xa7, 0xe0, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0 : Reg  := ⟨5, by decide⟩
private abbrev a0 : Reg  := ⟨10, by decide⟩
private abbrev a1 : Reg  := ⟨11, by decide⟩
private abbrev a2 : Reg  := ⟨12, by decide⟩
private abbrev a3 : Reg  := ⟨13, by decide⟩
private abbrev a4 : Reg  := ⟨14, by decide⟩
private abbrev a5 : Reg  := ⟨15, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩
private abbrev v2 : VReg := ⟨2, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a5,
    .vle32 v0 a2,
    .vle32 v1 a3,
    .vle32 v2 a4,
    .vfmulVv v2 v0 v2,
    .vfmulVv v1 v0 v1,
    .vse32 v2 a0,
    .vse32 v1 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def swigluDGateRvv (dy up : DWord) : DWord := fmul32 dy up
def swigluDUpRvv (dy gate : DWord) : DWord := fmul32 dy gate

theorem rvv_swiglu_bwd_correct (s : State)
    (hdgu : (s.readX a0).toNat + 4 * min (s.readX a5).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a5).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl  := min (s.readX a5).toNat s.vlmax
    let pdg := (s.readX a0).toNat
    let pdu := (s.readX a1).toNat
    let pdy := (s.readX a2).toNat
    let pg  := (s.readX a3).toNat
    let pu  := (s.readX a4).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdg + 4 * i) =
        swigluDGateRvv (readD s.mem (pdy + 4 * i)) (readD s.mem (pu + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (pdu + 4 * i) =
        swigluDUpRvv (readD s.mem (pdy + 4 * i)) (readD s.mem (pg + 4 * i))) ∧
    (∀ p : Nat,
      (p < pdg ∨ pdg + 4 * vl ≤ p) →
      (p < pdu ∨ pdu + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    swigluDGateRvv, swigluDUpRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ha3 : a3.val ≠ 0 := by decide
  have ha4 : a4.val ≠ 0 := by decide
  have ha5 : a5.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ha3, ha4, ha5, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide, show a2 ≠ t0 by decide,
    show a3 ≠ t0 by decide, show a4 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    simp only [State.readX, ha0, ha1, ha5, ↓reduceIte] at hdgu
    have hd4 : (s.x a1).toNat + 4 * min (s.x a5).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2]
  · intro p hpg hpu
    rw [storeVec32_outside _ _ hpu, storeVec32_outside _ _ hpg]

/-- **MILESTONE 30th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_swiglu_bwd_rvv_step` (34 B RISC-V RVV 1.0 VLA) ==
`as_if_swiglu_bwd_neon_loop` (44 B ARM64 NEON) ==
`as_if_swiglu_bwd16_avx512` (46 B x86-64 AVX-512F)
bit-for-bit on BOTH `dgate` and `dup` outputs across all finite binary32 inputs,
preserving exact gate/up swap duality and IEEE-754 signed-zero gradient propagation! -/
theorem three_isa_swiglu_bwd_equiv (dy gate up : DWord)
    (hdy : AsIf.AArch64.EFTDot2NEON.isFinite32 dy)
    (hg  : AsIf.AArch64.EFTDot2NEON.isFinite32 gate)
    (hu  : AsIf.AArch64.EFTDot2NEON.isFinite32 up) :
    (swigluDGateRvv dy up = AsIf.AArch64.SwiGLUBwdNEON.swigluDGateNeon dy up ∧
     AsIf.AArch64.SwiGLUBwdNEON.swigluDGateNeon dy up =
       AsIf.X86.SwiGLUBwd.swigluDGateX86 dy up) ∧
    (swigluDUpRvv dy gate = AsIf.AArch64.SwiGLUBwdNEON.swigluDUpNeon dy gate ∧
     AsIf.AArch64.SwiGLUBwdNEON.swigluDUpNeon dy gate =
       AsIf.X86.SwiGLUBwd.swigluDUpX86 dy gate) :=
  ⟨⟨rfl, AsIf.AArch64.SwiGLUBwdNEON.neon_swiglu_dgate_eq_avx512 dy up hdy hu⟩,
   ⟨rfl, AsIf.AArch64.SwiGLUBwdNEON.neon_swiglu_dup_eq_avx512 dy gate hdy hg⟩⟩

end AsIf.RISCV.SwiGLUBwdRVV
