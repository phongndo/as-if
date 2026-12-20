import AsIf.RISCV.ISA
import AsIf.AArch64.EFT2ProdNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Hardware-FMA Two-Output `TwoProd`**
(`AsIf.RISCV.EFT2ProdRVV`, `kernels/riscv/eft_twoprod_rvv.S`, 34 bytes,
SHA-256 `83a645fef23936f5...`) + **33rd Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (46 B) == ARM64 NEON (44 B) == RISC-V RVV 1.0 VLA (34 B)`**
-/

namespace AsIf.RISCV.EFT2ProdRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 34-byte `.text` of `as_if_eft_twoprod_rvv_step`
(`build/eft_twoprod_rvv-riscv64.o`,
SHA-256 `83a645fef23936f5114c0f736a249f9a5f4981e1f471bb14dea2dc9100a12b18`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x06, 0x02,
    0x87, 0xe0, 0x06, 0x02, 0x57, 0x91, 0x00, 0x92,
    0xd7, 0x11, 0x21, 0x26, 0xd7, 0x11, 0x10, 0xb2,
    0x27, 0x61, 0x05, 0x02, 0xa7, 0xe1, 0x05, 0x02,
    0x82, 0x80 ]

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

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a2,
    .vle32 v1 a3,
    .vfmulVv v2 v0 v1,
    .vfneg v3 v2,
    .vfmaccVv v3 v0 v1,
    .vse32 v2 a0,
    .vse32 v3 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def twoProdPRvv (a b : DWord) : DWord := fmul32 a b
def twoProdERvv (a b : DWord) : DWord := fma32 a b (fneg32 (fmul32 a b))

theorem rvv_eft_twoprod_correct (s : State)
    (hdpe : (s.readX a0).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let pp := (s.readX a0).toNat
    let pe := (s.readX a1).toNat
    let pa := (s.readX a2).toNat
    let pb := (s.readX a3).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pp + 4 * i) =
        twoProdPRvv (readD s.mem (pa + 4 * i)) (readD s.mem (pb + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (pe + 4 * i) =
        twoProdERvv (readD s.mem (pa + 4 * i)) (readD s.mem (pb + 4 * i))) ∧
    (∀ p : Nat,
      (p < pp ∨ pp + 4 * vl ≤ p) →
      (p < pe ∨ pe + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    twoProdPRvv, twoProdERvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ha3 : a3.val ≠ 0 := by decide
  have ha4 : a4.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ha3, ha4, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide, show a2 ≠ t0 by decide,
    show a3 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    simp only [State.readX, ha0, ha1, ha4, ↓reduceIte] at hdpe
    have hd4 : (s.x a1).toNat + 4 * min (s.x a4).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3]
  · intro p hpp hpe
    rw [storeVec32_outside _ _ hpe, storeVec32_outside _ _ hpp]

/-- **33rd Complete 3-ISA Raw-Binary Equivalence Theorem (`EFT2Prod`)**:
`as_if_eft_twoprod_rvv_step` (34 B RISC-V RVV 1.0 VLA) ==
`as_if_eft_twoprod_neon_loop` (44 B ARM64 NEON) ==
`as_if_eft_twoprod16_avx512` (46 B x86-64 AVX-512F)
bit-for-bit on BOTH `(p, e)` outputs of hardware-FMA `TwoProd` across all finite binary32 inputs! -/
theorem three_isa_eft_twoprod_equiv (a b : DWord)
    (ha : AsIf.AArch64.EFTDot2NEON.isFinite32 a)
    (hb : AsIf.AArch64.EFTDot2NEON.isFinite32 b)
    (hp : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 a b)) :
    (twoProdPRvv a b = AsIf.AArch64.EFT2ProdNEON.twoProdPNeon a b ∧
     AsIf.AArch64.EFT2ProdNEON.twoProdPNeon a b = AsIf.X86.EFT2Prod.twoProdPX86 a b) ∧
    (twoProdERvv a b = AsIf.AArch64.EFT2ProdNEON.twoProdENeon a b ∧
     AsIf.AArch64.EFT2ProdNEON.twoProdENeon a b = AsIf.X86.EFT2Prod.twoProdEX86 a b) :=
  ⟨⟨rfl, AsIf.AArch64.EFT2ProdNEON.neon_twoprod_p_eq_avx512 a b ha hb⟩,
   ⟨rfl, AsIf.AArch64.EFT2ProdNEON.neon_twoprod_e_eq_avx512 a b ha hb hp⟩⟩

end AsIf.RISCV.EFT2ProdRVV
