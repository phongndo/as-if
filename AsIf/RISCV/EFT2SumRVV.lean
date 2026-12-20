import AsIf.RISCV.ISA
import AsIf.AArch64.EFT2SumNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Knuth's Exact Two-Output `TwoSum`**
(`AsIf.RISCV.EFT2SumRVV`, `kernels/riscv/eft_twosum_rvv.S`, 46 bytes,
SHA-256 `3f9bf23a0f1ad7f4...`) + **MILESTONE 32nd (POWER-OF-TWO!) Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (64 B) == ARM64 NEON (56 B) == RISC-V RVV 1.0 VLA (46 B)`**
-/

namespace AsIf.RISCV.EFT2SumRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 46-byte `.text` of `as_if_eft_twosum_rvv_step`
(`build/eft_twosum_rvv-riscv64.o`,
SHA-256 `3f9bf23a0f1ad7f46574e4999a6dba0d066764c82c690a1d489c74e78cdc09ad`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x06, 0x02,
    0x87, 0xe0, 0x06, 0x02, 0x57, 0x91, 0x00, 0x02,
    0xd7, 0x11, 0x20, 0x0a, 0x57, 0x92, 0x21, 0x0a,
    0x57, 0x10, 0x02, 0x0a, 0xd7, 0x90, 0x11, 0x0a,
    0x57, 0x90, 0x00, 0x02, 0x27, 0x61, 0x05, 0x02,
    0x27, 0xe0, 0x05, 0x02, 0x82, 0x80 ]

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

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a2,
    .vle32 v1 a3,
    .vfaddVv v2 v0 v1,
    .vfsubVv v3 v2 v0,
    .vfsubVv v4 v2 v3,
    .vfsubVv v0 v0 v4,
    .vfsubVv v1 v1 v3,
    .vfaddVv v0 v0 v1,
    .vse32 v2 a0,
    .vse32 v0 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def twoSumSRvv (a b : DWord) : DWord := fadd32 a b

def twoSumERvv (a b : DWord) : DWord :=
  let s  := fadd32 a b
  let bb := fsub32 s a
  let aa := fsub32 s bb
  fadd32 (fsub32 a aa) (fsub32 b bb)

theorem rvv_eft_twosum_correct (s : State)
    (hdse : (s.readX a0).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let ps := (s.readX a0).toNat
    let pe := (s.readX a1).toNat
    let pa := (s.readX a2).toNat
    let pb := (s.readX a3).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (ps + 4 * i) =
        twoSumSRvv (readD s.mem (pa + 4 * i)) (readD s.mem (pb + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (pe + 4 * i) =
        twoSumERvv (readD s.mem (pa + 4 * i)) (readD s.mem (pb + 4 * i))) ∧
    (∀ p : Nat,
      (p < ps ∨ ps + 4 * vl ≤ p) →
      (p < pe ∨ pe + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    twoSumSRvv, twoSumERvv]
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
    simp only [State.readX, ha0, ha1, ha4, ↓reduceIte] at hdse
    have hd4 : (s.x a1).toNat + 4 * min (s.x a4).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4]
  · intro p hps hpe
    rw [storeVec32_outside _ _ hpe, storeVec32_outside _ _ hps]

/-- **MILESTONE 32nd (POWER-OF-TWO!) Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_eft_twosum_rvv_step` (46 B RISC-V RVV 1.0 VLA) ==
`as_if_eft_twosum_neon_loop` (56 B ARM64 NEON) ==
`as_if_eft_twosum16_avx512` (64 B x86-64 AVX-512F)
bit-for-bit on BOTH `(s, e)` outputs of Knuth's exact 6-operation Error-Free Transformation
across all finite non-overflowing binary32 inputs, defeating `-ffast-math` algebraic cancellation! -/
theorem three_isa_eft_twosum_equiv (a b : DWord)
    (ha   : AsIf.AArch64.EFTDot2NEON.isFinite32 a)
    (hb   : AsIf.AArch64.EFTDot2NEON.isFinite32 b)
    (hs   : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 a b))
    (hbb  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fadd32 a b) a))
    (haa  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fadd32 a b) (fsub32 (fadd32 a b) a)))
    (hda  : AsIf.AArch64.EFTDot2NEON.isFinite32
              (fsub32 a (fsub32 (fadd32 a b) (fsub32 (fadd32 a b) a))))
    (hdb  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 b (fsub32 (fadd32 a b) a))) :
    (twoSumSRvv a b = AsIf.AArch64.EFT2SumNEON.twoSumSNeon a b ∧
     AsIf.AArch64.EFT2SumNEON.twoSumSNeon a b = AsIf.X86.EFT2Sum.twoSumSX86 a b) ∧
    (twoSumERvv a b = AsIf.AArch64.EFT2SumNEON.twoSumENeon a b ∧
     AsIf.AArch64.EFT2SumNEON.twoSumENeon a b = AsIf.X86.EFT2Sum.twoSumEX86 a b) :=
  ⟨⟨rfl, AsIf.AArch64.EFT2SumNEON.neon_twosum_s_eq_avx512 a b ha hb⟩,
   ⟨rfl, AsIf.AArch64.EFT2SumNEON.neon_twosum_e_eq_avx512 a b ha hb hs hbb haa hda hdb⟩⟩

end AsIf.RISCV.EFT2SumRVV
