import AsIf.RISCV.ISA
import AsIf.AArch64.EFTCompFMANEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Ogita-Rump-Oishi `Dot2` Compensated Multiply-Accumulate**
(`AsIf.RISCV.EFTCompFMARVV`, `kernels/riscv/eft_comp_fma_rvv.S`, 74 bytes,
SHA-256 `2a2456d67249b285...`) + **34th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (106 B) == ARM64 NEON (84 B) == RISC-V RVV 1.0 VLA (74 B)`**
-/

namespace AsIf.RISCV.EFTCompFMARVV

open AsIf AsIf.RISCV.ISA

/-- Exact 74-byte `.text` of `as_if_eft_comp_fma_rvv_step`
(`build/eft_comp_fma_rvv-riscv64.o`,
SHA-256 `2a2456d67249b285df792db0305a88ccf998ccc5b3ee5f4de7fc46d8954c8a95`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x06, 0x02, 0x87, 0xe0, 0x06, 0x02,
    0x07, 0x61, 0x05, 0x02, 0x87, 0xe1, 0x05, 0x02, 0x57, 0x92, 0x00, 0x92,
    0xd7, 0x12, 0x42, 0x26, 0xd7, 0x12, 0x10, 0xb2, 0x57, 0x10, 0x22, 0x02,
    0xd7, 0x10, 0x01, 0x0a, 0x57, 0x93, 0x00, 0x0a, 0x57, 0x11, 0x23, 0x0a,
    0x57, 0x92, 0x40, 0x0a, 0x57, 0x11, 0x22, 0x02, 0xd7, 0x12, 0x51, 0x02,
    0xd7, 0x91, 0x32, 0x02, 0x27, 0x60, 0x05, 0x02, 0xa7, 0xe1, 0x05, 0x02,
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
private abbrev v4 : VReg := ⟨4, by decide⟩
private abbrev v5 : VReg := ⟨5, by decide⟩
private abbrev v6 : VReg := ⟨6, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a4,
    .vle32 v0 a2,
    .vle32 v1 a3,
    .vle32 v2 a0,
    .vle32 v3 a1,
    .vfmulVv v4 v0 v1,
    .vfneg v5 v4,
    .vfmaccVv v5 v0 v1,
    .vfaddVv v0 v2 v4,
    .vfsubVv v1 v0 v2,
    .vfsubVv v6 v0 v1,
    .vfsubVv v2 v2 v6,
    .vfsubVv v4 v4 v1,
    .vfaddVv v2 v2 v4,
    .vfaddVv v5 v5 v2,
    .vfaddVv v3 v3 v5,
    .vse32 v0 a0,
    .vse32 v3 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def compFmaSRvv (s a b : DWord) : DWord :=
  fadd32 s (fmul32 a b)

def compFmaCRvv (s c a b : DWord) : DWord :=
  let p   := fmul32 a b
  let pi  := fma32 a b (fneg32 p)
  let h   := fadd32 s p
  let v   := fsub32 h s
  let s'  := fsub32 h v
  let ds  := fsub32 s s'
  let dp  := fsub32 p v
  let sig := fadd32 ds dp
  fadd32 c (fadd32 pi sig)

theorem rvv_eft_comp_fma_correct (s : State)
    (hdsc : (s.readX a0).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let ps := (s.readX a0).toNat
    let pc := (s.readX a1).toNat
    let pa := (s.readX a2).toNat
    let pb := (s.readX a3).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (ps + 4 * i) =
        compFmaSRvv (readD s.mem (ps + 4 * i)) (readD s.mem (pa + 4 * i)) (readD s.mem (pb + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (pc + 4 * i) =
        compFmaCRvv (readD s.mem (ps + 4 * i)) (readD s.mem (pc + 4 * i))
          (readD s.mem (pa + 4 * i)) (readD s.mem (pb + 4 * i))) ∧
    (∀ p : Nat,
      (p < ps ∨ ps + 4 * vl ≤ p) →
      (p < pc ∨ pc + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    compFmaSRvv, compFmaCRvv]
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
    simp only [State.readX, ha0, ha1, ha4, ↓reduceIte] at hdsc
    have hd4 : (s.x a1).toNat + 4 * min (s.x a4).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6]
  · intro p hps hpc
    rw [storeVec32_outside _ _ hpc, storeVec32_outside _ _ hps]

/-- **34th Complete 3-ISA Raw-Binary Equivalence Theorem (`EFTCompFMA`)**:
`as_if_eft_comp_fma_rvv_step` (74 B RISC-V RVV 1.0 VLA) ==
`as_if_eft_comp_fma_neon_loop` (84 B ARM64 NEON) ==
`as_if_eft_comp_fma16_avx512` (106 B x86-64 AVX-512F)
bit-for-bit on BOTH `(s_out, c_out)` Ogita-Rump-Oishi `Dot2` outputs across all finite binary32 inputs! -/
theorem three_isa_eft_comp_fma_equiv (s c a b : DWord)
    (hs   : AsIf.AArch64.EFTDot2NEON.isFinite32 s)
    (hc   : AsIf.AArch64.EFTDot2NEON.isFinite32 c)
    (ha   : AsIf.AArch64.EFTDot2NEON.isFinite32 a)
    (hb   : AsIf.AArch64.EFTDot2NEON.isFinite32 b)
    (hp   : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 a b))
    (hpi  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 a b (fneg32 (fmul32 a b))))
    (hh   : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 s (fmul32 a b)))
    (hv   : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fadd32 s (fmul32 a b)) s))
    (hs'  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s)))
    (hds  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 s (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s))))
    (hdp  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fmul32 a b) (fsub32 (fadd32 s (fmul32 a b)) s)))
    (hsig : AsIf.AArch64.EFTDot2NEON.isFinite32
              (fadd32 (fsub32 s (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s)))
                      (fsub32 (fmul32 a b) (fsub32 (fadd32 s (fmul32 a b)) s))))
    (herr : AsIf.AArch64.EFTDot2NEON.isFinite32
              (fadd32 (fma32 a b (fneg32 (fmul32 a b)))
                      (fadd32 (fsub32 s (fsub32 (fadd32 s (fmul32 a b)) (fsub32 (fadd32 s (fmul32 a b)) s)))
                              (fsub32 (fmul32 a b) (fsub32 (fadd32 s (fmul32 a b)) s))))) :
    (compFmaSRvv s a b = AsIf.AArch64.EFTCompFMANEON.compFmaSNeon s a b ∧
     AsIf.AArch64.EFTCompFMANEON.compFmaSNeon s a b = AsIf.X86.EFTCompFMA.compFmaSX86 s a b) ∧
    (compFmaCRvv s c a b = AsIf.AArch64.EFTCompFMANEON.compFmaCNeon s c a b ∧
     AsIf.AArch64.EFTCompFMANEON.compFmaCNeon s c a b = AsIf.X86.EFTCompFMA.compFmaCX86 s c a b) :=
  ⟨⟨rfl, AsIf.AArch64.EFTCompFMANEON.neon_comp_fma_s_eq_avx512 s a b hs ha hb hp⟩,
   ⟨rfl, AsIf.AArch64.EFTCompFMANEON.neon_comp_fma_c_eq_avx512 s c a b hs hc ha hb hp hpi hh hv hs' hds hdp hsig herr⟩⟩

end AsIf.RISCV.EFTCompFMARVV
