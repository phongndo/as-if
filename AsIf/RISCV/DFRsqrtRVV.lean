import AsIf.RISCV.ISA
import AsIf.AArch64.DFRsqrtNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Pure-FP32 48-Bit Double-Float Scaled Reciprocal Square Root
(`DFRsqrt`)** (`AsIf.RISCV.DFRsqrtRVV`, `kernels/riscv/df_rsqrt_rvv.S`, 82 bytes,
SHA-256 `540df9d08c0e40cd...`) + **39th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (106 B) == ARM64 NEON (96 B) == RISC-V RVV 1.0 VLA (82 B)`**
-/

namespace AsIf.RISCV.DFRsqrtRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 82-byte `.text` of `as_if_df_rsqrt_rvv_step`
(`build/df_rsqrt_rvv-riscv64.o`,
SHA-256 `540df9d08c0e40cd225326ca952ecb59cd85f66ce99be567f0264214eddace2a`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x57, 0x52, 0x05, 0x5e, 0x07, 0x60, 0x05, 0x02,
    0x87, 0xe0, 0x05, 0x02, 0x57, 0x11, 0x00, 0x4e, 0xd7, 0x11, 0x21, 0x26,
    0x57, 0x90, 0x21, 0xb2, 0x57, 0x90, 0x00, 0x02, 0xd7, 0x11, 0x21, 0x02,
    0xd7, 0x91, 0x01, 0x82, 0xd7, 0x12, 0x41, 0x82, 0x57, 0x93, 0x52, 0x26,
    0x57, 0x12, 0x23, 0xb2, 0x57, 0x12, 0x33, 0xb2, 0xd7, 0x11, 0x41, 0x82,
    0x57, 0x90, 0x51, 0x02, 0xd7, 0x90, 0x02, 0x0a, 0xd7, 0x90, 0x30, 0x0a,
    0x27, 0x60, 0x05, 0x02, 0xa7, 0xe0, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v5  : VReg := ⟨5, by decide⟩
private abbrev v6  : VReg := ⟨6, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a2,
    .vfmvVf v4 fa0,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vfsqrtV v2 v0,
    .vfneg v3 v2,
    .vfmaccVv v0 v3 v2,
    .vfaddVv v0 v0 v1,
    .vfaddVv v3 v2 v2,
    .vfdivVv v3 v0 v3,
    .vfdivVv v5 v4 v2,
    .vfneg v6 v5,
    .vfmaccVv v4 v6 v2,
    .vfmaccVv v4 v6 v3,
    .vfdivVv v3 v4 v2,
    .vfaddVv v0 v5 v3,
    .vfsubVv v1 v0 v5,
    .vfsubVv v1 v3 v1,
    .vse32 v0 a0,
    .vse32 v1 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def dfRsqrtHiRvv (sc xh xl : DWord) : DWord :=
  let s0 := fsqrt32 xh
  let r0 := fma32 (fneg32 s0) s0 xh
  let r1 := fadd32 r0 xl
  let d  := fadd32 s0 s0
  let s1 := fdiv32 r1 d
  let q1 := fdiv32 sc s0
  let t0 := fma32 (fneg32 q1) s0 sc
  let t1 := fma32 (fneg32 q1) s1 t0
  let q2 := fdiv32 t1 s0
  fadd32 q1 q2

def dfRsqrtLoRvv (sc xh xl : DWord) : DWord :=
  let s0 := fsqrt32 xh
  let r0 := fma32 (fneg32 s0) s0 xh
  let r1 := fadd32 r0 xl
  let d  := fadd32 s0 s0
  let s1 := fdiv32 r1 d
  let q1 := fdiv32 sc s0
  let t0 := fma32 (fneg32 q1) s0 sc
  let t1 := fma32 (fneg32 q1) s1 t0
  let q2 := fdiv32 t1 s0
  let rh := fadd32 q1 q2
  fsub32 q2 (fsub32 rh q1)

theorem rvv_df_rsqrt_correct (s : State)
    (hdhl : (s.readX a0).toNat + 4 * min (s.readX a2).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a2).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a2).toNat s.vlmax
    let p0 := (s.readX a0).toNat
    let p1 := (s.readX a1).toNat
    let sc := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (p0 + 4 * i) =
        dfRsqrtHiRvv sc (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (p1 + 4 * i) =
        dfRsqrtLoRvv sc (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))) ∧
    (∀ p : Nat,
      (p < p0 ∨ p0 + 4 * vl ≤ p) →
      (p < p1 ∨ p1 + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    dfRsqrtHiRvv, dfRsqrtLoRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    simp only [State.readX, ha0, ha1, ha2, ↓reduceIte] at hdhl
    have hd4 : (s.x a1).toNat + 4 * min (s.x a2).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6]
  · intro p hp0 hp1
    rw [storeVec32_outside _ _ hp1, storeVec32_outside _ _ hp0]

/-- **39th Complete 3-ISA Raw-Binary Equivalence Theorem (`DFRsqrt`)**:
`as_if_df_rsqrt_rvv_step` (82 B RISC-V RVV 1.0 VLA) ==
`as_if_df_rsqrt_neon_loop` (96 B ARM64 NEON) ==
`as_if_df_rsqrt16_avx512` (106 B x86-64 AVX-512F)
bit-for-bit on BOTH `(rh, rl)` outputs of 48-bit `scale / sqrt(xh, xl)`! -/
theorem three_isa_df_rsqrt_equiv (sc xh xl : DWord)
    (hsc  : AsIf.AArch64.EFTDot2NEON.isFinite32 sc)
    (hxhP : AsIf.AArch64.EFTDot2NEON.isNonNegFinite32 xh)
    (hxh  : AsIf.AArch64.EFTDot2NEON.isFinite32 xh) (hxl : AsIf.AArch64.EFTDot2NEON.isFinite32 xl)
    (hs0  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsqrt32 xh))
    (hs0z : AsIf.AArch64.EFTDot2NEON.isNonZero32 (fsqrt32 xh))
    (hr0  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh))
    (hr1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl))
    (hd   : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hdz  : AsIf.AArch64.EFTDot2NEON.isNonZero32 (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
    (hs1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh))))
    (hq1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fdiv32 sc (fsqrt32 xh)))
    (ht0  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc))
    (ht1  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh)))
              (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
              (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc)))
    (hq2  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fdiv32
              (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh)))
                (fdiv32 (fadd32 (fma32 (fneg32 (fsqrt32 xh)) (fsqrt32 xh) xh) xl) (fadd32 (fsqrt32 xh) (fsqrt32 xh)))
                (fma32 (fneg32 (fdiv32 sc (fsqrt32 xh))) (fsqrt32 xh) sc))
              (fsqrt32 xh)))
    (hrh  : AsIf.AArch64.EFTDot2NEON.isFinite32 (AsIf.AArch64.DFRsqrtNEON.dfRsqrtHiNeon sc xh xl))
    (hdr  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (AsIf.AArch64.DFRsqrtNEON.dfRsqrtHiNeon sc xh xl) (fdiv32 sc (fsqrt32 xh)))) :
    (dfRsqrtHiRvv sc xh xl = AsIf.AArch64.DFRsqrtNEON.dfRsqrtHiNeon sc xh xl ∧
     AsIf.AArch64.DFRsqrtNEON.dfRsqrtHiNeon sc xh xl = AsIf.X86.DFRsqrt.dfRsqrtHiX86 sc xh xl) ∧
    (dfRsqrtLoRvv sc xh xl = AsIf.AArch64.DFRsqrtNEON.dfRsqrtLoNeon sc xh xl ∧
     AsIf.AArch64.DFRsqrtNEON.dfRsqrtLoNeon sc xh xl = AsIf.X86.DFRsqrt.dfRsqrtLoX86 sc xh xl) :=
  ⟨⟨rfl, AsIf.AArch64.DFRsqrtNEON.neon_df_rsqrt_hi_eq_avx512 sc xh xl hsc hxhP hxh hxl hs0 hs0z hr0 hr1 hd hdz hs1 hq1 ht0 ht1 hq2⟩,
   ⟨rfl, AsIf.AArch64.DFRsqrtNEON.neon_df_rsqrt_lo_eq_avx512 sc xh xl hsc hxhP hxh hxl hs0 hs0z hr0 hr1 hd hdz hs1 hq1 ht0 ht1 hq2 hrh hdr⟩⟩

end AsIf.RISCV.DFRsqrtRVV
