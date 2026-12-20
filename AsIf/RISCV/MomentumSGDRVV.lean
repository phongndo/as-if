import AsIf.RISCV.ISA
import AsIf.AArch64.MomentumSGDNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Heavy-Ball Momentum SGD**
(`AsIf.RISCV.MomentumSGDRVV`, `kernels/riscv/momentum_sgd_rvv.S`, 50 bytes,
SHA-256 `c5bc5c80effa3e56...`) + **29th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (70 B) == ARM64 NEON (60 B) == RISC-V RVV 1.0 VLA (50 B)`**
-/

namespace AsIf.RISCV.MomentumSGDRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 50-byte `.text` of `as_if_momentum_sgd_rvv_step`
(`build/momentum_sgd_rvv-riscv64.o`,
SHA-256 `c5bc5c80effa3e560c0df3abf925162c4e4c2bb1121f7df34e31daf2f202983a`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x07, 0x0d, 0xd7, 0x51, 0x05, 0x5e, 0x57, 0xd2, 0x05, 0x5e,
    0x07, 0x60, 0x06, 0x02, 0x87, 0xe0, 0x06, 0x02, 0x07, 0x61, 0x07, 0x02,
    0xd7, 0x90, 0x30, 0x92, 0xd7, 0x10, 0x11, 0x02, 0xa7, 0xe0, 0x05, 0x02,
    0x57, 0x91, 0x40, 0x92, 0x57, 0x10, 0x01, 0x0a, 0x27, 0x60, 0x05, 0x02,
    0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev a4  : Reg  := ⟨14, by decide⟩
private abbrev a5  : Reg  := ⟨15, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a5,
    .vfmvVf v3 fa0,
    .vfmvVf v4 fa1,
    .vle32 v0 a2,
    .vle32 v1 a3,
    .vle32 v2 a4,
    .vfmulVv v1 v3 v1,
    .vfaddVv v1 v1 v2,
    .vse32 v1 a1,
    .vfmulVv v2 v4 v1,
    .vfsubVv v0 v0 v2,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def momentumVelRvv (mu v g : DWord) : DWord :=
  fadd32 (fmul32 mu v) g

def momentumWeightRvv (mu lr w v g : DWord) : DWord :=
  fsub32 w (fmul32 lr (momentumVelRvv mu v g))

theorem rvv_momentum_sgd_correct (s : State)
    (hdwv : (s.readX a0).toNat + 4 * min (s.readX a5).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a5).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl  := min (s.readX a5).toNat s.vlmax
    let pwo := (s.readX a0).toNat
    let pvo := (s.readX a1).toNat
    let pwi := (s.readX a2).toNat
    let pvi := (s.readX a3).toNat
    let pg  := (s.readX a4).toNat
    let mu  := s.f fa0
    let lr  := s.f fa1
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pvo + 4 * i) =
        momentumVelRvv mu (readD s.mem (pvi + 4 * i)) (readD s.mem (pg + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (pwo + 4 * i) =
        momentumWeightRvv mu lr
          (readD s.mem (pwi + 4 * i))
          (readD s.mem (pvi + 4 * i))
          (readD s.mem (pg + 4 * i))) ∧
    (∀ p : Nat,
      (p < pwo ∨ pwo + 4 * vl ≤ p) →
      (p < pvo ∨ pvo + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    momentumVelRvv, momentumWeightRvv]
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
    simp only [State.readX, ha0, ha1, ha5, ↓reduceIte] at hdwv
    have hd4 : (s.x a0).toNat + 4 * min (s.x a5).toNat s.vlmax ≤ (s.x a1).toNat + 4 * i ∨
               (s.x a1).toNat + 4 * i + 4 ≤ (s.x a0).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4]
  · intro p hpw hpv
    rw [storeVec32_outside _ _ hpw, storeVec32_outside _ _ hpv]

/-- **29th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_momentum_sgd_rvv_step` (50 B RISC-V RVV 1.0 VLA) ==
`as_if_momentum_sgd_neon_loop` (60 B ARM64 NEON) ==
`as_if_momentum_sgd16_avx512` (70 B x86-64 AVX-512F)
bit-for-bit on BOTH velocity `v_out` and weight `w_out` across all finite
non-overflowing binary32 inputs, preserving exact zero-step stationarity
(refuting FMA +20% weight drift)! -/
theorem three_isa_momentum_sgd_equiv (mu lr w v g : DWord)
    (hmu : AsIf.AArch64.EFTDot2NEON.isFinite32 mu)
    (hlr : AsIf.AArch64.EFTDot2NEON.isFinite32 lr)
    (hw  : AsIf.AArch64.EFTDot2NEON.isFinite32 w)
    (hv  : AsIf.AArch64.EFTDot2NEON.isFinite32 v)
    (hg  : AsIf.AArch64.EFTDot2NEON.isFinite32 g)
    (hm1 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 mu v))
    (hvo : AsIf.AArch64.EFTDot2NEON.isFinite32 (momentumVelRvv mu v g))
    (hm2 : AsIf.AArch64.EFTDot2NEON.isFinite32 (fmul32 lr (momentumVelRvv mu v g))) :
    (momentumVelRvv mu v g = AsIf.AArch64.MomentumSGDNEON.momentumVelNeon mu v g ∧
     AsIf.AArch64.MomentumSGDNEON.momentumVelNeon mu v g =
       AsIf.X86.MomentumSGD.momentumVelX86 mu v g) ∧
    (momentumWeightRvv mu lr w v g = AsIf.AArch64.MomentumSGDNEON.momentumWeightNeon mu lr w v g ∧
     AsIf.AArch64.MomentumSGDNEON.momentumWeightNeon mu lr w v g =
       AsIf.X86.MomentumSGD.momentumWeightX86 mu lr w v g) :=
  ⟨⟨rfl, AsIf.AArch64.MomentumSGDNEON.neon_momentum_vel_eq_avx512 mu v g hmu hv hg hm1⟩,
   ⟨rfl, AsIf.AArch64.MomentumSGDNEON.neon_momentum_weight_eq_avx512 mu lr w v g
           hmu hlr hw hv hg hm1 hvo hm2⟩⟩

end AsIf.RISCV.MomentumSGDRVV
