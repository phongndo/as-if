import AsIf.RISCV.ISA
import AsIf.AArch64.AdamWMomentsNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Deterministic AdamW First & Second
Moment EMA Update** (`AsIf.RISCV.AdamWMomentsRVV`, `kernels/riscv/adamw_moments_rvv.S`,
70 bytes, SHA-256 `6253c4012bda8039...`) + **13th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (100 B) == ARM64 NEON (80 B) == RISC-V RVV 1.0 VLA (70 B)`**
-/

namespace AsIf.RISCV.AdamWMomentsRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 70-byte `.text` of `as_if_adamw_moments_rvv_step`
(`build/adamw_moments_rvv-riscv64.o`,
SHA-256 `6253c4012bda8039c433ebf354f3c5263b47126e3f2cf08c90ac5a6c9c940092`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x07, 0x61, 0x06, 0x02, 0x57, 0x52, 0x05, 0x5e, 0xd7, 0xd2, 0x05, 0x5e,
    0x57, 0x53, 0x06, 0x5e, 0xd7, 0xd3, 0x06, 0x5e, 0x57, 0x10, 0x40, 0x92,
    0xd7, 0x11, 0x51, 0x92, 0x57, 0x90, 0x01, 0x02, 0x57, 0x11, 0x21, 0x92,
    0xd7, 0x90, 0x60, 0x92, 0x57, 0x11, 0x71, 0x92, 0xd7, 0x10, 0x11, 0x02,
    0x27, 0x60, 0x05, 0x02, 0xa7, 0xe0, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev a3  : Reg  := ⟨13, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev fa1 : FReg := ⟨11, by decide⟩
private abbrev fa2 : FReg := ⟨12, by decide⟩
private abbrev fa3 : FReg := ⟨13, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩
private abbrev v3  : VReg := ⟨3, by decide⟩
private abbrev v4  : VReg := ⟨4, by decide⟩
private abbrev v5  : VReg := ⟨5, by decide⟩
private abbrev v6  : VReg := ⟨6, by decide⟩
private abbrev v7  : VReg := ⟨7, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vle32 v2 a2,
    .vfmvVf v4 fa0,
    .vfmvVf v5 fa1,
    .vfmvVf v6 fa2,
    .vfmvVf v7 fa3,
    .vfmulVv v0 v4 v0,
    .vfmulVv v3 v5 v2,
    .vfaddVv v0 v0 v3,
    .vfmulVv v2 v2 v2,
    .vfmulVv v1 v6 v1,
    .vfmulVv v2 v7 v2,
    .vfaddVv v1 v1 v2,
    .vse32 v0 a0,
    .vse32 v1 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def adamwLaneRvv (b1 om1 b2 om2 m v g : DWord) : DWord × DWord :=
  let mNew := fadd32 (fmul32 b1 m) (fmul32 om1 g)
  let g2   := fmul32 g g
  let vNew := fadd32 (fmul32 b2 v) (fmul32 om2 g2)
  (mNew, vNew)

private theorem readD_storeVec32_disjoint (m : Memory) (base vl : Nat) (v : Nat → DWord) (p : Nat)
    (hp : p + 4 ≤ base ∨ base + 4 * vl ≤ p) :
    readD (storeVec32 m base vl v) p = readD m p := by
  unfold readD
  rw [storeVec32_outside _ _ (by omega), storeVec32_outside _ _ (by omega),
      storeVec32_outside _ _ (by omega), storeVec32_outside _ _ (by omega)]

theorem rvv_adamw_moments_correct (s : State)
    (hdmv : (s.readX a0).toNat + 4 * min (s.readX a3).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a3).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a3).toNat s.vlmax
    let pm := (s.readX a0).toNat
    let pv := (s.readX a1).toNat
    let pg := (s.readX a2).toNat
    let b1  := s.f fa0
    let om1 := s.f fa1
    let b2  := s.f fa2
    let om2 := s.f fa3
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      let r := adamwLaneRvv b1 om1 b2 om2
        (readD s.mem (pm + 4 * i)) (readD s.mem (pv + 4 * i)) (readD s.mem (pg + 4 * i))
      readD e.mem (pm + 4 * i) = r.1 ∧
      readD e.mem (pv + 4 * i) = r.2) ∧
    (∀ p : Nat,
      (p < pm ∨ pm + 4 * vl ≤ p) →
      (p < pv ∨ pv + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    adamwLaneRvv]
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
      simp only [State.readX, ha0, ha1, ha3, ↓reduceIte] at hdmv
      omega
    constructor
    · rw [readD_storeVec32_disjoint _ _ _ _ _ hdisj, readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2, v3, v4, v5, v6, v7]
    · rw [readD_storeVec32_same _ _ _ _ hi]
      simp [v0, v1, v2, v3, v4, v5, v6, v7]
  · intro p hpm hpv
    rw [storeVec32_outside _ _ hpv, storeVec32_outside _ _ hpm]

theorem rvv_adamw_moments_eq_neon (b1 om1 b2 om2 m v g : DWord) :
    adamwLaneRvv b1 om1 b2 om2 m v g =
      AsIf.AArch64.AdamWMomentsNEON.adamwLaneNeon b1 om1 b2 om2 m v g := rfl

/-- **13th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_adamw_moments_rvv_step` (70 B RISC-V RVV 1.0 VLA) ==
`as_if_adamw_moments_neon_loop` (80 B ARM64 NEON) ==
`as_if_adamw_moments16_avx512` (100 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_adamw_moments_equiv (b1 om1 b2 om2 m v g : DWord)
    (hb1  : b1.toNat % 0x80000000 < 0x7f800000)
    (hom1 : om1.toNat % 0x80000000 < 0x7f800000)
    (hb2  : b2.toNat % 0x80000000 < 0x7f800000)
    (hom2 : om2.toNat % 0x80000000 < 0x7f800000)
    (hm   : m.toNat % 0x80000000 < 0x7f800000)
    (hv   : v.toNat % 0x80000000 < 0x7f800000)
    (hg   : g.toNat % 0x80000000 < 0x7f800000)
    (h1   : (fmul32 b1 m).toNat % 0x80000000 < 0x7f800000)
    (h2   : (fmul32 om1 g).toNat % 0x80000000 < 0x7f800000)
    (hg2  : (fmul32 g g).toNat % 0x80000000 < 0x7f800000)
    (h3   : (fmul32 b2 v).toNat % 0x80000000 < 0x7f800000)
    (h4   : (fmul32 om2 (fmul32 g g)).toNat % 0x80000000 < 0x7f800000) :
    adamwLaneRvv b1 om1 b2 om2 m v g =
      AsIf.AArch64.AdamWMomentsNEON.adamwLaneNeon b1 om1 b2 om2 m v g ∧
    AsIf.AArch64.AdamWMomentsNEON.adamwLaneNeon b1 om1 b2 om2 m v g =
      AsIf.X86.AdamWMoments.adamwLaneX86 b1 om1 b2 om2 m v g :=
  ⟨rfl, AsIf.AArch64.AdamWMomentsNEON.neon_adamw_moments_eq_avx512 b1 om1 b2 om2 m v g
          hb1 hom1 hb2 hom2 hm hv hg h1 h2 hg2 h3 h4⟩

end AsIf.RISCV.AdamWMomentsRVV
