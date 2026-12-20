import AsIf.RISCV.ISA
import AsIf.AArch64.CFGLerpNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused Deterministic Diffusion CFG / Exact Lerp**
(`AsIf.RISCV.CFGLerpRVV`, `kernels/riscv/cfg_lerp_rvv.S`, 34 bytes,
SHA-256 `370bee7886cbb3a2...`) + **20th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (46 B) == ARM64 NEON (44 B) == RISC-V RVV 1.0 VLA (34 B)`**
-/

namespace AsIf.RISCV.CFGLerpRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 34-byte `.text` of `as_if_cfg_lerp_rvv_step`
(`build/cfg_lerp_rvv-riscv64.o`,
SHA-256 `370bee7886cbb3a2513c836c26e4f9cd03af5dd262053927efeb49a219fbbde0`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x51, 0x05, 0x5e, 0xd7, 0x10, 0x10, 0x0a, 0xd7, 0x90, 0x20, 0x92,
    0x57, 0x90, 0x00, 0x02, 0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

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
    .vfsubVv v1 v1 v0,
    .vfmulVv v1 v2 v1,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def cfgLerpLaneRvv (w u c : DWord) : DWord :=
  fadd32 u (fmul32 w (fsub32 c u))

theorem rvv_cfg_lerp_correct (s : State) :
    let e := eval s ops
    let vl   := min (s.readX a3).toNat s.vlmax
    let pdst := (s.readX a0).toNat
    let pu   := (s.readX a1).toNat
    let pc   := (s.readX a2).toNat
    let w    := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pdst + 4 * i) =
        cfgLerpLaneRvv w (readD s.mem (pu + 4 * i)) (readD s.mem (pc + 4 * i))) ∧
    (∀ p : Nat, (p < pdst ∨ pdst + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    cfgLerpLaneRvv]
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

theorem rvv_cfg_lerp_eq_neon (w u c : DWord) :
    cfgLerpLaneRvv w u c =
      AsIf.AArch64.CFGLerpNEON.cfgLerpLaneNeon w u c := rfl

/-- **20th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_cfg_lerp_rvv_step` (34 B RISC-V RVV 1.0 VLA) ==
`as_if_cfg_lerp_neon_loop` (44 B ARM64 NEON) ==
`as_if_cfg_lerp16_avx512` (46 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs! -/
theorem three_isa_cfg_lerp_equiv (w u c : DWord)
    (hw : w.toNat % 0x80000000 < 0x7f800000)
    (hu : u.toNat % 0x80000000 < 0x7f800000)
    (hc : c.toNat % 0x80000000 < 0x7f800000)
    (hd : (fsub32 c u).toNat % 0x80000000 < 0x7f800000)
    (hp : (fmul32 w (fsub32 c u)).toNat % 0x80000000 < 0x7f800000) :
    cfgLerpLaneRvv w u c =
      AsIf.AArch64.CFGLerpNEON.cfgLerpLaneNeon w u c ∧
    AsIf.AArch64.CFGLerpNEON.cfgLerpLaneNeon w u c =
      AsIf.X86.CFGLerp.cfgLerpLaneX86 w u c :=
  ⟨rfl, AsIf.AArch64.CFGLerpNEON.neon_cfg_lerp_eq_avx512 w u c hw hu hc hd hp⟩

end AsIf.RISCV.CFGLerpRVV
