import AsIf.RISCV.ISA
import AsIf.AArch64.MSESqNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Strictly-Unfused MSE / L2 Squared-Error**
(`AsIf.RISCV.MSESqRVV`, `kernels/riscv/mse_sq_rvv.S`, 26 bytes,
SHA-256 `224fa3377c275ae8...`) + **28th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (34 B) == ARM64 NEON (36 B) == RISC-V RVV 1.0 VLA (26 B)`**
-/

namespace AsIf.RISCV.MSESqRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 26-byte `.text` of `as_if_mse_sq_rvv_step`
(`build/mse_sq_rvv-riscv64.o`,
SHA-256 `224fa3377c275ae8e6699142677165a8524d0a374383291e7b81db58023da0aa`). -/
def bytes : List Byte :=
  [ 0xd7, 0xf2, 0x06, 0x0d, 0x07, 0xe0, 0x05, 0x02, 0x87, 0x60, 0x06, 0x02,
    0x57, 0x90, 0x00, 0x0a, 0x57, 0x10, 0x00, 0x92, 0x27, 0x60, 0x05, 0x02,
    0x82, 0x80 ]

private abbrev t0 : Reg  := ⟨5, by decide⟩
private abbrev a0 : Reg  := ⟨10, by decide⟩
private abbrev a1 : Reg  := ⟨11, by decide⟩
private abbrev a2 : Reg  := ⟨12, by decide⟩
private abbrev a3 : Reg  := ⟨13, by decide⟩
private abbrev v0 : VReg := ⟨0, by decide⟩
private abbrev v1 : VReg := ⟨1, by decide⟩

def ops : List Instr :=
  [ .vsetvliE32M1 t0 a3,
    .vle32 v0 a1,
    .vle32 v1 a2,
    .vfsubVv v0 v0 v1,
    .vfmulVv v0 v0 v0,
    .vse32 v0 a0,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def mseSqRvv (pred target : DWord) : DWord :=
  let d := fsub32 pred target
  fmul32 d d

theorem rvv_mse_sq_correct (s : State) :
    let e := eval s ops
    let vl   := min (s.readX a3).toNat s.vlmax
    let pout := (s.readX a0).toNat
    let pp   := (s.readX a1).toNat
    let pt   := (s.readX a2).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (pout + 4 * i) =
        mseSqRvv
          (readD s.mem (pp + 4 * i))
          (readD s.mem (pt + 4 * i))) ∧
    (∀ p : Nat, (p < pout ∨ pout + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    mseSqRvv]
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
    simp [v0, v1]
  · intro p hp
    rw [storeVec32_outside _ _ hp]

theorem rvv_mse_sq_eq_neon (pred target : DWord) :
    mseSqRvv pred target = AsIf.AArch64.MSESqNEON.mseSqNeon pred target := rfl

/-- **28th Complete 3-ISA Raw-Binary Equivalence Theorem**:
`as_if_mse_sq_rvv_step` (26 B RISC-V RVV 1.0 VLA) ==
`as_if_mse_sq_neon_loop` (36 B ARM64 NEON) ==
`as_if_mse_sq16_avx512` (34 B x86-64 AVX-512F)
bit-for-bit across all finite non-overflowing binary32 inputs, preserving exact
zero-MSE-loss invariance (`+0.0f` vs algebraic FMA `+2^-46 = 0x28800000`!)! -/
theorem three_isa_mse_sq_equiv (pred target : DWord)
    (hp : AsIf.AArch64.EFTDot2NEON.isFinite32 pred)
    (ht : AsIf.AArch64.EFTDot2NEON.isFinite32 target)
    (hd : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 pred target)) :
    mseSqRvv pred target = AsIf.AArch64.MSESqNEON.mseSqNeon pred target ∧
    AsIf.AArch64.MSESqNEON.mseSqNeon pred target =
      AsIf.X86.MSESq.mseSqX86 pred target :=
  ⟨rfl, AsIf.AArch64.MSESqNEON.neon_mse_sq_eq_avx512 pred target hp ht hd⟩

end AsIf.RISCV.MSESqRVV
