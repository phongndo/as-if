import AsIf.RISCV.ISA
import AsIf.AArch64.LayerNormNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 LayerNorm Pass-1 (Sum) & Pass-2 (Centered Variance)**
Verification (`AsIf.RISCV.LayerNormRVV`) + **4th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  - Pass 1 (Sum):      **`x86-64 AVX-512F (61 B) == ARM64 NEON (32 B) == RISC-V RVV 1.0 (22 B)`**
  - Pass 2 (Variance): **`x86-64 AVX-512F (91 B) == ARM64 NEON (40 B) == RISC-V RVV 1.0 (30 B)`**

1. Decodes all 22 raw ELF `.text` bytes of `as_if_layernorm_sum_rvv_step`
   (SHA-256 `40067c6cedd44470...`) and all 30 raw bytes of `as_if_layernorm_var_rvv_step`
   (SHA-256 `a76104abdc6395de...`) via `AsIf.RISCV.ISA.decodeBytes`.
2. Proves Vector-Length-Agnostic correctness (`rvv_layernorm_sum_correct`,
   `rvv_layernorm_var_correct`) for **every RVV hardware `vlmax`** (`VLEN = 128, 256, 512, …`)
   with full memory frame isolation outside `[acc, acc + 4*vl)` and LP64D ABI preservation.
3. Proves **`rvv_layernorm_sum_eq_neon`** (`rfl`), **`rvv_layernorm_var_eq_neon`** (`rfl`),
   **`three_isa_layernorm_sum_equiv`**, and **`three_isa_layernorm_var_equiv`**!
-/

namespace AsIf.RISCV.LayerNormRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 22-byte `.text` of `as_if_layernorm_sum_rvv_step` (`build/layernorm_rvv-riscv64.o`). -/
def bytesSum : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02,
    0x87, 0xe0, 0x05, 0x02, 0x57, 0x90, 0x00, 0x02,
    0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

/-- Exact 30-byte `.text` of `as_if_layernorm_var_rvv_step` (`build/layernorm_rvv-riscv64.o`). -/
def bytesVar : List Byte :=
  [ 0xd7, 0x72, 0x06, 0x0d, 0x07, 0x60, 0x05, 0x02,
    0x87, 0xe0, 0x05, 0x02, 0x57, 0x51, 0x05, 0x5e,
    0xd7, 0x10, 0x11, 0x0a, 0x57, 0x90, 0x10, 0xb2,
    0x27, 0x60, 0x05, 0x02, 0x82, 0x80 ]

private abbrev t0  : Reg  := ⟨5, by decide⟩
private abbrev a0  : Reg  := ⟨10, by decide⟩
private abbrev a1  : Reg  := ⟨11, by decide⟩
private abbrev a2  : Reg  := ⟨12, by decide⟩
private abbrev fa0 : FReg := ⟨10, by decide⟩
private abbrev v0  : VReg := ⟨0, by decide⟩
private abbrev v1  : VReg := ⟨1, by decide⟩
private abbrev v2  : VReg := ⟨2, by decide⟩

def opsSum : List Instr :=
  [ .vsetvliE32M1 t0 a2,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vfaddVv v0 v0 v1,
    .vse32 v0 a0,
    .ret ]

def opsVar : List Instr :=
  [ .vsetvliE32M1 t0 a2,
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vfmvVf v2 fa0,
    .vfsubVv v1 v1 v2,
    .vfmaccVv v0 v1 v1,
    .vse32 v0 a0,
    .ret ]

theorem decode_sum_ok : decodeBytes bytesSum = some opsSum := by decide +kernel
theorem decode_var_ok : decodeBytes bytesVar = some opsVar := by decide +kernel

def sumLaneRvv (acc x : DWord) : DWord := fadd32 acc x

def varLaneRvv (mu acc x : DWord) : DWord :=
  let d := fsub32 x mu
  fma32 d d acc

theorem rvv_layernorm_sum_correct (s : State) :
    let e := eval s opsSum
    let vl := min (s.readX a2).toNat s.vlmax
    let pA := (s.readX a0).toNat
    let pX := (s.readX a1).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl, readD e.mem (pA + 4 * i) =
      sumLaneRvv (readD s.mem (pA + 4 * i)) (readD s.mem (pX + 4 * i))) ∧
    (∀ p : Nat, (p < pA ∨ pA + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [opsSum, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    sumLaneRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1]
  · intro p hp
    exact storeVec32_outside _ _ hp

theorem rvv_layernorm_var_correct (s : State) :
    let e := eval s opsVar
    let vl := min (s.readX a2).toNat s.vlmax
    let pA := (s.readX a0).toNat
    let pX := (s.readX a1).toNat
    let mu := s.f fa0
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl, readD e.mem (pA + 4 * i) =
      varLaneRvv mu (readD s.mem (pA + 4 * i)) (readD s.mem (pX + 4 * i))) ∧
    (∀ p : Nat, (p < pA ∨ pA + 4 * vl ≤ p) → e.mem p = s.mem p) := by
  dsimp only
  simp only [opsVar, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    varLaneRvv]
  have ha0 : a0.val ≠ 0 := by decide
  have ha1 : a1.val ≠ 0 := by decide
  have ha2 : a2.val ≠ 0 := by decide
  have ht0 : t0.val ≠ 0 := by decide
  simp only [ha0, ha1, ha2, ht0, ↓reduceIte,
    show a0 ≠ t0 by decide, show a1 ≠ t0 by decide]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : r.val = 0
    · simp [hr0]
    · simp [hr0, hr]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2]
  · intro p hp
    exact storeVec32_outside _ _ hp

theorem rvv_layernorm_sum_eq_neon (acc x : DWord) :
    sumLaneRvv acc x = AsIf.AArch64.LayerNormNEON.sumLaneNeon acc x :=
  rfl

theorem rvv_layernorm_var_eq_neon (mu acc x : DWord) :
    varLaneRvv mu acc x = AsIf.AArch64.LayerNormNEON.varLaneNeon mu acc x :=
  rfl

/-- **3-ISA Raw-ELF `LayerNorm` Pass-1 Sum Equivalence Theorem**:
  - **x86-64 AVX-512F** (`AsIf.X86.LayerNorm.bytesSum32`, 61 B, live-pinned on AMD Zen 5)
  - **ARM64 NEON** (`AsIf.AArch64.LayerNormNEON.bytesSum`, 32 B, live-pinned on Apple M5 Pro)
  - **RISC-V RVV 1.0** (`AsIf.RISCV.LayerNormRVV.bytesSum`, 22 B, VLA for all `VLEN ≥ 128`) -/
theorem three_isa_layernorm_sum_equiv (acc x : DWord)
    (hacc : AsIf.AArch64.EFTDot2NEON.isFinite32 acc)
    (hx : AsIf.AArch64.EFTDot2NEON.isFinite32 x) :
    sumLaneRvv acc x = AsIf.AArch64.LayerNormNEON.sumLaneNeon acc x ∧
    AsIf.AArch64.LayerNormNEON.sumLaneNeon acc x =
      AsIf.X86.ISA.FloatOps.add32 acc x :=
  ⟨rfl, AsIf.AArch64.LayerNormNEON.neon_layernorm_sum_eq_avx512 acc x hacc hx⟩

/-- **3-ISA Raw-ELF `LayerNorm` Pass-2 Centered-Variance Equivalence Theorem**:
  - **x86-64 AVX-512F** (`AsIf.X86.LayerNorm.bytesVar32`, 91 B, live-pinned on AMD Zen 5)
  - **ARM64 NEON** (`AsIf.AArch64.LayerNormNEON.bytesVar`, 40 B, live-pinned on Apple M5 Pro)
  - **RISC-V RVV 1.0** (`AsIf.RISCV.LayerNormRVV.bytesVar`, 30 B, VLA for all `VLEN ≥ 128`) -/
theorem three_isa_layernorm_var_equiv (mu acc x : DWord)
    (hmu : AsIf.AArch64.EFTDot2NEON.isFinite32 mu)
    (hacc : AsIf.AArch64.EFTDot2NEON.isFinite32 acc)
    (hx : AsIf.AArch64.EFTDot2NEON.isFinite32 x)
    (hd : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 x mu)) :
    varLaneRvv mu acc x = AsIf.AArch64.LayerNormNEON.varLaneNeon mu acc x ∧
    AsIf.AArch64.LayerNormNEON.varLaneNeon mu acc x =
      AsIf.X86.ISA.FloatOps.fmadd32
        (AsIf.X86.ISA.FloatOps.sub32 x mu)
        (AsIf.X86.ISA.FloatOps.sub32 x mu)
        acc :=
  ⟨rfl, AsIf.AArch64.LayerNormNEON.neon_layernorm_var_eq_avx512 mu acc x hmu hacc hx hd⟩

end AsIf.RISCV.LayerNormRVV
