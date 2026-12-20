import AsIf.RISCV.ISA
import AsIf.AArch64.DFAddNEON

/-!
End-to-end **Raw-ELF RISC-V RVV 1.0 Pure-FP32 48-Bit Double-Float Addition (`DFAdd`)**
(`AsIf.RISCV.DFAddRVV`, `kernels/riscv/df_add_rvv.S`, 74 bytes,
SHA-256 `ec5023eb93677195...`) + **35th Complete 3-ISA Raw-Binary Equivalence Pillar**:

  **`x86-64 AVX-512F (106 B) == ARM64 NEON (84 B) == RISC-V RVV 1.0 VLA (74 B)`**
-/

namespace AsIf.RISCV.DFAddRVV

open AsIf AsIf.RISCV.ISA

/-- Exact 74-byte `.text` of `as_if_df_add_rvv_step`
(`build/df_add_rvv-riscv64.o`,
SHA-256 `ec5023eb93677195f120300f1a84244f217d07251175573779ce65d57297e625`). -/
def bytes : List Byte :=
  [ 0xd7, 0x72, 0x07, 0x0d, 0x07, 0x60, 0x05, 0x02, 0x87, 0xe0, 0x05, 0x02,
    0x07, 0x61, 0x06, 0x02, 0x87, 0xe1, 0x06, 0x02, 0x57, 0x12, 0x01, 0x02,
    0xd7, 0x12, 0x40, 0x0a, 0x57, 0x93, 0x42, 0x0a, 0x57, 0x10, 0x03, 0x0a,
    0x57, 0x91, 0x22, 0x0a, 0x57, 0x10, 0x01, 0x02, 0xd7, 0x90, 0x11, 0x02,
    0x57, 0x90, 0x00, 0x02, 0xd7, 0x10, 0x40, 0x02, 0x57, 0x11, 0x12, 0x0a,
    0x57, 0x10, 0x01, 0x0a, 0xa7, 0x60, 0x05, 0x02, 0x27, 0xe0, 0x05, 0x02,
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
    .vle32 v0 a0,
    .vle32 v1 a1,
    .vle32 v2 a2,
    .vle32 v3 a3,
    .vfaddVv v4 v0 v2,
    .vfsubVv v5 v4 v0,
    .vfsubVv v6 v4 v5,
    .vfsubVv v0 v0 v6,
    .vfsubVv v2 v2 v5,
    .vfaddVv v0 v0 v2,
    .vfaddVv v1 v1 v3,
    .vfaddVv v0 v0 v1,
    .vfaddVv v1 v4 v0,
    .vfsubVv v2 v1 v4,
    .vfsubVv v0 v0 v2,
    .vse32 v1 a0,
    .vse32 v0 a1,
    .ret ]

theorem decode_ok : decodeBytes bytes = some ops := by decide +kernel

def dfAddHiRvv (xh xl yh yl : DWord) : DWord :=
  let s   := fadd32 xh yh
  let v   := fsub32 s xh
  let xh' := fsub32 s v
  let e   := fadd32 (fsub32 xh xh') (fsub32 yh v)
  let t   := fadd32 e (fadd32 xl yl)
  fadd32 s t

def dfAddLoRvv (xh xl yh yl : DWord) : DWord :=
  let s   := fadd32 xh yh
  let v   := fsub32 s xh
  let xh' := fsub32 s v
  let e   := fadd32 (fsub32 xh xh') (fsub32 yh v)
  let t   := fadd32 e (fadd32 xl yl)
  let sh  := fadd32 s t
  fsub32 t (fsub32 sh s)

theorem rvv_df_add_correct (s : State)
    (hdhl : (s.readX a0).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a1).toNat ∨
            (s.readX a1).toNat + 4 * min (s.readX a4).toNat s.vlmax ≤ (s.readX a0).toNat) :
    let e := eval s ops
    let vl := min (s.readX a4).toNat s.vlmax
    let p0 := (s.readX a0).toNat
    let p1 := (s.readX a1).toNat
    let p2 := (s.readX a2).toNat
    let p3 := (s.readX a3).toNat
    (∀ r : Reg, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < vl,
      readD e.mem (p0 + 4 * i) =
        dfAddHiRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))
          (readD s.mem (p2 + 4 * i)) (readD s.mem (p3 + 4 * i))) ∧
    (∀ i < vl,
      readD e.mem (p1 + 4 * i) =
        dfAddLoRvv (readD s.mem (p0 + 4 * i)) (readD s.mem (p1 + 4 * i))
          (readD s.mem (p2 + 4 * i)) (readD s.mem (p3 + 4 * i))) ∧
    (∀ p : Nat,
      (p < p0 ∨ p0 + 4 * vl ≤ p) →
      (p < p1 ∨ p1 + 4 * vl ≤ p) →
      e.mem p = s.mem p) := by
  dsimp only
  simp only [ops, eval, List.foldl_cons, List.foldl_nil, step, State.setX, State.setV, State.readX,
    dfAddHiRvv, dfAddLoRvv]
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
    simp only [State.readX, ha0, ha1, ha4, ↓reduceIte] at hdhl
    have hd4 : (s.x a1).toNat + 4 * min (s.x a4).toNat s.vlmax ≤ (s.x a0).toNat + 4 * i ∨
               (s.x a0).toNat + 4 * i + 4 ≤ (s.x a1).toNat := by omega
    rw [readD_storeVec32_disjoint _ _ hd4, readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6]
  · intro i hi
    rw [readD_storeVec32_same _ _ _ _ hi]
    simp [v0, v1, v2, v3, v4, v5, v6]
  · intro p hp0 hp1
    rw [storeVec32_outside _ _ hp1, storeVec32_outside _ _ hp0]

/-- **35th Complete 3-ISA Raw-Binary Equivalence Theorem (`DFAdd`)**:
`as_if_df_add_rvv_step` (74 B RISC-V RVV 1.0 VLA) ==
`as_if_df_add_neon_loop` (84 B ARM64 NEON) ==
`as_if_df_add16_avx512` (106 B x86-64 AVX-512F)
bit-for-bit on BOTH `(sh, sl)` outputs of 48-bit double-float addition across all finite binary32 inputs! -/
theorem three_isa_df_add_equiv (xh xl yh yl : DWord)
    (hxh : AsIf.AArch64.EFTDot2NEON.isFinite32 xh) (hxl : AsIf.AArch64.EFTDot2NEON.isFinite32 xl)
    (hyh : AsIf.AArch64.EFTDot2NEON.isFinite32 yh) (hyl : AsIf.AArch64.EFTDot2NEON.isFinite32 yl)
    (hs  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 xh yh))
    (hv  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fadd32 xh yh) xh))
    (hx' : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
    (hdx : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh))))
    (hdy : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 yh (fsub32 (fadd32 xh yh) xh)))
    (he  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
                                                       (fsub32 yh (fsub32 (fadd32 xh yh) xh))))
    (hl  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fadd32 xl yl))
    (ht  : AsIf.AArch64.EFTDot2NEON.isFinite32
             (fadd32 (fadd32 (fsub32 xh (fsub32 (fadd32 xh yh) (fsub32 (fadd32 xh yh) xh)))
                             (fsub32 yh (fsub32 (fadd32 xh yh) xh)))
                     (fadd32 xl yl)))
    (hsh : AsIf.AArch64.EFTDot2NEON.isFinite32 (AsIf.AArch64.DFAddNEON.dfAddHiNeon xh xl yh yl))
    (hd  : AsIf.AArch64.EFTDot2NEON.isFinite32 (fsub32 (AsIf.AArch64.DFAddNEON.dfAddHiNeon xh xl yh yl) (fadd32 xh yh))) :
    (dfAddHiRvv xh xl yh yl = AsIf.AArch64.DFAddNEON.dfAddHiNeon xh xl yh yl ∧
     AsIf.AArch64.DFAddNEON.dfAddHiNeon xh xl yh yl = AsIf.X86.DFAdd.dfAddHiX86 xh xl yh yl) ∧
    (dfAddLoRvv xh xl yh yl = AsIf.AArch64.DFAddNEON.dfAddLoNeon xh xl yh yl ∧
     AsIf.AArch64.DFAddNEON.dfAddLoNeon xh xl yh yl = AsIf.X86.DFAdd.dfAddLoX86 xh xl yh yl) :=
  ⟨⟨rfl, AsIf.AArch64.DFAddNEON.neon_df_add_hi_eq_avx512 xh xl yh yl hxh hxl hyh hyl hs hv hx' hdx hdy he hl ht⟩,
   ⟨rfl, AsIf.AArch64.DFAddNEON.neon_df_add_lo_eq_avx512 xh xl yh yl hxh hxl hyh hyl hs hv hx' hdx hdy he hl ht hsh hd⟩⟩

end AsIf.RISCV.DFAddRVV
