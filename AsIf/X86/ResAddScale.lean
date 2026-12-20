import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Fused Pre-Norm Residual Add-and-Scale Verification**
(`AsIf.X86.ResAddScale`, `kernels/x86_64/res_add_scale.S`, 46 bytes,
SHA-256 `bba2e541c3c14099...`), **22nd Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 46 raw ELF `.text` bytes of `as_if_res_add_scale16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact memory frame preservation outside `[y, y+64) ∪ [r, r+64)`.
3. Exact per-lane pre-norm residual stream update and scaled output across all 16 lanes:
   - `r'[i] = add32 r[i] x[i]`
   - `y[i]  = mul32 r'[i] s`
4. **`res_add_scale_distributive_refutation`**: constructive IEEE-754 refutation proving
   that distributive fusion `(r * s) + (x * s)` diverges from `(r + x) * s` even for an
   exact integer scale `s = 3.0f` (`0x40c00001 ≠ 0x40c00000` at `r = 1.0f`, `x = 1 + 2^-23`).
-/

namespace AsIf.X86.ResAddScale

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 46-byte `.text` section of `as_if_res_add_scale16_avx512`
(`build/res_add_scale-x86_64.o`,
SHA-256 `bba2e541c3c14099187e73eec786c88bbfcb5014f915fd8f81f68110ae91130f`). -/
def bytesResAddScale16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rsi) k0 z0,
    .vfp32 .mul z0 k0 false z0 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 46 bytes of `as_if_res_add_scale16_avx512`. -/
theorem decode_res_add_scale16 : decodeAt bytesResAddScale16 0 = some (ops, .ret) := by
  decide +kernel

/-- Strictly-unfused per-lane Pre-Norm Residual Add-and-Scale on x86-64 AVX-512F:
returns `(r', y) = (add32 r x, mul32 (add32 r x) s)`. -/
def resAddScaleX86 (s r x : DWord) : DWord × DWord :=
  let r' := add32 r x
  (r', mul32 r' s)

/-- Constructive IEEE-754 refutation of distributive scaling `(r * s) + (x * s)`:
at `r = 1.0f (0x3f800000)`, `x = 1 + 2^-23 (0x3f800001)`, `s = 3.0f (0x40400000)`:
- Canonical `(r + x) * s` rounds `r + x` to even `2.0f` and produces `6.0f (0x40c00000)`.
- Distributed `(r * s) + (x * s)` produces `0x40c00001 ≠ 0x40c00000`! -/
theorem res_add_scale_distributive_refutation :
    let r : DWord := BitVec.ofNat 32 0x3f800000
    let x : DWord := BitVec.ofNat 32 0x3f800001
    let s : DWord := BitVec.ofNat 32 0x40400000
    let canonical   := (resAddScaleX86 s r x).2
    let distributed := add32 (mul32 r s) (mul32 x s)
    canonical = BitVec.ofNat 32 0x40c00000 ∧
    distributed = BitVec.ofNat 32 0x40c00001 ∧
    canonical ≠ distributed := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let sc : DWord := s.zmm z0 ⟨0, by decide⟩
    let vR : Fin 16 → DWord := fun i => readD s.mem ((s.reg rsi).toNat + 4 * i.val)
    let vX : Fin 16 → DWord := fun i => readD s.mem ((s.reg rdx).toNat + 4 * i.val)
    let outR : ZVal := fun i => (resAddScaleX86 sc (vR i) (vX i)).1
    let outY : ZVal := fun i => (resAddScaleX86 sc (vR i) (vX i)).2
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rsi).toNat outR) (s.reg rdi).toNat outY := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, resAddScaleX86,
    k0, z0, z1, z2, rdi, rsi, rdx]

private theorem readD_writeZMM_disjoint (m : Memory) {base a : Nat} (v : ZVal)
    (h : base + 64 ≤ a ∨ a + 4 ≤ base) :
    readD (writeZMM m base v) a = readD m a :=
  congrArg (BitVec.ofNat 32) (readLE_writeZMM_disjoint h)

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_res_add_scale16_avx512` (46 B)**. -/
theorem res_add_scale16_avx512_correct {p : Permissions} {s : Machine}
    (hp_y   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_rr  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_rw  : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_x   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd01   : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd0s   : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd1s   : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesResAddScale16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
            ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
            t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        let pair := resAddScaleX86 (s.zmm z0 ⟨0, by decide⟩)
          (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
          (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) = pair.1 ∧
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) = pair.2) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hp_rr i, fun i _ => hp_x i,
      trivial, fun i _ => hp_rw i, trivial, fun i _ => hp_y i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_res_add_scale16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd0s, readLE_writeZMM_disjoint hd1s]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hna0 hna1
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    have hi : i.val < 16 := i.isLt
    refine ⟨?_, ?_⟩
    · change readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM_disjoint _ _ (by omega), readD_writeZMM]
    · change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
      rw [hmem, readD_writeZMM]

end AsIf.X86.ResAddScale
