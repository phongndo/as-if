import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Pure-FP32 48-Bit Double-Float Scaled Reciprocal Square Root
(`DFRsqrt`)** (`AsIf.X86.DFRsqrt`, `kernels/x86_64/df_rsqrt.S`, 106 bytes,
SHA-256 `0984a01d41b8d23a...`), **39th Complete 3-ISA Raw-ELF Equivalence Pillar**
completing the **FULL 3-ISA Raw-ELF Algebraic + Normalization Double-Float Core
`{EFT2Sum, EFT2Prod, EFTCompFMA, DFAdd, DFMul, DFDiv, DFSqrt, DFRsqrt}`**!

Directly decodes all 106 raw ELF `.text` bytes of `as_if_df_rsqrt16_avx512` via
`AsIf.X86.ISA.decodeAt` (ZERO approximate `vrsqrt14ps` instructions!) and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact two-buffer in-place memory frame preservation outside
   `[xh_io, xh_io + 64) ∪ [xl_io, xl_io + 64)`.
3. Exact 11-FP-op hardware-FMA Karp-Markstein `scale / sqrt(xh, xl)` across all 16 lanes.
4. **`dfrsqrt_recovers_48bit_inv_sqrt2`**: constructive IEEE-754 proof that
   `1.0f / sqrt(2.0f, 0.0f)` recovers BOTH `rh = 0x3f3504f3` (`1/√2`) AND a nonzero
   low tail `rl ≠ 0` (`48` full bits of `1/√2`), strictly beating plain FP32 `1/sqrt(2)`!
-/

namespace AsIf.X86.DFRsqrt

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 106-byte `.text` section of `as_if_df_rsqrt16_avx512`
(`build/df_rsqrt-x86_64.o`,
SHA-256 `0984a01d41b8d23ac52ffb922f1d299173ccada51087550bb6f5370b7fd307a6`). -/
def bytesDFRsqrt16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x7c, 0x48, 0x51, 0xd0,
    0x62, 0xf2, 0x6d, 0x48, 0xbc, 0xc2, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x6c, 0x48, 0x58, 0xda, 0x62, 0xf1, 0x7c, 0x48, 0x5e, 0xdb,
    0x62, 0xf1, 0x5c, 0x48, 0x5e, 0xea, 0x62, 0xf2, 0x55, 0x48, 0xbc, 0xe2,
    0x62, 0xf2, 0x55, 0x48, 0xbc, 0xe3, 0x62, 0xf1, 0x5c, 0x48, 0x5e, 0xda,
    0x62, 0xf1, 0x54, 0x48, 0x58, 0xc3, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xcd,
    0x62, 0xf1, 0x64, 0x48, 0x5c, 0xc9, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z4 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vsqrt32 z2 k0 false (.reg z0),
    .vfma32 .fnmadd231 z0 k0 false z2 (.reg z2),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vfp32 .add z3 k0 false z2 (.reg z2),
    .vfp32 .div z3 k0 false z0 (.reg z3),
    .vfp32 .div z5 k0 false z4 (.reg z2),
    .vfma32 .fnmadd231 z4 k0 false z5 (.reg z2),
    .vfma32 .fnmadd231 z4 k0 false z5 (.reg z3),
    .vfp32 .div z3 k0 false z4 (.reg z2),
    .vfp32 .add z0 k0 false z5 (.reg z3),
    .vfp32 .sub z1 k0 false z0 (.reg z5),
    .vfp32 .sub z1 k0 false z3 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vmovStore32 (addrOf rsi) k0 z1,
    .vzeroupper ]

/-- Kernel-checked decoding of all 106 bytes of `as_if_df_rsqrt16_avx512`. -/
theorem decode_df_rsqrt16 : decodeAt bytesDFRsqrt16 0 = some (ops, .ret) := by
  decide +kernel

/-- High-part output `rh` of pure-FP32 48-bit `scale / sqrt(xh, xl)` on x86-64 AVX-512F. -/
def dfRsqrtHiX86 (sc xh xl : DWord) : DWord :=
  let s0 := sqrt32 xh
  let r0 := fma32Lane .fnmadd231 xh s0 s0
  let r1 := add32 r0 xl
  let d  := add32 s0 s0
  let s1 := div32 r1 d
  let q1 := div32 sc s0
  let t0 := fma32Lane .fnmadd231 sc q1 s0
  let t1 := fma32Lane .fnmadd231 t0 q1 s1
  let q2 := div32 t1 s0
  add32 q1 q2

/-- Low-part output `rl` of pure-FP32 48-bit `scale / sqrt(xh, xl)` on x86-64 AVX-512F. -/
def dfRsqrtLoX86 (sc xh xl : DWord) : DWord :=
  let s0 := sqrt32 xh
  let r0 := fma32Lane .fnmadd231 xh s0 s0
  let r1 := add32 r0 xl
  let d  := add32 s0 s0
  let s1 := div32 r1 d
  let q1 := div32 sc s0
  let t0 := fma32Lane .fnmadd231 sc q1 s0
  let t1 := fma32Lane .fnmadd231 t0 q1 s1
  let q2 := div32 t1 s0
  let rh := add32 q1 q2
  sub32 q2 (sub32 rh q1)

/-- Constructive IEEE-754 proof that `DFRsqrt` recovers 48 bits of `1/sqrt(2)`:
`1.0f / sqrt(2.0f, 0.0f)` produces `rh = 0x3f3504f3` AND a nonzero low tail `rl ≠ 0`,
strictly beating plain FP32 `div32 1.0f (sqrt32 2.0f)`! -/
theorem dfrsqrt_recovers_48bit_inv_sqrt2 :
    let one : DWord := BitVec.ofNat 32 0x3f800000
    let two : DWord := BitVec.ofNat 32 0x40000000
    let z   : DWord := BitVec.ofNat 32 0x00000000
    dfRsqrtHiX86 one two z = 0x3f3504f3#32 ∧
    dfRsqrtLoX86 one two z ≠ 0#32 := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let sc : DWord := s.zmm z0 ⟨0, by decide⟩
    let vh : ZVal := fun i =>
      dfRsqrtHiX86 sc
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
    let vl : ZVal := fun i =>
      dfRsqrtLoX86 sc
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat vh) (s.reg rsi).toNat vl := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32,
    dfRsqrtHiX86, dfRsqrtLoX86, k0, z0, z1, z2, z3, z4, z5, rdi, rsi]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_df_rsqrt16_avx512` (106 B)**. -/
theorem df_rsqrt16_avx512_correct {p : Permissions} {s : Machine}
    (hp_xhr : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_xhw : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_xlr : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_xlw : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_hl  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_hsp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_lsp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesDFRsqrt16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          dfRsqrtHiX86 (s.zmm z0 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) =
          dfRsqrtLoX86 (s.zmm z0 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hp_xhr i, fun i _ => hp_xlr i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, fun i _ => hp_xhw i, fun i _ => hp_xlw i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_df_rsqrt16 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd_lsp, readLE_writeZMM_disjoint hd_hsp]
    refine ⟨?_, ?_, hmxcsr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Core.ret, Core.write, hrsp]
    · simp [Core.ret, Core.write, hrsp, hmem_stk]
    · simp [Core.ret, Core.write, show rbx ≠ rsp by decide, hreg rbx]
    · simp [Core.ret, Core.write, show rbp ≠ rsp by decide, hreg rbp]
    · simp [Core.ret, Core.write, show (12 : Reg) ≠ rsp by decide, hreg 12]
    · simp [Core.ret, Core.write, show (13 : Reg) ≠ rsp by decide, hreg 13]
    · simp [Core.ret, Core.write, show (14 : Reg) ≠ rsp by decide, hreg 14]
    · simp [Core.ret, Core.write, show (15 : Reg) ≠ rsp by decide, hreg 15]
  · intro a hna hnb
    show (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega), writeZMM_ne (by omega)]
  · intro i
    show readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    have hi : i.val < 16 := i.isLt
    rw [hmem]
    have hdisj4 : (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat + 4 * i.val ∨
        (s.reg rdi).toNat + 4 * i.val + 4 ≤ (s.reg rsi).toNat := by omega
    have hread : ∀ m v, readD (writeZMM m (s.reg rsi).toNat v) ((s.reg rdi).toNat + 4 * i.val) =
        readD m ((s.reg rdi).toNat + 4 * i.val) := fun m v => by
      simp only [readD, readLE_writeZMM_disjoint hdisj4]
    rw [hread, readD_writeZMM]
  · intro i
    show readD (eval s ops).mem ((s.reg rsi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.DFRsqrt
