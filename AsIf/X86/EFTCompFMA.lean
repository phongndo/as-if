import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Ogita-Rump-Oishi `Dot2` Compensated Multiply-Accumulate**
(`AsIf.X86.EFTCompFMA`, `kernels/x86_64/eft_comp_fma.S`, 106 bytes,
SHA-256 `bf0713257542a19f...`), **34th Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 106 raw ELF `.text` bytes of `as_if_eft_comp_fma16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact two-buffer in-place memory frame preservation outside
   `[s_io, s_io + 64) ∪ [c_io, c_io + 64)`.
3. Exact per-lane Ogita-Rump-Oishi `Dot2` step across all 16 lanes:
   - `(p, pi)  = TwoProd(a[i], b[i])` via hardware FMA (`vmulps` + `vfmsub231ps`)
   - `(h, sig) = TwoSum(s[i], p)` via non-reassociated Knuth `TwoSum`
   - `s_out[i] = h`, `c_out[i] = c[i] + (pi + sig)`
4. **`compfma_standard_fma_loses_tail`**: constructive IEEE-754 proof at
   `s = 1.0f (0x3f800000)`, `c = 0.0f`, `a = b = 1 + 2^-23 (0x3f800001)` that
   standard `fma(a, b, s)` returns `2.0 + 2^-22 (0x40000001)` and discards the
   exact `+2^-46` tail completely, whereas `EFTCompFMA` preserves BOTH
   `s_out = 0x40000001` AND exact compensation `c_out = +2^-46 (0x28800000)`!
-/

namespace AsIf.X86.EFTCompFMA

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 106-byte `.text` section of `as_if_eft_comp_fma16_avx512`
(`build/eft_comp_fma-x86_64.o`,
SHA-256 `bf0713257542a19f1e3985d9f2ce1a535d6ae05576b90df0dcd2f380189c12dd`). -/
def bytesEFTCompFMA16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x09,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x17, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x1e,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe1, 0x62, 0xf1, 0x7c, 0x48, 0x28, 0xec,
    0x62, 0xf2, 0x7d, 0x48, 0xba, 0xe9, 0x62, 0xf1, 0x6c, 0x48, 0x58, 0xc4,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xca, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xf1,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd6, 0x62, 0xf1, 0x5c, 0x48, 0x5c, 0xe1,
    0x62, 0xf1, 0x6c, 0x48, 0x58, 0xd4, 0x62, 0xf1, 0x54, 0x48, 0x58, 0xea,
    0x62, 0xf1, 0x64, 0x48, 0x58, 0xdd, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x1e, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev z6 : ZReg := ⟨6, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdx),
    .vmovLoad32 z1 k0 false (addrOf rcx),
    .vmovLoad32 z2 k0 false (addrOf rdi),
    .vmovLoad32 z3 k0 false (addrOf rsi),
    .vfp32 .mul z4 k0 false z0 (.reg z1),
    .vmovReg32 z5 k0 false z4,
    .vfma32 .fmsub231 z5 k0 false z0 (.reg z1),
    .vfp32 .add z0 k0 false z2 (.reg z4),
    .vfp32 .sub z1 k0 false z0 (.reg z2),
    .vfp32 .sub z6 k0 false z0 (.reg z1),
    .vfp32 .sub z2 k0 false z2 (.reg z6),
    .vfp32 .sub z4 k0 false z4 (.reg z1),
    .vfp32 .add z2 k0 false z2 (.reg z4),
    .vfp32 .add z5 k0 false z5 (.reg z2),
    .vfp32 .add z3 k0 false z3 (.reg z5),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vmovStore32 (addrOf rsi) k0 z3,
    .vzeroupper ]

/-- Kernel-checked decoding of all 106 bytes of `as_if_eft_comp_fma16_avx512`. -/
theorem decode_eft_comp_fma16 : decodeAt bytesEFTCompFMA16 0 = some (ops, .ret) := by
  decide +kernel

/-- Primary sum accumulator output `h = fl(s + fl(a * b))` on x86-64 AVX-512F. -/
def compFmaSX86 (s a b : DWord) : DWord :=
  add32 s (mul32 a b)

/-- Compensated error accumulator output `c_out = c + (TwoProd_err(a,b) + TwoSum_err(s, fl(a*b)))`
on x86-64 AVX-512F. -/
def compFmaCX86 (s c a b : DWord) : DWord :=
  let p   := mul32 a b
  let pi  := fma32Lane .fmsub231 p a b
  let h   := add32 s p
  let v   := sub32 h s
  let s'  := sub32 h v
  let ds  := sub32 s s'
  let dp  := sub32 p v
  let sig := add32 ds dp
  add32 c (add32 pi sig)

/-- Constructive IEEE-754 proof that `EFTCompFMA` preserves exact 48-bit tails lost by standard FMA:
at `s = 1.0f`, `c = 0.0f`, `a = b = 1 + 2^-23 (0x3f800001)`, exact `s + a*b = 2 + 2^-22 + 2^-46`.
Standard `fma(a, b, s)` rounds to `0x40000001` (`2 + 2^-22`) and drops `+2^-46`, whereas
`EFTCompFMA` produces `s_out = 0x40000001` AND exact residual `c_out = 0x28800000` (`+2^-46`)! -/
theorem compfma_standard_fma_loses_tail :
    let one : DWord := BitVec.ofNat 32 0x3f800000
    let zero : DWord := BitVec.ofNat 32 0x00000000
    let a : DWord := BitVec.ofNat 32 0x3f800001
    compFmaSX86 one a a = 0x40000001#32 ∧
    compFmaCX86 one zero a a = 0x28800000#32 ∧
    fma32Lane .fmadd231 one a a = 0x40000001#32 ∧
    compFmaCX86 one zero a a ≠ 0x00000000#32 := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let vs : ZVal := fun i =>
      compFmaSX86
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    let vc : ZVal := fun i =>
      compFmaCX86
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat vs) (s.reg rsi).toNat vc := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM,
    compFmaSX86, compFmaCX86, k0, z0, z1, z2, z3, z4, z5, z6, rdi, rsi, rdx, rcx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_eft_comp_fma16_avx512` (106 B)**. -/
theorem eft_comp_fma16_avx512_correct {p : Permissions} {s : Machine}
    (hp_sr  : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_sw  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_cr  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_cw  : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_a   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_b   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_sc  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_ssp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_csp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesEFTCompFMA16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          compFmaSX86
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) =
          compFmaCX86
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_a i, fun i _ => hp_b i, fun i _ => hp_sr i, fun i _ => hp_cr i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hp_sw i, fun i _ => hp_cw i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_eft_comp_fma16 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd_csp, readLE_writeZMM_disjoint hd_ssp]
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

end AsIf.X86.EFTCompFMA
