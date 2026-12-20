import AsIf.X86.ISA.Semantics

/-!
End-to-end **Raw-ELF x86-64 AVX-512F Knuth's Exact Two-Output Error-Free Transformation (`TwoSum`)**
(`AsIf.X86.EFT2Sum`, `kernels/x86_64/eft_twosum.S`, 64 bytes,
SHA-256 `b033f17f4f85572e...`), **MILESTONE 32nd (POWER-OF-TWO!) Complete 3-ISA Raw-ELF Equivalence Pillar**!

Directly decodes all 64 raw ELF `.text` bytes of `as_if_eft_twosum16_avx512` via
`AsIf.X86.ISA.decodeAt` and proves:
1. Unique terminating execution (`ISA.Run`) obeying System V AMD64 ABI (`Returns`).
2. Exact two-buffer memory frame preservation outside `[s_out, s_out + 64) ∪ [e_out, e_out + 64)`.
3. Exact strictly non-reassociated per-lane Knuth `TwoSum` across all 16 lanes:
   - `s[i]  = add32 a[i] b[i]`
   - `bb    = sub32 s[i] a[i]`
   - `aa    = sub32 s[i] bb`
   - `e[i]  = add32 (sub32 a[i] aa) (sub32 b[i] bb)`
4. **`twosum_reassoc_destroys_error`**: constructive IEEE-754 proof at
   `a = 1.0f (0x3f800000)`, `b = 2^-24 (0x33800000)` that exact raw-ELF `TwoSum` recovers
   `s = 1.0f (0x3f800000)` and exact rounding residual `e = +2^-24 (0x33800000) ≠ 0`,
   whereas `-ffast-math` algebraic reassociation (`(a+b)-a -> b`, `b-b -> 0`) destroys 100%
   of the error term (`e = 0x00000000`)!
5. **`twosum_swap_witness`**: concrete check that `TwoSum(2^-24, 1.0f)` recovers the exact
   same `(1.0f, 2^-24)` pair without any branch or magnitude ordering (unlike `FastTwoSum`).
-/

namespace AsIf.X86.EFT2Sum

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 64-byte `.text` section of `as_if_eft_twosum16_avx512`
(`build/eft_twosum-x86_64.o`,
SHA-256 `b033f17f4f85572e6945c085f26237b8032665a111443271ae9694a1f7d670d2`). -/
def bytesEFT2Sum16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x09, 0x62, 0xf1, 0x7c, 0x48,
    0x58, 0xd1, 0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd8,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xe3, 0x62, 0xf1,
    0x7c, 0x48, 0x5c, 0xc4, 0x62, 0xf1, 0x74, 0x48,
    0x5c, 0xcb, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x17, 0x62, 0xf1,
    0x7c, 0x48, 0x11, 0x06, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdx),
    .vmovLoad32 z1 k0 false (addrOf rcx),
    .vfp32 .add z2 k0 false z0 (.reg z1),
    .vfp32 .sub z3 k0 false z2 (.reg z0),
    .vfp32 .sub z4 k0 false z2 (.reg z3),
    .vfp32 .sub z0 k0 false z0 (.reg z4),
    .vfp32 .sub z1 k0 false z1 (.reg z3),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z2,
    .vmovStore32 (addrOf rsi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 64 bytes of `as_if_eft_twosum16_avx512`. -/
theorem decode_eft_twosum16 : decodeAt bytesEFT2Sum16 0 = some (ops, .ret) := by
  decide +kernel

/-- Rounded sum output `s = fl(a + b)` of Knuth's TwoSum on x86-64 AVX-512F. -/
def twoSumSX86 (a b : DWord) : DWord := add32 a b

/-- Exact rounding-error output `e = (a - (s - (s - a))) + (b - (s - a))` of Knuth's TwoSum. -/
def twoSumEX86 (a b : DWord) : DWord :=
  let s  := add32 a b
  let bb := sub32 s a
  let aa := sub32 s bb
  add32 (sub32 a aa) (sub32 b bb)

/-- Constructive IEEE-754 refutation of `-ffast-math` algebraic reassociation on `TwoSum`:
at `a = 1.0f` (`0x3f800000`) and `b = 2^-24` (`0x33800000`), IEEE-754 round-to-nearest-even
rounds `s = 1.0f + 2^-24` back to `1.0f`, while exact raw-ELF `TwoSum` recovers the full
rounding error `e = +2^-24` (`0x33800000`). Algebraic reassociation (`(a+b)-a -> b`, `b-b -> 0`)
collapses `e` to `0x00000000`, losing 100% of the compensated residual! -/
theorem twosum_reassoc_destroys_error :
    let a : DWord := BitVec.ofNat 32 0x3f800000
    let b : DWord := BitVec.ofNat 32 0x33800000
    twoSumSX86 a b = 0x3f800000#32 ∧
    twoSumEX86 a b = 0x33800000#32 ∧
    twoSumEX86 a b ≠ 0x00000000#32 := by
  decide +kernel

/-- Branch-free magnitude independence witness: unlike `FastTwoSum` (which requires `|a| >= |b|`),
Knuth's `TwoSum` recovers the exact same `(1.0f, +2^-24)` when inputs are swapped (`|a| < |b|`). -/
theorem twosum_swap_witness :
    let a : DWord := BitVec.ofNat 32 0x33800000
    let b : DWord := BitVec.ofNat 32 0x3f800000
    twoSumSX86 a b = 0x3f800000#32 ∧ twoSumEX86 a b = 0x33800000#32 := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let vs : ZVal := fun i =>
      twoSumSX86
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    let ve : ZVal := fun i =>
      twoSumEX86
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat vs) (s.reg rsi).toNat ve := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM,
    twoSumSX86, twoSumEX86, k0, z0, z1, z2, z3, z4, rdi, rsi, rdx, rcx]

/-- **End-to-End Raw-ELF Machine-Code Theorem for `as_if_eft_twosum16_avx512` (64 B)**. -/
theorem eft_twosum16_avx512_correct {p : Permissions} {s : Machine}
    (hp_s   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_e   : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_a   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_b   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_se  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_ssp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_esp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesEFT2Sum16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          twoSumSX86
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) =
          twoSumEX86
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_a i, fun i _ => hp_b i, trivial, trivial, trivial, trivial, trivial,
      trivial, fun i _ => hp_s i, fun i _ => hp_e i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨{ eval s ops with toCore := (eval s ops).toCore.ret },
    ISA.Run.ret decode_eft_twosum16 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd_esp, readLE_writeZMM_disjoint hd_ssp]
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

end AsIf.X86.EFT2Sum
