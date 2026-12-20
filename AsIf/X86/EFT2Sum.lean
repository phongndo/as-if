import AsIf.X86.PairKernel

/-!
Knuth TwoSum on AVX-512, 16 independent lanes. This module relates the
instruction bytes to a sequence of rounded operations. The numerical
proof and its precise overflow exception are in TwoSumExecution.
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

/-- A witness against replacing the residual by zero under strict semantics.
This does not check what any particular compiler emits. -/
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
    PairKernel.Evaluates s (eval s ops) twoSumSX86 twoSumEX86 := by
  simp [PairKernel.Evaluates, ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM,
    twoSumSX86, twoSumEX86, k0, z0, z1, z2, z3, z4, rdi, rsi, rdx, rcx]

/-- Execution and output frame for the 64-byte AVX-512 function. -/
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
    PairKernel.Executes p bytesEFT2Sum16 s twoSumSX86 twoSumEX86 := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_a i, fun i _ => hp_b i, trivial, trivial, trivial, trivial, trivial,
      trivial, fun i _ => hp_s i, fun i _ => hp_e i, trivial, trivial⟩
  exact PairKernel.run decode_eft_twosum16 hsafe (eval_ops_summary s) hpstk hd_se hd_ssp hd_esp

end AsIf.X86.EFT2Sum
