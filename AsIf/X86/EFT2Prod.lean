import AsIf.X86.PairKernel

/-!
TwoProd on AVX-512F. Decode 46 bytes and derive two rounded operations
per lane. Whether the FMA stores an exact product error depends on the
grid and magnitude of the input product.
-/

namespace AsIf.X86.EFT2Prod

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 46-byte `.text` section of `as_if_eft_twoprod16_avx512`
(`build/eft_twoprod-x86_64.o`,
SHA-256 `294288e17366db4a1e93d58e6885f15d88eaa2e7b5aeb940224104c67b92de58`). -/
def bytesEFT2Prod16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1,
    0x7c, 0x48, 0x10, 0x09, 0x62, 0xf1, 0x7c, 0x48,
    0x59, 0xd1, 0x62, 0xf1, 0x7c, 0x48, 0x28, 0xda,
    0x62, 0xf2, 0x7d, 0x48, 0xba, 0xd9, 0x62, 0xf1,
    0x7c, 0x48, 0x11, 0x17, 0x62, 0xf1, 0x7c, 0x48,
    0x11, 0x1e, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdx),
    .vmovLoad32 z1 k0 false (addrOf rcx),
    .vfp32 .mul z2 k0 false z0 (.reg z1),
    .vmovReg32 z3 k0 false z2,
    .vfma32 .fmsub231 z3 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z2,
    .vmovStore32 (addrOf rsi) k0 z3,
    .vzeroupper ]

/-- Kernel-checked decoding of all 46 bytes of `as_if_eft_twoprod16_avx512`. -/
theorem decode_eft_twoprod16 : decodeAt bytesEFT2Prod16 0 = some (ops, .ret) := by
  decide +kernel

/-- Rounded product output `p = fl(a * b)` of FMA `TwoProd` on x86-64 AVX-512F. -/
def twoProdPX86 (a b : DWord) : DWord := mul32 a b

/-- Exact rounding-error output `e = fma(a, b, -fl(a * b))` of FMA `TwoProd` on x86-64 AVX-512F. -/
def twoProdEX86 (a b : DWord) : DWord :=
  fma32Lane .fmsub231 (mul32 a b) a b

/-- Constructive IEEE-754 proof that hardware FMA is essential for `TwoProd`:
at `a = b = 1 + 2^-23` (`0x3f800001`), exact `(1 + 2^-23)^2 = 1 + 2^-22 + 2^-46`.
`p = mul32 a b = 0x3f800002`, and exact hardware-FMA `e = fma(a, b, -p) = 0x28800000` (`+2^-46`),
whereas unfused `sub32 (mul32 a b) p` collapses to `0x00000000`, losing 100% of the product error! -/
theorem twoprod_unfused_destroys_error :
    let a : DWord := BitVec.ofNat 32 0x3f800001
    twoProdPX86 a a = 0x3f800002#32 ∧
    twoProdEX86 a a = 0x28800000#32 ∧
    sub32 (mul32 a a) (twoProdPX86 a a) = 0x00000000#32 ∧
    twoProdEX86 a a ≠ 0x00000000#32 := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    PairKernel.Evaluates s (eval s ops) twoProdPX86 twoProdEX86 := by
  simp [PairKernel.Evaluates, ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM,
    twoProdPX86, twoProdEX86, k0, z0, z1, z2, z3, rdi, rsi, rdx, rcx]

/-- Modeled execution and output frame for the 46-byte function. -/
theorem eft_twoprod16_avx512_correct {p : Permissions} {s : Machine}
    (hp_p   : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_e   : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_a   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_b   : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_pe  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_psp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_esp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    PairKernel.Executes p bytesEFT2Prod16 s twoProdPX86 twoProdEX86 := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_a i, fun i _ => hp_b i, trivial, trivial, trivial,
      fun i _ => hp_p i, fun i _ => hp_e i, trivial, trivial⟩
  exact PairKernel.run decode_eft_twoprod16 hsafe (eval_ops_summary s) hpstk hd_pe hd_psp hd_esp

end AsIf.X86.EFT2Prod
