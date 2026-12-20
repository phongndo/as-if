import AsIf.X86.PairKernel

/-! AVX-512DQ magnitude ordering with two packed comparisons. -/

namespace AsIf.X86.AbsTwoSum
open ISA ISA.FloatOps

def bytes : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x02, 0x62, 0xf1, 0x7c, 0x48,
    0x10, 0x09, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xd1, 0x62, 0xf3,
    0x7d, 0x48, 0x50, 0xd9, 0x07, 0x62, 0xf3, 0x7d, 0x48, 0x50,
    0xe1, 0x06, 0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xdb, 0x62, 0xf1,
    0x5c, 0x48, 0x5c, 0xc3, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x17,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x06, 0xc5, 0xf8, 0x77, 0xc3 ]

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
    .vrangeAbs32 true z3 z0 z1,
    .vrangeAbs32 false z4 z0 z1,
    .vfp32 .sub z3 k0 false z2 (.reg z3),
    .vfp32 .sub z0 k0 false z4 (.reg z3),
    .vmovStore32 (addrOf rdi) k0 z2,
    .vmovStore32 (addrOf rsi) k0 z0,
    .vzeroupper ]

theorem decode : decodeAt bytes 0 = some (ops, .ret) := by
  decide +kernel

def error (a b : DWord) : DWord :=
  sub32 (rangeAbs32 false a b) (sub32 (add32 a b) (rangeAbs32 true a b))

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    PairKernel.Evaluates s (eval s ops) add32 error := by
  simp [PairKernel.Evaluates, ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM,
    add32, error, k0, z0, z1, z2, z3, z4, rdi, rsi, rdx, rcx]

theorem execute {p : Permissions} {s : Machine}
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
    PairKernel.Executes p bytes s add32 error := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_a i, fun i _ => hp_b i, trivial, trivial, trivial, trivial,
      trivial, fun i _ => hp_s i, fun i _ => hp_e i, trivial, trivial⟩
  exact PairKernel.run decode hsafe (eval_ops_summary s) hpstk hd_se hd_ssp hd_esp

end AsIf.X86.AbsTwoSum
