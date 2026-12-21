import AsIf.X86.ISA.Semantics

/-!
Double-word binary32 multiplication, on 16 lanes: the 88 bytes of
`as_if_df_mul16_avx512` (`kernels/x86_64/df_mul.S`).

Under the access and disjointness hypotheses of `df_mul16_avx512_correct`, the
decoded bytes return under the System V contract, change memory only in the
output buffers and give the stated value in every lane.

`dfmul_recovers_48bit_product` records one input whose low word carries bits
that a binary32 multiply drops.
-/

namespace AsIf.X86.DFMul

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 88-byte `.text` section of `as_if_df_mul16_avx512`
(`build/df_mul-x86_64.o`,
SHA-256 `75c96c137de1bc6e12d67882ec57ebdacbc5aa3c37a972bf44741289392a4bcd`). -/
def bytesDFMul16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xe2, 0x62, 0xf1, 0x7c, 0x48, 0x28, 0xec,
    0x62, 0xf2, 0x7d, 0x48, 0xba, 0xea, 0x62, 0xf2, 0x7d, 0x48, 0xb8, 0xeb,
    0x62, 0xf2, 0x75, 0x48, 0xb8, 0xea, 0x62, 0xf1, 0x5c, 0x48, 0x58, 0xc5,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xcc, 0x62, 0xf1, 0x54, 0x48, 0x5c, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0e,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev z4 : ZReg := ⟨4, by decide⟩
private abbrev z5 : ZReg := ⟨5, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vmovLoad32 z2 k0 false (addrOf rdx),
    .vmovLoad32 z3 k0 false (addrOf rcx),
    .vfp32 .mul z4 k0 false z0 (.reg z2),
    .vmovReg32 z5 k0 false z4,
    .vfma32 .fmsub231 z5 k0 false z0 (.reg z2),
    .vfma32 .fmadd231 z5 k0 false z0 (.reg z3),
    .vfma32 .fmadd231 z5 k0 false z1 (.reg z2),
    .vfp32 .add z0 k0 false z4 (.reg z5),
    .vfp32 .sub z1 k0 false z0 (.reg z4),
    .vfp32 .sub z1 k0 false z5 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vmovStore32 (addrOf rsi) k0 z1,
    .vzeroupper ]

/-- Kernel-checked decoding of all 88 bytes of `as_if_df_mul16_avx512`. -/
theorem decode_df_mul16 : decodeAt bytesDFMul16 0 = some (ops, .ret) := by
  decide +kernel

/-- High word of the product of two double-word values. -/
def dfMulHiX86 (xh xl yh yl : DWord) : DWord :=
  let p  := mul32 xh yh
  let e0 := fma32Lane .fmsub231 p xh yh
  let e1 := fma32Lane .fmadd231 e0 xh yl
  let e2 := fma32Lane .fmadd231 e1 xl yh
  add32 p e2

/-- Low word of the product of two double-word values. -/
def dfMulLoX86 (xh xl yh yl : DWord) : DWord :=
  let p  := mul32 xh yh
  let e0 := fma32Lane .fmsub231 p xh yh
  let e1 := fma32Lane .fmadd231 e0 xh yl
  let e2 := fma32Lane .fmadd231 e1 xl yh
  let ph := add32 p e2
  sub32 e2 (sub32 ph p)

/-- For `(1 + 2^-23, 2^-45) * (1 + 2^-23, 0)` the low word is `0x29400001`. It
holds the cross term `xl * yh`, which TwoProd of the high words omits. -/
theorem dfmul_recovers_48bit_product :
    let a  : DWord := BitVec.ofNat 32 0x3f800001
    let xl : DWord := BitVec.ofNat 32 0x29000000
    let z  : DWord := BitVec.ofNat 32 0x00000000
    dfMulHiX86 a xl a z = 0x3f800002#32 ∧
    dfMulLoX86 a xl a z = 0x29400001#32 ∧
    mul32 a a = 0x3f800002#32 ∧
    fma32Lane .fmsub231 (mul32 a a) a a = 0x28800000#32 ∧
    dfMulLoX86 a xl a z ≠ fma32Lane .fmsub231 (mul32 a a) a a := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let vh : ZVal := fun i =>
      dfMulHiX86
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    let vl : ZVal := fun i =>
      dfMulLoX86
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM (writeZMM s.mem (s.reg rdi).toNat vh) (s.reg rsi).toNat vl := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM,
    dfMulHiX86, dfMulLoX86, k0, z0, z1, z2, z3, z4, z5, rdi, rsi, rdx, rcx]

/-- Modeled execution of the 88 bytes of `as_if_df_mul16_avx512`: return
contract, memory frame and the value in every lane. -/
theorem df_mul16_avx512_correct {p : Permissions} {s : Machine}
    (hp_xhr : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_xhw : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_xlr : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_xlw : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_yh  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_yl  : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_hl  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_hsp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_lsp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesDFMul16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          dfMulHiX86
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) =
          dfMulLoX86
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_xhr i, fun i _ => hp_xlr i, fun i _ => hp_yh i, fun i _ => hp_yl i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hp_xhw i, fun i _ => hp_xlw i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_df_mul16 hsafe hstk', ?_, ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hd_lsp, readLE_writeZMM_disjoint hd_hsp]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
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

end AsIf.X86.DFMul
