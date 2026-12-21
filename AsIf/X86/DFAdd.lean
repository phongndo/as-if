import AsIf.X86.ISA.Semantics

/-!
Double-word binary32 addition, on 16 lanes: the 106 bytes of
`as_if_df_add16_avx512` (`kernels/x86_64/df_add.S`).

Under the access and disjointness hypotheses of `df_add16_avx512_correct`, the
decoded bytes return under the System V contract, change memory only in the
output buffers and give the stated value in every lane.

`dfadd_recovers_48bit_precision` records one input whose low word carries bits
that a binary32 add drops.
-/

namespace AsIf.X86.DFAdd

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 106-byte `.text` section of `as_if_df_add16_avx512`
(`build/df_add-x86_64.o`,
SHA-256 `ad973bbd58568de38c58e1c9bc129477f84a39715e837327c55a076b38b9c0c2`). -/
def bytesDFAdd16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x19,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xe2, 0x62, 0xf1, 0x5c, 0x48, 0x5c, 0xe8,
    0x62, 0xf1, 0x5c, 0x48, 0x5c, 0xf5, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc6,
    0x62, 0xf1, 0x6c, 0x48, 0x5c, 0xd5, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc2,
    0x62, 0xf1, 0x74, 0x48, 0x58, 0xcb, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x5c, 0x48, 0x58, 0xc8, 0x62, 0xf1, 0x74, 0x48, 0x5c, 0xd4,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc2, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x0f,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x06, 0xc5, 0xf8, 0x77, 0xc3 ]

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
  [ .vmovLoad32 z0 k0 false (addrOf rdi),
    .vmovLoad32 z1 k0 false (addrOf rsi),
    .vmovLoad32 z2 k0 false (addrOf rdx),
    .vmovLoad32 z3 k0 false (addrOf rcx),
    .vfp32 .add z4 k0 false z0 (.reg z2),
    .vfp32 .sub z5 k0 false z4 (.reg z0),
    .vfp32 .sub z6 k0 false z4 (.reg z5),
    .vfp32 .sub z0 k0 false z0 (.reg z6),
    .vfp32 .sub z2 k0 false z2 (.reg z5),
    .vfp32 .add z0 k0 false z0 (.reg z2),
    .vfp32 .add z1 k0 false z1 (.reg z3),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vfp32 .add z1 k0 false z4 (.reg z0),
    .vfp32 .sub z2 k0 false z1 (.reg z4),
    .vfp32 .sub z0 k0 false z0 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z1,
    .vmovStore32 (addrOf rsi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 106 bytes of `as_if_df_add16_avx512`. -/
theorem decode_df_add16 : decodeAt bytesDFAdd16 0 = some (ops, .ret) := by
  decide +kernel

/-- High word of the sum of two double-word values. -/
def dfAddHiX86 (xh xl yh yl : DWord) : DWord :=
  let s   := add32 xh yh
  let v   := sub32 s xh
  let xh' := sub32 s v
  let e   := add32 (sub32 xh xh') (sub32 yh v)
  let t   := add32 e (add32 xl yl)
  add32 s t

/-- Low word of the sum of two double-word values. -/
def dfAddLoX86 (xh xl yh yl : DWord) : DWord :=
  let s   := add32 xh yh
  let v   := sub32 s xh
  let xh' := sub32 s v
  let e   := add32 (sub32 xh xh') (sub32 yh v)
  let t   := add32 e (add32 xl yl)
  let sh  := add32 s t
  sub32 t (sub32 sh s)

/-- For `(1, 2^-45) + (2^-24, 0)` the high word is `1 + 2^-23` and the low word
`-2^-24 + 2^-45`. The binary32 sum of the high words is 1. -/
theorem dfadd_recovers_48bit_precision :
    let xh : DWord := BitVec.ofNat 32 0x3f800000
    let xl : DWord := BitVec.ofNat 32 0x29000000
    let yh : DWord := BitVec.ofNat 32 0x33800000
    let yl : DWord := BitVec.ofNat 32 0x00000000
    dfAddHiX86 xh xl yh yl = 0x3f800001#32 ∧
    dfAddLoX86 xh xl yh yl = 0xb37ffff8#32 ∧
    add32 xh yh = 0x3f800000#32 ∧
    dfAddHiX86 xh xl yh yl ≠ add32 xh yh := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let vh : ZVal := fun i =>
      dfAddHiX86
        (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
        (readD s.mem ((s.reg rcx).toNat + 4 * i.val))
    let vl : ZVal := fun i =>
      dfAddLoX86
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
    dfAddHiX86, dfAddLoX86, k0, z0, z1, z2, z3, z4, z5, z6, rdi, rsi, rdx, rcx]

/-- Modeled execution of the 106 bytes of `as_if_df_add16_avx512`: return
contract, memory frame and the value in every lane. -/
theorem df_add16_avx512_correct {p : Permissions} {s : Machine}
    (hp_hr  : ∀ i : Fin 16, p.read  ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_hw  : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_lr  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_lw  : ∀ i : Fin 16, p.write ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_yh  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hp_yl  : ∀ i : Fin 16, p.read  ((s.reg rcx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hd_hl  : (s.reg rdi).toNat + 64 ≤ (s.reg rsi).toNat ∨
              (s.reg rsi).toNat + 64 ≤ (s.reg rdi).toNat)
    (hd_hsp : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat)
    (hd_lsp : (s.reg rsi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rsi).toNat) :
    ∃ t, ISA.Run p bytesDFAdd16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a,
        ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        ¬ ((s.reg rsi).toNat ≤ a ∧ a < (s.reg rsi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          dfAddHiX86
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rsi).toNat + 4 * i.val) =
          dfAddLoX86
            (readD s.mem ((s.reg rdi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
            (readD s.mem ((s.reg rcx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_hr i, fun i _ => hp_lr i, fun i _ => hp_yh i, fun i _ => hp_yl i,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun i _ => hp_hw i, fun i _ => hp_lw i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_df_add16 hsafe hstk', ?_, ?_, ?_, ?_⟩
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

end AsIf.X86.DFAdd
