import AsIf.X86.ISA.Semantics

/-!
Linear combination `alpha * x + beta * y`, on 16 lanes: the 52 bytes of
`as_if_axpby16_avx512` (`kernels/x86_64/axpby.S`).

Under the access and disjointness hypotheses of `axpby16_avx512_correct`, the
decoded bytes return under the System V contract, change memory only in the
output buffers and give the stated value in every lane.

`axpby_fma_breaks_cancellation` records one input where contracting to an FMA
loses the cancellation of `a*x + a*(-x)`.
-/

namespace AsIf.X86.AXPBY

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 52-byte `.text` section of `as_if_axpby16_avx512`
(`build/axpby-x86_64.o`,
SHA-256 `3994fed548649b78bc55369f8742fec085e582090df19d923167f13f9be3a1ba`). -/
def bytesAXPBY16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x64, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev z3 : ZReg := ⟨3, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vbcst32Reg z3 k0 false z1,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .mul z0 k0 false z2 (.reg z0),
    .vfp32 .mul z1 k0 false z3 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 52 bytes of `as_if_axpby16_avx512`. -/
theorem decode_axpby16 : decodeAt bytesAXPBY16 0 = some (ops, .ret) := by
  decide +kernel

/-- `alpha * x + beta * y`, each operation rounded. -/
def axpbyX86 (alpha beta x y : DWord) : DWord :=
  add32 (mul32 alpha x) (mul32 beta y)

/-- With `a = x = 1 + 2^-23`, the rounded `a*x + a*(-x)` is zero. Fusing the first
product leaves `2^-46`. -/
theorem axpby_fma_breaks_cancellation :
    let a  : DWord := BitVec.ofNat 32 0x3f800001
    let nx : DWord := BitVec.ofNat 32 0xbf800001
    let unf := axpbyX86 a a a nx
    let fma := fmadd32 a a (mul32 a nx)
    unf = 0x00000000#32 ∧ fma = 0x28800000#32 ∧ unf ≠ fma := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let a : DWord := s.zmm z0 ⟨0, by decide⟩
    let b : DWord := s.zmm z1 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      axpbyX86 a b
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, axpbyX86,
    k0, z0, z1, z2, z3, rdi, rsi, rdx]

/-- Modeled execution of the 52 bytes of `as_if_axpby16_avx512`: return
contract, memory frame and the value in every lane. -/
theorem axpby16_avx512_correct {p : Permissions} {s : Machine}
    (hp_dst : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_x   : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_y   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesAXPBY16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          axpbyX86 (s.zmm z0 ⟨0, by decide⟩) (s.zmm z1 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, trivial, fun i _ => hp_x i, fun i _ => hp_y i,
      trivial, trivial, trivial, fun i _ => hp_dst i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_axpby16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
  · intro a hna
    show (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    show readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.AXPBY
