import AsIf.X86.ISA.Semantics

/-!
Softmax cross-entropy backward step `(p - y) * scale`, on 16 lanes: the 40
bytes of `as_if_ce_bwd16_avx512` (`kernels/x86_64/ce_bwd.S`).

Under the access and disjointness hypotheses of `ce_bwd16_avx512_correct`, the
decoded bytes return under the System V contract, change memory only in the
output buffers and give the stated value in every lane.

`ce_bwd_fma_breaks_zero_loss` records one input with `p = y` where
distributing over an FMA gives a nonzero gradient.
-/

namespace AsIf.X86.CrossEntropyBwd

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 40-byte `.text` section of `as_if_ce_bwd16_avx512`
(`build/ce_bwd-x86_64.o`,
SHA-256 `82d4f23511025e1004ad9002e8bbe4645372ec7d4ada03a350fe6c2e7b08a81a`). -/
def bytesCEBwd16 : Code :=
  [ 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc2, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev z2 : ZReg := ⟨2, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vbcst32Reg z2 k0 false z0,
    .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .sub z0 k0 false z0 (.reg z1),
    .vfp32 .mul z0 k0 false z0 (.reg z2),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_ce_bwd16_avx512`. -/
theorem decode_ce_bwd16 : decodeAt bytesCEBwd16 0 = some (ops, .ret) := by
  decide +kernel

/-- `(p - y) * scale`, each operation rounded. -/
def ceBwdX86 (scale p y : DWord) : DWord :=
  mul32 (sub32 p y) scale

/-- With `p = y = scale = 1 + 2^-23` the gradient is zero. The distributed fused
form gives `2^-46`. -/
theorem ce_bwd_fma_breaks_zero_loss :
    let v : DWord := BitVec.ofNat 32 0x3f800001
    let unfused := ceBwdX86 v v v
    let fmaGrad := fmadd32 v v (mul32 v v ^^^ 0x80000000#32)
    unfused = 0x00000000#32 ∧ fmaGrad = 0x28800000#32 ∧ unfused ≠ fmaGrad := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let scale : DWord := s.zmm z0 ⟨0, by decide⟩
    let out : ZVal := fun i =>
      ceBwdX86 scale
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, ZVal.broadcast32, ceBwdX86,
    k0, z0, z1, z2, rdi, rsi, rdx]

/-- Modeled execution of the 40 bytes of `as_if_ce_bwd16_avx512`: return
contract, memory frame and the value in every lane. -/
theorem ce_bwd16_avx512_correct {p : Permissions} {s : Machine}
    (hp_dx : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_p  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_y  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk : p.stack (s.reg rsp).toNat)
    (hdisj : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
             (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesCEBwd16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          ceBwdX86 (s.zmm z0 ⟨0, by decide⟩)
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨trivial, fun i _ => hp_p i, fun i _ => hp_y i, trivial, trivial,
      fun i _ => hp_dx i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_ce_bwd16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
  · intro a hnd
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.CrossEntropyBwd
