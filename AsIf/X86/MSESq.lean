import AsIf.X86.ISA.Semantics

/-!
Squared difference `(pred - target) * (pred - target)`, on 16 lanes: the 34
bytes of `as_if_mse_sq16_avx512` (`kernels/x86_64/mse_sq.S`).

Under the access and disjointness hypotheses of `mse_sq16_avx512_correct`, the
decoded bytes return under the System V contract, change memory only in the
output buffers and give the stated value in every lane.

`mse_sq_fma_breaks_zero_loss` records one input with `pred = target` where the
expanded FMA form is nonzero.
-/

namespace AsIf.X86.MSESq

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 34-byte `.text` section of `as_if_mse_sq16_avx512`
(`build/mse_sq-x86_64.o`,
SHA-256 `ffe44af2b990cfabecb8396a834342bc95498f87864452136b99b8e431d15256`). -/
def bytesMSESq16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc0,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .sub z0 k0 false z0 (.reg z1),
    .vfp32 .mul z0 k0 false z0 (.reg z0),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 34 bytes of `as_if_mse_sq16_avx512`. -/
theorem decode_mse_sq16 : decodeAt bytesMSESq16 0 = some (ops, .ret) := by
  decide +kernel

/-- `(pred - target)^2`, each operation rounded. -/
def mseSqX86 (pred target : DWord) : DWord :=
  let d := sub32 pred target
  mul32 d d

/-- For equal arguments the error is zero. The expanded square with FMAs gives
`2^-46` at `1 + 2^-23`. -/
theorem mse_sq_fma_breaks_zero_loss :
    let v : DWord := BitVec.ofNat 32 0x3f800001
    let negTwo : DWord := BitVec.ofNat 32 0xc0000000
    let unfused := mseSqX86 v v
    let fmaExp := fmadd32 v v (fmadd32 (mul32 negTwo v) v (mul32 v v))
    unfused = 0x00000000#32 ∧ fmaExp = 0x28800000#32 ∧ unfused ≠ fmaExp := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let out : ZVal := fun i =>
      mseSqX86
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, mseSqX86,
    k0, z0, z1, rdi, rsi, rdx]

/-- Modeled execution of the 34 bytes of `as_if_mse_sq16_avx512`: return
contract, memory frame and the value in every lane. -/
theorem mse_sq16_avx512_correct {p : Permissions} {s : Machine}
    (hp_out : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_p   : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_t   : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesMSESq16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          mseSqX86
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_p i, fun i _ => hp_t i, trivial, trivial,
      fun i _ => hp_out i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_mse_sq16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
  · intro a ha
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.MSESq
