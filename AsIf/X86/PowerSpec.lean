import AsIf.X86.ISA.Semantics

/-!
Squared magnitude `re * re + im * im`, on 16 lanes: the 40 bytes of
`as_if_power_spec16_avx512` (`kernels/x86_64/power_spec.S`).

Under the access and disjointness hypotheses of `power_spec16_avx512_correct`,
the decoded bytes return under the System V contract, change memory only in
the output buffers and give the stated value in every lane.

`power_spec_fma_breaks_swap_symmetry` records one input where contracting to
an FMA makes the result depend on the operand order.
-/

namespace AsIf.X86.PowerSpec

open AsIf AsIf.X86 AsIf.X86.ISA AsIf.X86.ISA.FloatOps

/-- Exact 40-byte `.text` section of `as_if_power_spec16_avx512`
(`build/power_spec-x86_64.o`,
SHA-256 `bc421154b24781f1fe136b3d832dbdc1ec92ead7d88aef84985ddb8ccecabba4`). -/
def bytesPowerSpec16 : Code :=
  [ 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc0, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3 ]

private abbrev z0 : ZReg := ⟨0, by decide⟩
private abbrev z1 : ZReg := ⟨1, by decide⟩
private abbrev k0 : KReg := ⟨0, by decide⟩
private def addrOf (r : Reg) : Addr := ⟨some r, none, 0⟩

private def ops : List Instr :=
  [ .vmovLoad32 z0 k0 false (addrOf rsi),
    .vmovLoad32 z1 k0 false (addrOf rdx),
    .vfp32 .mul z0 k0 false z0 (.reg z0),
    .vfp32 .mul z1 k0 false z1 (.reg z1),
    .vfp32 .add z0 k0 false z0 (.reg z1),
    .vmovStore32 (addrOf rdi) k0 z0,
    .vzeroupper ]

/-- Kernel-checked decoding of all 40 bytes of `as_if_power_spec16_avx512`. -/
theorem decode_power_spec16 : decodeAt bytesPowerSpec16 0 = some (ops, .ret) := by
  decide +kernel

/-- `re * re + im * im`, each operation rounded. -/
def powerSpecX86 (re im : DWord) : DWord :=
  add32 (mul32 re re) (mul32 im im)

/-- The lane function gives the same result with `re` and `im` exchanged. With one
product fused the two results differ here. -/
theorem power_spec_fma_breaks_swap_symmetry :
    let re : DWord := BitVec.ofNat 32 0x3f800b52
    let im : DWord := BitVec.ofNat 32 0x3f800000
    let u1 := powerSpecX86 re im
    let u2 := powerSpecX86 im re
    let f1 := fmadd32 re re (mul32 im im)
    let f2 := fmadd32 im im (mul32 re re)
    u1 = 0x40000b52#32 ∧ u1 = u2 ∧ f1 = 0x40000b53#32 ∧ f2 = 0x40000b52#32 ∧ f1 ≠ f2 := by
  decide +kernel

private theorem evalAddr_addrOf (s : Machine) (r : Reg) : evalAddr s (addrOf r) = s.reg r := by
  simp [evalAddr, addrOf]

private theorem eval_ops_summary (s : Machine) :
    let e := eval s ops
    let out : ZVal := fun i =>
      powerSpecX86
        (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
        (readD s.mem ((s.reg rdx).toNat + 4 * i.val))
    (∀ reg : Reg, e.reg reg = s.reg reg) ∧
    e.mxcsr = s.mxcsr ∧
    e.mem = writeZMM s.mem (s.reg rdi).toNat out := by
  dsimp only
  simp [ops, eval, ISA.step, evalAddr_addrOf, evalVecSrc, applyMask32, maskActive,
    fpBin32, writeZMMMasked32, writeZMM, Machine.putZMM, powerSpecX86,
    k0, z0, z1, rdi, rsi, rdx]

/-- Modeled execution of the 40 bytes of `as_if_power_spec16_avx512`: return
contract, memory frame and the value in every lane. -/
theorem power_spec16_avx512_correct {p : Permissions} {s : Machine}
    (hp_out : ∀ i : Fin 16, p.write ((s.reg rdi).toNat + 4 * i.val) 4)
    (hp_re  : ∀ i : Fin 16, p.read  ((s.reg rsi).toNat + 4 * i.val) 4)
    (hp_im  : ∀ i : Fin 16, p.read  ((s.reg rdx).toNat + 4 * i.val) 4)
    (hpstk  : p.stack (s.reg rsp).toNat)
    (hdisj  : (s.reg rdi).toNat + 64 ≤ (s.reg rsp).toNat ∨
              (s.reg rsp).toNat + 8 ≤ (s.reg rdi).toNat) :
    ∃ t, ISA.Run p bytesPowerSpec16 0 s t ∧
      Returns s.toCore t.toCore ∧
      (∀ a, ¬ ((s.reg rdi).toNat ≤ a ∧ a < (s.reg rdi).toNat + 64) →
        t.mem a = s.mem a) ∧
      (∀ i : Fin 16,
        readD t.mem ((s.reg rdi).toNat + 4 * i.val) =
          powerSpecX86
            (readD s.mem ((s.reg rsi).toNat + 4 * i.val))
            (readD s.mem ((s.reg rdx).toNat + 4 * i.val))) := by
  have hsafe : Safe p s ops := by
    simp only [ops, Safe, Allowed, AllowedSrc, evalAddr_addrOf, ISA.step, maskActive,
      putZMM_reg, ↓reduceIte]
    exact ⟨fun i _ => hp_re i, fun i _ => hp_im i, trivial, trivial, trivial,
      fun i _ => hp_out i, trivial, trivial⟩
  have ⟨hreg, hmxcsr, hmem⟩ := eval_ops_summary s
  have hrsp : (eval s ops).reg rsp = s.reg rsp := hreg rsp
  have hstk' : p.stack ((eval s ops).reg rsp).toNat := by rwa [hrsp]
  refine ⟨(eval s ops).ret,
    ISA.Run.ret decode_power_spec16 hsafe hstk', ?_, ?_, ?_⟩
  · have hmem_stk : readLE (eval s ops).mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
      rw [hmem, readLE_writeZMM_disjoint hdisj]
    exact returns_of_eval (fun r _ => hreg r) hmxcsr hmem_stk
  · intro a ha
    change (eval s ops).mem a = s.mem a
    rw [hmem, writeZMM_ne (by omega)]
  · intro i
    change readD (eval s ops).mem ((s.reg rdi).toNat + 4 * i.val) = _
    rw [hmem, readD_writeZMM]

end AsIf.X86.PowerSpec
