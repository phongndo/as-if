import AsIf.X86.Scalar
import AsIf.Kernels.BF16Correct

namespace AsIf.X86.BF16Scalar

open Scalar

def bytes : Code :=
  [0x89, 0xf8, 0xc1, 0xe8, 0x10, 0x83, 0xc8, 0x40, 0x89, 0xfa,
   0x0f, 0xba, 0xe7, 0x10, 0x81, 0xd2, 0xff, 0x7f, 0x00, 0x00,
   0xc1, 0xea, 0x10, 0x81, 0xe7, 0xff, 0xff, 0xff, 0x7f,
   0x81, 0xff, 0x00, 0x00, 0x80, 0x7f, 0x0f, 0x46, 0xc2, 0xc3]

def ops : List Op :=
  [.mov rax rdi, .shr rax 16, .orImm rax 0x40,
   .mov rdx rdi, .bt rdi 16, .adc rdx 0x7fff, .shr rdx 16,
   .andImm rdi 0x7fffffff, .cmp rdi 0x7f800000, .cmovbe rax rdx]

theorem decoded : decode bytes = some ops := by decide +kernel

private def answer (x : DWord) : DWord :=
  let mag := x &&& 0x7fffffff
  if decide (mag.toNat < (0x7f800000 : DWord).toNat) || mag == 0x7f800000 then
    BitVec.ofNat 32 (x.toNat + 0x7fff + (x.toNat.testBit 16).toNat) >>> 16
  else (x >>> 16) ||| 0x40

private theorem answer_eq (x : DWord) : (answer x).toNat = BF16.spec x := by
  have mag : (x &&& 0x7fffffff).toNat = x.toNat % 0x80000000 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 31
  have parity : (x.toNat.testBit 16).toNat = x.toNat / 65536 % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    change (decide (x.toNat / 65536 % 2 = 1)).toNat = _
    by_cases h : x.toNat / 65536 % 2 = 1
    · simp [h]
    · simp [h]; omega
  rw [← BF16.biasShift_eq_spec]
  simp only [answer, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_eq,
    mag, show (0x7f800000 : DWord).toNat = 0x7f800000 from rfl, BF16.biasShift]
  split
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, parity]
    split <;> first | rfl | omega
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    split <;> first | rfl | omega

private theorem execute (s : Core) :
    ((ops.foldl step s).ret.reg rax) = (answer (s.low rdi)).setWidth 64 := by
  simp [ops, step, result, Core.write32, Core.write, Core.ret, Core.low,
    rax, rdi, rdx, rsp, answer, -BitVec.setWidth_ushiftRight]

/-- The 39-byte scalar routine on an arbitrary initial state. Only the
low 32 bits of RDI feed the answer. No assumptions on flags, upper bits,
other registers, MXCSR, memory contents or initial RIP. -/
theorem correct (s : Core) :
    ∃ t, run bytes s = some t ∧ (t.reg rax).toNat = BF16.spec (s.low rdi) ∧
      Returns s t ∧ t.mem = s.mem := by
  refine ⟨(ops.foldl step s).ret, ?_, ?_, ?_, rfl⟩
  · rw [run, decoded]; rfl
  · rw [execute, BitVec.toNat_setWidth_of_le (by decide), answer_eq]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end AsIf.X86.BF16Scalar
