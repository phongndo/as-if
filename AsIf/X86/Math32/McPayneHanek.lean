import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.TrigPayne

/-!
The x86-64 code of `asif_mc_payne_hanek_regs` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_mc_payne_hanek_regs` in
Contracts.lean: `Span.Is (lo x) [(0x3c000000, 0x7fffffff), (0xbc000000, 0xffffffff)]`. In numbers:
`2^-7` or more, or `-2^-7` or less. An infinity or a NaN is allowed.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_payne_hanek_regs

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lift_program F (X64.cfg32 callees) X86.Calls32.asif_mc_payne_hanek_regs 4000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_mc_payne_hanek_regs X86.Calls32.asif_mc_payne_hanek_regs) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  refine TrigPayne.by_index (x := x) (by assumption) (fun e g => ?_) (fun e g => ?_)
    (fun e g => ?_) (fun e g => ?_) (fun e g => ?_)
  word_cases [asif_mc_payne_hanek, asif_df_fast2sum, ↓(TrigPayne.form_at e), (e), (g),
    TrigPayne.form, TrigPayne.ending, TrigPayne.word, TrigPayne.part_zero, BitVec.mul_zero,
    BitVec.zero_mul, Bool.true_beq, Bool.false_beq, beq_true, beq_false, TrigPayne.fraction_add1,
    TrigPayne.fraction_add2, TrigPayne.fraction_add3, TrigPayne.fraction_add4, TrigPayne.part]
  all_goals word_cases [asif_mc_payne_hanek, asif_df_fast2sum, ↓(TrigPayne.form_at e), (e), (g),
    TrigPayne.form, TrigPayne.ending, TrigPayne.word, TrigPayne.part_zero, BitVec.mul_zero,
    BitVec.zero_mul, Bool.true_beq, Bool.false_beq, beq_true, beq_false, TrigPayne.fraction_add1,
    TrigPayne.fraction_add2, TrigPayne.fraction_add3, TrigPayne.fraction_add4, TrigPayne.part]

end asif_mc_payne_hanek_regs

end AsIf.X86.Machine32
