import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Exps

/-!
The x86-64 code of `asif_exp2_df_core_regs` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_exp2_df_core_regs` in Contracts.lean:
`Span.Is (lo x) [(0, 0x4b800000), (0x80000000, 0xcb800000)]`. In numbers: from `-2^24` to `2^24`.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_exp2_df_core_regs

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_exp2_df_core_regs 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_exp2_df_core_regs X86.Calls32.asif_exp2_df_core_regs) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [asif_exp2_df_core, Exps.shift_index]

end asif_exp2_df_core_regs

end AsIf.X86.Machine32
