import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Rows
import AsIf.Machine.Math32.Erf

/-!
The x86-64 code of `asif_eval_erfcx_pos_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_eval_erfcx_pos_df

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_eval_erfcx_pos_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_eval_erfcx_pos_df X86.Calls32.asif_eval_erfcx_pos_df) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [y]
  word_cases [asif_eval_erfcx_pos_df, asif_df_2prod, asif_df_2sum, ↑Erf.closedInt,
    ↑Erf.closedUInt, ↑Erf.closedAdd, ↑Erf.closedSub]

end asif_eval_erfcx_pos_df

end AsIf.X86.Machine32
