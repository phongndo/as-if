import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Rows
import AsIf.Machine.Math32.Erf

/-!
The AArch64 code of `asif_eval_erfcx_pos_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_eval_erfcx_pos_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_df_div AArch64.Calls32.asif_df_div]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_eval_erfcx_pos_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_eval_erfcx_pos_df AArch64.Calls32.asif_eval_erfcx_pos_df) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [y]
  word_cases [asif_eval_erfcx_pos_df, asif_df_2prod, asif_df_2sum, ↑Erf.closedInt,
    ↑Erf.closedUInt, ↑Erf.closedAdd, ↑Erf.closedSub]

end asif_eval_erfcx_pos_df

end AsIf.AArch64.Machine32
