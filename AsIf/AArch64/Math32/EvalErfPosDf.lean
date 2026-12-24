import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Rows

/-!
The AArch64 code of `asif_eval_erf_pos_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_eval_erf_pos_df` in Contracts.lean:
`Span.Is (lo y) [(0, 0x4e7fffff), (0x80000000, 0xff800000)]`. In numbers: less than `2^30`, and no
NaN.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_eval_erf_pos_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_eval_erf_pos_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_eval_erf_pos_df AArch64.Calls32.asif_eval_erf_pos_df) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [y]
  word_cases [asif_eval_erf_pos_df, asif_df_2prod]

end asif_eval_erf_pos_df

end AsIf.AArch64.Machine32
