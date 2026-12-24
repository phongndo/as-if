import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.Scales
import AsIf.Machine.Math32.ExpRules
import AsIf.Machine.Math32.ExpMiddle
import AsIf.Machine.Math32.ScaleFacts
import AsIf.Machine.Math32.ErfFacts

/-!
The AArch64 code of `as_if_logndtrf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_logndtrf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs,
  C.asif_log_df AArch64.Calls32.asif_log_df,
  C.asif_eval_erf_pos_df AArch64.Calls32.asif_eval_erf_pos_df,
  C.asif_eval_erfcx_pos_df AArch64.Calls32.asif_eval_erfcx_pos_df,
  C.asif_lgamma_log1p_df AArch64.Calls32.asif_lgamma_log1p_df]

lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_logndtrf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_logndtrf_cr AArch64.Calls32.as_if_logndtrf_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_logndtrf_cr, asif_df_2prod, ExpFacts.neg_scale, Exps.neg_hi, Exps.neg_lo,
    ↑Exps.scaleNumber, ↑Exps.quotient]
  all_goals first
    | by_span
    | refine Span.Is.number (S := [(0, 0x7f7fffff), (0x80000000,
    0xff7fffff)]) ?_ (by decide +kernel)
      by_span

end as_if_logndtrf_cr

end AsIf.AArch64.Machine32
