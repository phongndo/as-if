import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Logs
import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.Scales
import AsIf.Machine.Math32.ExpRules
import AsIf.Machine.Math32.LogitFacts

/-!
The x86-64 code of `as_if_logitf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_logitf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_lgamma_log_df_pos Math32.logCallX64,
  C.asif_lgamma_log1p_df X86.Calls32.asif_lgamma_log1p_df]

set_option maxRecDepth 1500 in
set_option maxHeartbeats 1000000 in
lift_program F (X64.cfg32 callees) X86.Calls32.as_if_logitf_cr 4000

set_option maxRecDepth 1500 in
set_option maxHeartbeats 1000000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_logitf_cr X86.Calls32.as_if_logitf_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  refine ExpFacts.by_half (a := x) (fun range => ?_) fun range => ?_
  word_cases [as_if_logitf_cr, asif_df_2sum, asif_df_2prod, ASIF_BLOOM1_LOGIT, ASIF_BLOOM2_LOGIT,
    ↑Exps.scaleNumber, ↑Exps.quotient]
  all_goals try by_span
  word_cases [as_if_logitf_cr, asif_df_2sum, asif_df_2prod, ASIF_BLOOM1_LOGIT, ASIF_BLOOM2_LOGIT,
    ↑Exps.scaleNumber, ↑Exps.quotient]
  all_goals try by_span

end as_if_logitf_cr

end AsIf.X86.Machine32
