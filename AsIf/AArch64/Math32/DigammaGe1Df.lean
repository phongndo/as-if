import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Bessel

/-!
The AArch64 code of `asif_digamma_ge1_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_digamma_ge1_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_lgamma_log_df_pos Math32.logCallA64]

set_option maxRecDepth 50000 in
lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_digamma_ge1_df 4000

set_option maxRecDepth 50000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_digamma_ge1_df AArch64.Calls32.asif_digamma_ge1_df) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x_hi, x_lo]
  word_cases [asif_digamma_ge1_df, asif_ibessel_eval_df, Bessel.quotient1, Bessel.quotient2,
    Bessel.quotient3, Bessel.quotient4, Bessel.quotient5, Bessel.quotient6]

end asif_digamma_ge1_df

end AsIf.AArch64.Machine32
