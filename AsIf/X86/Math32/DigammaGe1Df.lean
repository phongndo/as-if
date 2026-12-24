import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Bessel

/-!
The x86-64 code of `asif_digamma_ge1_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_digamma_ge1_df

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_lgamma_log_df_pos Math32.logCallX64]

set_option maxRecDepth 50000 in
lift_program F (X64.cfg32 callees) X86.Calls32.asif_digamma_ge1_df 4000

set_option maxRecDepth 50000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_digamma_ge1_df X86.Calls32.asif_digamma_ge1_df) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x_hi, x_lo]
  word_cases [asif_digamma_ge1_df, asif_ibessel_eval_df, Bessel.quotient1, Bessel.quotient2,
    Bessel.quotient3, Bessel.quotient4, Bessel.quotient5, Bessel.quotient6]

end asif_digamma_ge1_df

end AsIf.X86.Machine32
