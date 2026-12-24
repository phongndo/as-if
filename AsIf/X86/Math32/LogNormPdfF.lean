import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Signs

/-!
The x86-64 code of `as_if_log_norm_pdf_f_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_log_norm_pdf_f_cr

abbrev callees : Callees := [C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_mc_rto_add3 X86.Calls32.asif_mc_rto_add3]

lift_program F (X64.cfg32 callees) X86.Calls32.as_if_log_norm_pdf_f_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_log_norm_pdf_f_cr X86.Calls32.as_if_log_norm_pdf_f_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_log_norm_pdf_f_cr, asif_df_2sum, asif_df_2prod, ↑Signs.flipAdd,
    ↑Signs.flipSub, Signs.fmaf_signs, Signs.fnmaf_signs, Signs.fsub_signs]

end as_if_log_norm_pdf_f_cr

end AsIf.X86.Machine32
