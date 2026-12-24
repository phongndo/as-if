import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.TrigSign
import AsIf.Machine.Math32.Scales

/-!
The x86-64 code of `as_if_tanpif_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_tanpif_cr

abbrev callees : Callees := [C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_mc_sincos_reduced_regs X86.Calls32.asif_mc_sincos_reduced_regs]

lift_program F (X64.cfg32 callees) X86.Calls32.as_if_tanpif_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_tanpif_cr X86.Calls32.as_if_tanpif_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_tanpif_cr, ASIF_BLOOM1_TANPI, ASIF_BLOOM2_TANPI, TrigSign.half_right,
    TrigSign.half_left, TrigSign.flip_right, TrigSign.flip_left, TrigSign.even_right,
    TrigSign.even_left, TrigSign.add_inf, TrigSign.add_minus_inf, ↑Exps.scaleNumber]

end as_if_tanpif_cr

end AsIf.X86.Machine32
