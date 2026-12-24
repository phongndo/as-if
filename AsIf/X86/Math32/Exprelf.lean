import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Cmn
import AsIf.Machine.Math32.Signs
import AsIf.Machine.Math32.ExpRels

/-!
The x86-64 code of `as_if_exprelf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_exprelf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_exp_df_scaled_regs X86.Calls32.asif_exp_df_scaled_regs]

set_option maxRecDepth 4000 in
lift_program F (X64.cfg32 callees) X86.Calls32.as_if_exprelf_cr 4000

set_option maxRecDepth 4000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_exprelf_cr X86.Calls32.as_if_exprelf_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_exprelf_cr, asif_mc_sig, asif_mc_recip_gap, Cmn.over, Cmn.over1, Cmn.over2,
    Cmn.over3, Cmn.over4, Cmn.over5, Cmn.over6, Cmn.over7, Cmn.carry, ↑Signs.flipAdd,
    ↑Signs.flipSub, Signs.fmaf_signs, Signs.fnmaf_signs, Signs.fsub_signs, ExpRels.mantissa,
    ExpRels.quotient, ExpRels.gap_a, ExpRels.gap_a', ExpRels.gap_x, ExpRels.gap_x']

end as_if_exprelf_cr

end AsIf.X86.Machine32
