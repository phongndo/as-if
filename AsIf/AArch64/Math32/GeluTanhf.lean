import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Cmn
import AsIf.Machine.Math32.Signs
import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.Halves

/-!
The AArch64 code of `as_if_gelu_tanhf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_gelu_tanhf_cr

abbrev callees : Callees := [C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_mc_rto_add3 AArch64.Calls32.asif_mc_rto_add3,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs]

set_option maxRecDepth 10000 in
lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_gelu_tanhf_cr 4000

set_option maxRecDepth 10000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_gelu_tanhf_cr AArch64.Calls32.as_if_gelu_tanhf_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_gelu_tanhf_cr, asif_df_2prod, asif_df_2sum, Cmn.over, Cmn.over1, Cmn.over2,
    Cmn.over3, Cmn.over4, Cmn.over5, Cmn.over6, Cmn.over7, Cmn.carry, ↑Signs.flipAdd,
    ↑Signs.flipSub, Signs.fmaf_signs, Signs.fnmaf_signs, Signs.fsub_signs, Exps.zero_less,
    Halves.odd_positive, Halves.half_up, Halves.half_up', Halves.half_less]

end as_if_gelu_tanhf_cr

end AsIf.AArch64.Machine32
