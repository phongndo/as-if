import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_lgamma_log1p_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_lgamma_log1p_df` in Contracts.lean:
`Span.Is (MathCore.asif_df_add_f ⟨lo t_hi, lo t_lo⟩ 0x3f800000#32).hi [(1, 0xffffffff)]`. That is
every sum of the pair and 1 whose high part is not +0.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_log1p_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_lgamma_log_df_pos Math32.logCallA64]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_lgamma_log1p_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_lgamma_log1p_df AArch64.Calls32.asif_lgamma_log1p_df) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [t_hi, t_lo]
  word_cases [asif_lgamma_log1p_df]

end asif_lgamma_log1p_df

end AsIf.AArch64.Machine32
