import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Erfinv

/-!
The AArch64 code of `asif_erfcinv_tail_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_erfcinv_tail_df` in Contracts.lean:
`Span.Is (lo mq) [(0x3f800000, 0x3fffffff)] ∧ Span.Is (lo eq) [(0xffffff60, 0xfffffffd)]`. In
numbers: `mq` is from 1 up to 2 without 2, and `eq` is an integer from -160 to -3.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_erfcinv_tail_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs,
  C.asif_eval_erf_pos_df AArch64.Calls32.asif_eval_erf_pos_df,
  C.asif_eval_erfcx_pos_df AArch64.Calls32.asif_eval_erfcx_pos_df,
  C.asif_erfcinv_guess AArch64.Calls32.asif_erfcinv_guess]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_erfcinv_tail_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_erfcinv_tail_df AArch64.Calls32.asif_erfcinv_tail_df) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [mq, eq]
  have guess := Erfinv.guess_is ‹_ ∧ _›
  word_cases [asif_erfcinv_tail_df, asif_df_2prod, Erfinv.scale_neg, Erfinv.add_product,
    Erfinv.add_products]

end asif_erfcinv_tail_df

end AsIf.AArch64.Machine32
