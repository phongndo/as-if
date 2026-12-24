import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_erfinv_central_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_erfinv_central_df` in Contracts.lean:
`Span.Is (lo fx_df_hi) [(0, 0x3f800000), (0x80000000, 0xbf800000)]`. In numbers: `fx_df_hi` is from
-1 to 1.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_erfinv_central_df

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_exp_df_scaled_regs X86.Calls32.asif_exp_df_scaled_regs,
  C.asif_eval_erf_pos_df X86.Calls32.asif_eval_erf_pos_df]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_erfinv_central_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_erfinv_central_df X86.Calls32.asif_erfinv_central_df) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [fx_df_hi, fx_df_lo]
  word_cases [asif_erfinv_central_df, asif_df_2prod]

end asif_erfinv_central_df

end AsIf.X86.Machine32
