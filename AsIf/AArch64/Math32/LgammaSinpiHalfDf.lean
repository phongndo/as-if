import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_lgamma_sinpi_half_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_lgamma_sinpi_half_df` in
Contracts.lean: `Span.Is (lo r) [(0, 0x4b900000), (0x80000000, 0xcb900000)]`. In numbers: from
`-9 * 2^21` to `9 * 2^21`.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_sinpi_half_df

abbrev callees : Callees := [C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_mc_sincos_reduced_regs AArch64.Calls32.asif_mc_sincos_reduced_regs]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_lgamma_sinpi_half_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_lgamma_sinpi_half_df AArch64.Calls32.asif_lgamma_sinpi_half_df) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [r]
  word_cases [asif_lgamma_sinpi_half_df]

end asif_lgamma_sinpi_half_df

end AsIf.AArch64.Machine32
