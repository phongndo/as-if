import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_lgamma_sinpi_half_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_lgamma_sinpi_half_df` in
Contracts.lean: `Span.Is (lo r) [(0, 0x4b900000), (0x80000000, 0xcb900000)]`. In numbers: from
`-9 * 2^21` to `9 * 2^21`.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_sinpi_half_df

abbrev callees : Callees := [C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_mc_sincos_reduced_regs X86.Calls32.asif_mc_sincos_reduced_regs]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_lgamma_sinpi_half_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_lgamma_sinpi_half_df X86.Calls32.asif_lgamma_sinpi_half_df) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [r]
  word_cases [asif_lgamma_sinpi_half_df]

end asif_lgamma_sinpi_half_df

end AsIf.X86.Machine32
