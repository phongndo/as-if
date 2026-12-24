import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.TrigWord

/-!
The AArch64 code of `asif_mc_sincos_reduced_regs` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_mc_sincos_reduced_regs` in
Contracts.lean: `Span.Is (lo r_hi) [(0, 0x4c800000), (0x80000000, 0xcc800000)]`. In numbers: `r_hi`
is from `-2^26` to `2^26`.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_sincos_reduced_regs

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_mc_sincos_reduced_regs 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_mc_sincos_reduced_regs AArch64.Calls32.asif_mc_sincos_reduced_regs) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [r_hi, r_lo]
  word_cases [asif_mc_sincos_reduced, TrigWord.zero_sub, TrigWord.neg_slt, TrigWord.select,
    ↓Cases.pointAt]

end asif_mc_sincos_reduced_regs

end AsIf.AArch64.Machine32
