import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Trigamma

/-!
The AArch64 code of `asif_trigamma_pos_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_trigamma_pos_df` in Contracts.lean:
`Span.Is (lo x_hi) [(0, 0x7f800000)] ∧
Span.Is (cond (MathCore.flt (lo x_hi) 0x41200000#32) (lo x_lo) 0#32)
[(0, 0x35800000), (0x80000000, 0xb5800000)]`. In numbers: `x_hi` is from +0 to infinity, and if it
is less than 10, `x_lo` is from `-2^-20` to `2^-20`.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_trigamma_pos_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_trigamma_ge1_df AArch64.Calls32.asif_trigamma_ge1_df]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_trigamma_pos_df 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_trigamma_pos_df AArch64.Calls32.asif_trigamma_pos_df) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x_hi, x_lo]
  simp only [AsIf.Machine.lo_up] at hp
  obtain ⟨high, low⟩ := Trigamma.next (x := ⟨x_hi, x_lo⟩) hp.1 hp.2
  word_cases [asif_trigamma_pos_df]

end asif_trigamma_pos_df

end AsIf.AArch64.Machine32
