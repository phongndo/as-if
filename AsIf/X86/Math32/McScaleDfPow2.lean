import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Scale
import AsIf.Machine.Math32.ScaleTail
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_mc_scale_df_pow2` computes the definition in Source.lean, for all words `v_hi`,
`v_lo` and `k`. The code calls nothing. Its last part is proved in ScaleTail.lean, for any sum. Here are
the ways to it: which of the two words is larger, whether it has the largest exponent, and the scaling of
words below the normal numbers by `small64`.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_scale_df_pow2

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_mc_scale_df_pow2 4000

theorem code {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_mc_scale_df_pow2 X86.Calls32.asif_mc_scale_df_pow2) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [v_hi, v_lo, k]
  have low := small64_is v_lo
  have high := small64_is v_hi
  rcases two_words (v_hi &&& 0x7fffffff#32) (v_lo &&& 0x7fffffff#32) with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rcases near_top v_lo with top | top
    all_goals
      word_cases (pieces := [tail_x64_of, tail_x64_sum_of, tail_x64_plain_of])
        [scale_ways, ordered, summed, asif_df_fast2sum, asif_mc_up64, small64_ors, small64_sums, sub_minus]
  · rcases near_top v_hi with top | top
    all_goals
      word_cases (pieces := [tail_x64_of, tail_x64_sum_of, tail_x64_plain_of])
        [scale_ways, ordered, summed, asif_df_fast2sum, asif_mc_up64, small64_ors, small64_sums, sub_minus]
  · rcases near_top v_hi with top | top
    all_goals
      word_cases (pieces := [tail_x64_of, tail_x64_sum_of, tail_x64_plain_of])
        [scale_ways, ordered, summed, asif_df_fast2sum, asif_mc_up64, small64_ors, small64_sums, sub_minus]

/-- For the callers: a NaN need not have the same bits. -/
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_mc_scale_df_pow2 Math32.scaleCallX64) :=
  scale_x64 (code h)

end asif_mc_scale_df_pow2

end AsIf.X86.Machine32
