import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Parts
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Rows
import AsIf.Machine.Math32.Scales
import AsIf.Machine.Math32.RtoNum
import AsIf.Machine.Math32.SignBit
import AsIf.Machine.Math32.Lets

/-!
The AArch64 code of `as_if_geluf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_geluf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_mc_rto_add3 AArch64.Calls32.asif_mc_rto_add3,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs]

lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_geluf_cr 4000

-- What is left of the theorem behind the code.
word_left Goal {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_geluf_cr AArch64.Calls32.as_if_geluf_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]

theorem part0 {x : W} (range : Span.Is x [(0, 0x3f34ffff), (0x80000000, 0xbf34ffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_geluf_cr, asif_df_2prod, asif_df_2sum, ASIF_BLOOM1_GELU, ASIF_BLOOM2_GELU,
      ↑Exps.scaleNumber, ↑Exps.rtoNumber, SignBit.odd_plus, SignBit.join, SignBit.join']

theorem part1 {x : W} (range : Span.Is x [(0x3f350000, 0x7fffffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_geluf_cr, asif_df_2prod, asif_df_2sum, ASIF_BLOOM1_GELU, ASIF_BLOOM2_GELU,
      ↑Exps.scaleNumber, ↑Exps.rtoNumber, SignBit.odd_plus, SignBit.join, SignBit.join']

theorem part2 {x : W} (range : Span.Is x [(0xbf350000, 0xffffffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_geluf_cr, asif_df_2prod, asif_df_2sum, ASIF_BLOOM1_GELU, ASIF_BLOOM2_GELU,
      ↑Exps.scaleNumber, ↑Exps.rtoNumber, SignBit.odd_plus, SignBit.join, SignBit.join']

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_geluf_cr AArch64.Calls32.as_if_geluf_cr) :=
  Goal.all h fun x => Parts.two _ (.start x) part0 fun h =>
    Parts.two _ h part1 fun h =>
    Parts.last h rfl part2

end as_if_geluf_cr

end AsIf.AArch64.Machine32
