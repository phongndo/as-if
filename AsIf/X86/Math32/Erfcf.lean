import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Parts
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Rows
import AsIf.Machine.Math32.Scales
import AsIf.Machine.Math32.RtoNum
import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.ExpZero
import AsIf.Machine.Math32.SignBit
import AsIf.Machine.Math32.Lets

/-!
The x86-64 code of `as_if_erfcf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_erfcf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallX64, C.asif_mc_rto_add3 X86.Calls32.asif_mc_rto_add3,
  C.asif_exp_df_scaled_regs X86.Calls32.asif_exp_df_scaled_regs]

lift_program F (X64.cfg32 callees) X86.Calls32.as_if_erfcf_cr 4000

-- What is left of the theorem behind the code.
word_left Goal {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_erfcf_cr X86.Calls32.as_if_erfcf_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]

theorem part0 {x : W} (range : Span.Is x [(0, 0x3effffff), (0x80000000, 0xbeffffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_erfcf_cr, asif_df_2prod, asif_df_2sum, ASIF_BLOOM1_ERFC, ASIF_BLOOM2_ERFC,
      ↑Exps.scaleNumber, ↑Exps.rtoNumber, Exps.neg_hi, Exps.neg_lo, ExpZero.neg_square,
      SignBit.flag_or_one, SignBit.one_or_flag]

theorem part1 {x : W} (range : Span.Is x [(0x3f000000, 0x3fbfffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_erfcf_cr, asif_df_2prod, asif_df_2sum, ASIF_BLOOM1_ERFC, ASIF_BLOOM2_ERFC,
      ↑Exps.scaleNumber, ↑Exps.rtoNumber, Exps.neg_hi, Exps.neg_lo, ExpZero.neg_square,
      SignBit.flag_or_one, SignBit.one_or_flag]

theorem part2 {x : W} (range : Span.Is x [(0x3fc00000, 0x7fffffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_erfcf_cr, asif_df_2prod, asif_df_2sum, ASIF_BLOOM1_ERFC, ASIF_BLOOM2_ERFC,
      ↑Exps.scaleNumber, ↑Exps.rtoNumber, Exps.neg_hi, Exps.neg_lo, ExpZero.neg_square,
      SignBit.flag_or_one, SignBit.one_or_flag]

theorem part3 {x : W} (range : Span.Is x [(0xbf000000, 0xffffffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_erfcf_cr, asif_df_2prod, asif_df_2sum, ASIF_BLOOM1_ERFC, ASIF_BLOOM2_ERFC,
      ↑Exps.scaleNumber, ↑Exps.rtoNumber, Exps.neg_hi, Exps.neg_lo, ExpZero.neg_square,
      SignBit.flag_or_one, SignBit.one_or_flag]

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_erfcf_cr X86.Calls32.as_if_erfcf_cr) :=
  Goal.all h fun x => Parts.two _ (.start x) part0 fun h =>
    Parts.two _ h part1 fun h =>
    Parts.two _ h part2 fun h =>
    Parts.last h rfl part3

end as_if_erfcf_cr

end AsIf.X86.Machine32
