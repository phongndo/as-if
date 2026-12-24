import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Rsqrt

/-!
The AArch64 code of `as_if_rsqrtf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_rsqrtf_cr

abbrev callees : Callees := []

lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_rsqrtf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_rsqrtf_cr AArch64.Calls32.as_if_rsqrtf_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  refine Rsqrt32.by_range x ?_ ?_ ?_ ?_ ?_ ?_
  iterate 3 (intro range; word_cases [as_if_rsqrtf_cr, Rsqrt32.lowest, Rsqrt32.lowest',
    Rsqrt32.zero_number, Rsqrt32.arg_low, Rsqrt32.arg_mid, Rsqrt32.arg_high, Rsqrt32.half_low,
    Rsqrt32.arg_mid', Rsqrt32.arg_high', Rsqrt32.def_low, Rsqrt32.def_low', Rsqrt32.def_mid,
    Rsqrt32.def_mid', Rsqrt32.def_high, Rsqrt32.def_high', Rsqrt32.arg_low_or,
    Rsqrt32.arg_low_or', Rsqrt32.arg_mid_or, Rsqrt32.arg_mid_or', Rsqrt32.arg_high_or,
    Rsqrt32.arg_high_or', Rsqrt32.half_def_low, Rsqrt32.half_def_mid, Rsqrt32.half_def_high,
    Rsqrt32.half_low', Rsqrt32.half_def_low', Rsqrt32.half_mid, Rsqrt32.half_mid',
    Rsqrt32.half_high, Rsqrt32.join_or, Rsqrt32.join_or', Rsqrt32.join_add, Rsqrt32.join_add',
    Rsqrt32.join_def, Rsqrt32.join_def', Rsqrt32.join_less, Rsqrt32.join_less',
    Rsqrt32.join_more, Rsqrt32.join_more', Rsqrt32.def_join_mid, Rsqrt32.def_join_high,
    Rsqrt32.minus_half, Rsqrt32.minus_half', Rsqrt32.y1_is, Rsqrt32.y2_is, Rsqrt32.rest_is,
    Rsqrt32.y3_is, Rsqrt32.res_is, Rsqrt32.below_is, Rsqrt32.above_is, Rto.gt_of_ge,
    Rto.ge_of_ne, Rto.beq_not, Rto.true_beq, Rto.false_beq, ↓Rto.testFlt, ↓Rto.testFle,
    ↓Rto.testFeq])
  iterate 2 (intro range value; have := Rsqrt32.all_in value; word_cases [as_if_rsqrtf_cr,
    Rsqrt32.lowest, Rsqrt32.lowest', Rsqrt32.zero_number, Rsqrt32.arg_low, Rsqrt32.arg_mid,
    Rsqrt32.arg_high, Rsqrt32.half_low, Rsqrt32.arg_mid', Rsqrt32.arg_high', Rsqrt32.def_low,
    Rsqrt32.def_low', Rsqrt32.def_mid, Rsqrt32.def_mid', Rsqrt32.def_high, Rsqrt32.def_high',
    Rsqrt32.arg_low_or, Rsqrt32.arg_low_or', Rsqrt32.arg_mid_or, Rsqrt32.arg_mid_or',
    Rsqrt32.arg_high_or, Rsqrt32.arg_high_or', Rsqrt32.half_def_low, Rsqrt32.half_def_mid,
    Rsqrt32.half_def_high, Rsqrt32.half_low', Rsqrt32.half_def_low', Rsqrt32.half_mid,
    Rsqrt32.half_mid', Rsqrt32.half_high, Rsqrt32.join_or, Rsqrt32.join_or', Rsqrt32.join_add,
    Rsqrt32.join_add', Rsqrt32.join_def, Rsqrt32.join_def', Rsqrt32.join_less,
    Rsqrt32.join_less', Rsqrt32.join_more, Rsqrt32.join_more', Rsqrt32.def_join_mid,
    Rsqrt32.def_join_high, Rsqrt32.minus_half, Rsqrt32.minus_half', Rsqrt32.y1_is, Rsqrt32.y2_is,
    Rsqrt32.rest_is, Rsqrt32.y3_is, Rsqrt32.res_is, Rsqrt32.below_is, Rsqrt32.above_is,
    Rto.gt_of_ge, Rto.ge_of_ne, Rto.beq_not, Rto.true_beq, Rto.false_beq, ↓Rto.testFlt,
    ↓Rto.testFle, ↓Rto.testFeq])
  intro range value
  have := Rsqrt32.all_in value
  word_cases [as_if_rsqrtf_cr, Rsqrt32.lowest, Rsqrt32.lowest', Rsqrt32.zero_number,
    Rsqrt32.arg_low, Rsqrt32.arg_mid, Rsqrt32.arg_high, Rsqrt32.half_low, Rsqrt32.arg_mid',
    Rsqrt32.arg_high', Rsqrt32.def_low, Rsqrt32.def_low', Rsqrt32.def_mid, Rsqrt32.def_mid',
    Rsqrt32.def_high, Rsqrt32.def_high', Rsqrt32.arg_low_or, Rsqrt32.arg_low_or',
    Rsqrt32.arg_mid_or, Rsqrt32.arg_mid_or', Rsqrt32.arg_high_or, Rsqrt32.arg_high_or',
    Rsqrt32.half_def_low, Rsqrt32.half_def_mid, Rsqrt32.half_def_high, Rsqrt32.half_low',
    Rsqrt32.half_def_low', Rsqrt32.half_mid, Rsqrt32.half_mid', Rsqrt32.half_high,
    Rsqrt32.join_or, Rsqrt32.join_or', Rsqrt32.join_add, Rsqrt32.join_add', Rsqrt32.join_def,
    Rsqrt32.join_def', Rsqrt32.join_less, Rsqrt32.join_less', Rsqrt32.join_more,
    Rsqrt32.join_more', Rsqrt32.def_join_mid, Rsqrt32.def_join_high, Rsqrt32.minus_half,
    Rsqrt32.minus_half', Rsqrt32.y1_is, Rsqrt32.y2_is, Rsqrt32.rest_is, Rsqrt32.y3_is,
    Rsqrt32.res_is, Rsqrt32.below_is, Rsqrt32.above_is, Rto.gt_of_ge, Rto.ge_of_ne, Rto.beq_not,
    Rto.true_beq, Rto.false_beq, ↓Rto.testFlt, ↓Rto.testFle, ↓Rto.testFeq]

end as_if_rsqrtf_cr

end AsIf.AArch64.Machine32
