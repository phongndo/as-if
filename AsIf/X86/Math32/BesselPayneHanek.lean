import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Prune
import AsIf.Machine.Math32.TrigBessel

/-!
The x86-64 code of `asif_bessel_payne_hanek_regs` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_bessel_payne_hanek_regs` in
Contracts.lean: `Span.Is (lo x) [(0x3c000000, 0x7fffffff), (0xbc000000, 0xffffffff)]`. In numbers:
`2^-7` or more, or `-2^-7` or less. An infinity or a NaN is allowed.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_bessel_payne_hanek_regs

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
short_program F (X64.cfg32 callees) X86.Calls32.asif_bessel_payne_hanek_regs 4000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_bessel_payne_hanek_regs X86.Calls32.asif_bessel_payne_hanek_regs) := by
  refine X64.fn32_short F.prog_eq F.checks h ?_
  word_goal [x]
  refine TrigBessel.by_place (x := x) (by assumption) fun i r e g => ?_
  word_cases [asif_bessel_payne_hanek, asif_df_fast2sum, ↓(TrigBessel.form_at e), (e), (g),
    (TrigBessel.place_sext r), (TrigBessel.words r), TrigBessel.form, TrigBessel.rest,
    TrigBessel.last, TrigBessel.neg1, TrigBessel.neg2, TrigBessel.neg3, TrigBessel.times,
    TrigBessel.finish, TrigBessel.digits, TrigBessel.sar_sub, TrigBessel.sar_low,
    TrigBessel.top_or1, TrigBessel.top_or2, TrigBessel.top_or3, TrigBessel.top_or4,
    TrigBessel.top_add1, TrigBessel.top_add2, TrigBessel.top_add3, TrigBessel.top_add4,
    TrigBessel.bot_or1, TrigBessel.bot_or2, TrigBessel.bot_or3, TrigBessel.bot_or4,
    TrigBessel.bot_or5, TrigBessel.bot_or6, TrigBessel.bot_or7, TrigBessel.bot_or8,
    TrigBessel.bot_or9, TrigBessel.bot_or10, TrigBessel.clz_path, TrigBessel.clzll_mod,
    TrigBessel.rest_byte, TrigBessel.rest_A, TrigPayne.part_zero, BitVec.mul_zero,
    BitVec.zero_mul, Bool.true_beq, Bool.false_beq, beq_true, beq_false,
    (TrigBessel.reads X86.Tables32.at97936 r 97940 97944 97948 97952 97956), TrigPayne.part,
    TrigBessel.scale_X, TrigBessel.amount_add, TrigBessel.amount_add', TrigBessel.amount_or,
    TrigBessel.amount_or', TrigBessel.amount_lo, TrigBessel.amount_lo']

end asif_bessel_payne_hanek_regs

end AsIf.X86.Machine32
