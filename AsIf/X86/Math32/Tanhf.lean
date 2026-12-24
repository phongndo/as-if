import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.Scales

/-!
The x86-64 code of `as_if_tanhf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_tanhf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div]

lift_program F (X64.cfg32 callees) X86.Calls32.as_if_tanhf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_tanhf_cr X86.Calls32.as_if_tanhf_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  rcases Exps.tanh_word x with rfl | rfl | range
  word_cases [as_if_tanhf_cr, asif_df_2prod, ASIF_BLOOM1_TANH, ASIF_BLOOM2_TANH,
    Exps.quotient_17, Exps.quotient_unsigned, Exps.shift_index, Exps.zero_less, Exps.neg_hi,
    Exps.neg_lo, ↑Exps.scaleNumber, ↑Exps.quotient]
  word_cases [as_if_tanhf_cr, asif_df_2prod, ASIF_BLOOM1_TANH, ASIF_BLOOM2_TANH,
    Exps.quotient_17, Exps.quotient_unsigned, Exps.shift_index, Exps.zero_less, Exps.neg_hi,
    Exps.neg_lo, ↑Exps.scaleNumber, ↑Exps.quotient]
  word_cases [as_if_tanhf_cr, asif_df_2prod, ASIF_BLOOM1_TANH, ASIF_BLOOM2_TANH,
    Exps.quotient_17, Exps.quotient_unsigned, Exps.shift_index, Exps.zero_less, Exps.neg_hi,
    Exps.neg_lo, ↑Exps.scaleNumber, ↑Exps.quotient]

end as_if_tanhf_cr

end AsIf.X86.Machine32
