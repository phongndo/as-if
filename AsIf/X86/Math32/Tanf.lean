import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.TrigRange

/-!
The x86-64 code of `as_if_tanf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_tanf_cr

abbrev callees : Callees := [C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_mc_trig_reduce_regs X86.Calls32.asif_mc_trig_reduce_regs,
  C.asif_mc_sincos_reduced_regs X86.Calls32.asif_mc_sincos_reduced_regs]

lift_program F (X64.cfg32 callees) X86.Calls32.as_if_tanf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_tanf_cr X86.Calls32.as_if_tanf_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  have r := TrigRange.trig_reduce_hi (x &&& 0x7fffffff#32)
  word_cases [as_if_tanf_cr, ASIF_BLOOM1_TAN, ASIF_BLOOM2_TAN]

end as_if_tanf_cr

end AsIf.X86.Machine32
