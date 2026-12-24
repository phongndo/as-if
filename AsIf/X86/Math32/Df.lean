import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_df_add`, `asif_df_add_f`, `asif_df_mul`, `asif_df_mul_f`, `asif_df_div` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_df_add

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_df_add 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_df_add X86.Calls32.asif_df_add) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [a_hi, a_lo, b_hi, b_lo]
  word_cases [asif_df_add, asif_df_fast2sum, asif_df_2sum]

end asif_df_add

namespace asif_df_add_f

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_df_add_f 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_df_add_f X86.Calls32.asif_df_add_f) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [a_hi, a_lo, b]
  word_cases [asif_df_add_f, asif_df_fast2sum, asif_df_2sum]

end asif_df_add_f

namespace asif_df_mul

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_df_mul 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_df_mul X86.Calls32.asif_df_mul) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [a_hi, a_lo, b_hi, b_lo]
  word_cases [asif_df_mul, asif_df_fast2sum, asif_df_2prod]

end asif_df_mul

namespace asif_df_mul_f

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_df_mul_f 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_df_mul_f X86.Calls32.asif_df_mul_f) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [a_hi, a_lo, b]
  word_cases [asif_df_mul_f, asif_df_fast2sum, asif_df_2prod]

end asif_df_mul_f

namespace asif_df_div

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul_f X86.Calls32.asif_df_mul_f]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_df_div 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_df_div X86.Calls32.asif_df_div) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [a_hi, a_lo, b_hi, b_lo]
  word_cases [asif_df_div, asif_df_fast2sum]

end asif_df_div

end AsIf.X86.Machine32
