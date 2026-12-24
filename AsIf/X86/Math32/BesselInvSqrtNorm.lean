import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_bessel_inv_sqrt_norm` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_bessel_inv_sqrt_norm

abbrev callees : Callees := [C.asif_df_add_f X86.Calls32.asif_df_add_f,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_bessel_inv_sqrt_norm 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_bessel_inv_sqrt_norm X86.Calls32.asif_bessel_inv_sqrt_norm) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [xm]
  word_cases [asif_bessel_inv_sqrt_norm, asif_df_fast2sum, asif_df_2prod]

end asif_bessel_inv_sqrt_norm

end AsIf.X86.Machine32
