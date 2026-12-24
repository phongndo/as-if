import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Bessel
import AsIf.Machine.Math32.BesselUp

/-!
The x86-64 code of `as_if_i1f_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_i1f_cr

abbrev callees : Callees := [C.asif_df_add_f X86.Calls32.asif_df_add_f,
  C.asif_df_mul X86.Calls32.asif_df_mul, C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_exp_df_scaled_regs X86.Calls32.asif_exp_df_scaled_regs,
  C.asif_bessel_inv_sqrt_norm X86.Calls32.asif_bessel_inv_sqrt_norm,
  C.asif_df_add X86.Calls32.asif_df_add]

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - X86.Image32.as_if_i1f_cr.offset
  cond (Nat.beq o 0xc) [24] <|
  cond (Nat.beq o 0x26) [20] <|
  []

lift_program F (fun c => { X64.cfg32 callees c with loose }) X86.Calls32.as_if_i1f_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_i1f_cr X86.Calls32.as_if_i1f_cr) := by
  refine X64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_i1f_cr, asif_ibessel_eval_df, asif_df_2prod, ASIF_BLOOM1_I1, ASIF_BLOOM2_I1,
    Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
    Bessel.not_add, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right']

end as_if_i1f_cr

end AsIf.X86.Machine32
