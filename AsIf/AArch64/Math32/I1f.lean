import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Bessel
import AsIf.Machine.Math32.BesselUp

/-!
The AArch64 code of `as_if_i1f_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_i1f_cr

abbrev callees : Callees := [C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs,
  C.asif_bessel_inv_sqrt_norm AArch64.Calls32.asif_bessel_inv_sqrt_norm,
  C.asif_df_add AArch64.Calls32.asif_df_add]

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - AArch64.Image32.as_if_i1f_cr.offset
  cond (Nat.beq o 0x18) [48] <|
  cond (Nat.beq o 0x44) [32] <|
  cond (Nat.beq o 0x2a4) [32] <|
  []

lift_program F (fun c => { A64.cfg32 callees c with loose }) AArch64.Calls32.as_if_i1f_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_i1f_cr AArch64.Calls32.as_if_i1f_cr) := by
  refine A64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_i1f_cr, asif_ibessel_eval_df, asif_df_2prod, ASIF_BLOOM1_I1, ASIF_BLOOM2_I1,
    Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
    Bessel.not_add, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right']

end as_if_i1f_cr

end AsIf.AArch64.Machine32
