import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.TrigSign
import AsIf.Machine.Math32.Scales

/-!
The AArch64 code of `as_if_tanpif_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_tanpif_cr

abbrev callees : Callees := [C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_mc_sincos_reduced_regs AArch64.Calls32.asif_mc_sincos_reduced_regs]

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - AArch64.Image32.as_if_tanpif_cr.offset
  cond (Nat.beq o 0x138) [32] <|
  cond (Nat.beq o 0x188) [32] <|
  []

lift_program F (fun c => { A64.cfg32 callees c with loose }) AArch64.Calls32.as_if_tanpif_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_tanpif_cr AArch64.Calls32.as_if_tanpif_cr) := by
  refine A64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_tanpif_cr, ASIF_BLOOM1_TANPI, ASIF_BLOOM2_TANPI, TrigSign.half_right,
    TrigSign.half_left, TrigSign.flip_right, TrigSign.flip_left, TrigSign.even_right,
    TrigSign.even_left, TrigSign.add_inf, TrigSign.add_minus_inf, ↑Exps.scaleNumber]

end as_if_tanpif_cr

end AsIf.AArch64.Machine32
