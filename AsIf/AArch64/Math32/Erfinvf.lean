import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Scales

/-!
The AArch64 code of `as_if_erfinvf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_erfinvf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_erfcinv_tail_df AArch64.Calls32.asif_erfcinv_tail_df,
  C.asif_erfinv_central_df AArch64.Calls32.asif_erfinv_central_df]

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - AArch64.Image32.as_if_erfinvf_cr.offset
  cond (Nat.beq o 0x1a4) [32] <|
  []

lift_program F (fun c => { A64.cfg32 callees c with loose }) AArch64.Calls32.as_if_erfinvf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_erfinvf_cr AArch64.Calls32.as_if_erfinvf_cr) := by
  refine A64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_erfinvf_cr, ASIF_BLOOM1_ERFINV, ASIF_BLOOM2_ERFINV, ↑Exps.scaleNumber]

end as_if_erfinvf_cr

end AsIf.AArch64.Machine32
