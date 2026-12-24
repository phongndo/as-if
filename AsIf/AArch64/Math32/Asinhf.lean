import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Logs

/-!
The AArch64 code of `as_if_asinhf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_asinhf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_log_df AArch64.Calls32.asif_log_df,
  C.asif_sqrt_df2 AArch64.Calls32.asif_sqrt_df2]

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - AArch64.Image32.as_if_asinhf_cr.offset
  cond (Nat.beq o 0x1c) [48] <|
  cond (Nat.beq o 0x74) [32] <|
  cond (Nat.beq o 0x2c8) [32] <|
  []

lift_program F (fun c => { A64.cfg32 callees c with loose }) AArch64.Calls32.as_if_asinhf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_asinhf_cr AArch64.Calls32.as_if_asinhf_cr) := by
  refine A64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_asinhf_cr, asif_df_2prod, ASIF_BLOOM1_ASINH, ASIF_BLOOM2_ASINH]

end as_if_asinhf_cr

end AsIf.AArch64.Machine32
