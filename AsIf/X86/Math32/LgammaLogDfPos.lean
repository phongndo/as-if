import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Logs

/-!
The x86-64 code of `asif_lgamma_log_df_pos` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.

The theorem has a condition on the arguments, `pre` of `C.asif_lgamma_log_df_pos` in Contracts.lean:
`Span.Is (lo x_hi) [(1, 0xffffffff)]`. That is every `x_hi` but +0.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_log_df_pos

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f]

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - X86.Image32.asif_lgamma_log_df_pos.offset
  cond (Nat.beq o 0x7) [16] <|
  cond (Nat.beq o 0x59) [16] <|
  []

lift_program F (fun c => { X64.cfg32 callees c with loose }) Math32.logCallX64 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_lgamma_log_df_pos Math32.logCallX64) := by
  refine X64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [x_hi, x_lo]
  word_cases [asif_lgamma_log_df_pos, Logs.field_up, Logs.field_31, Logs.field_28, Logs.clz_byte,
    Logs.clz_24, Logs.index_x, Logs.index_a, Logs.index_x', Logs.index_a', Logs.low_x]

end asif_lgamma_log_df_pos

end AsIf.X86.Machine32
