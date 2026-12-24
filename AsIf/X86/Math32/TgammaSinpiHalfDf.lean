import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.TrigMask

/-!
The x86-64 code of `asif_tgamma_sinpi_half_df` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_tgamma_sinpi_half_df

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f]

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - X86.Image32.asif_tgamma_sinpi_half_df.offset
  cond (Nat.beq o 0x12a) [16, 24] <|
  []

set_option maxHeartbeats 1600000 in
lift_program F (fun c => { X64.cfg32 callees c with loose })
    X86.Calls32.asif_tgamma_sinpi_half_df 4000

set_option maxHeartbeats 1600000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_tgamma_sinpi_half_df X86.Calls32.asif_tgamma_sinpi_half_df) := by
  refine X64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [r]
  word_cases [asif_tgamma_sinpi_half_df, TrigMask.bit_low, TrigMask.top_mask, TrigMask.top_mask_lo]

end asif_tgamma_sinpi_half_df

end AsIf.X86.Machine32
