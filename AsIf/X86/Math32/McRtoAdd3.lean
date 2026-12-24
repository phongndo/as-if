import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Rto

/-!
The x86-64 code of `asif_mc_rto_add3` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_rto_add3

abbrev callees : Callees := []

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - X86.Image32.asif_mc_rto_add3.offset
  cond (Nat.beq o 0x24) [28] <|
  cond (Nat.beq o 0x45) [20] <|
  []

lift_program F (fun c => { X64.cfg32 callees c with loose }) X86.Calls32.asif_mc_rto_add3 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_mc_rto_add3 X86.Calls32.asif_mc_rto_add3) := by
  refine X64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [high, low, corr]
  word_cases [asif_mc_rto_add3, asif_df_2sum, Rto.low_mask, Rto.abs_even, Rto.even_and_abs,
    Rto.gt_of_ge, Rto.ge_of_ne, Rto.beq_not, Rto.true_beq, Rto.false_beq, Rto.fadd_even_nan,
    Rto.fadd_even_nan', Rto.fadd_odd_nan, Rto.fadd_odd_nan', ↓Rto.testFlt, ↓Rto.testFle,
    ↓Rto.testFeq, Rto.fadd_nan, Rto.fadd_nan', Rto.zero_number, Rto.mask_low]

end asif_mc_rto_add3

end AsIf.X86.Machine32
