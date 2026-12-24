import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Rto

/-!
The AArch64 code of `asif_mc_rto_add3` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_rto_add3

abbrev callees : Callees := []

/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - AArch64.Image32.asif_mc_rto_add3.offset
  cond (Nat.beq o 0x8) [38] <|
  []

lift_program F (fun c => { A64.cfg32 callees c with loose }) AArch64.Calls32.asif_mc_rto_add3 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_mc_rto_add3 AArch64.Calls32.asif_mc_rto_add3) := by
  refine A64.fn32_loose F.prog_eq F.checks h ?_
  word_goal [high, low, corr]
  word_cases [asif_mc_rto_add3, asif_df_2sum, Rto.low_mask, Rto.abs_even, Rto.even_and_abs,
    Rto.gt_of_ge, Rto.ge_of_ne, Rto.beq_not, Rto.true_beq, Rto.false_beq, Rto.fadd_even_nan,
    Rto.fadd_even_nan', Rto.fadd_odd_nan, Rto.fadd_odd_nan', ↓Rto.testFlt, ↓Rto.testFle,
    ↓Rto.testFeq, Rto.fadd_nan, Rto.fadd_nan', Rto.zero_number, Rto.mask_low]

end asif_mc_rto_add3

end AsIf.AArch64.Machine32
