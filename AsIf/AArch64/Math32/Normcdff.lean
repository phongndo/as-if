import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Normcdf
import AsIf.Machine.Math32.Rows
import AsIf.Machine.Math32.Scales
import AsIf.Machine.Math32.RtoNum
import AsIf.Machine.Math32.Lets
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `as_if_normcdff_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut where the search in the table of cases meets the main code. Without the cut, the
kernel needs 40 seconds and more than 8 GB for the program.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_normcdff_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_mc_rto_add3 AArch64.Calls32.asif_mc_rto_add3,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xb1d0, {
    vars := [(19, .word, 32), (32, .half, 64), (36, .word, 31)]
    regs := [(23, .node 23), (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27),
      (28, .node 28), (31, .plus 31 (2^64 - 112))]
    saved := [((2^64 - 112), .node 62), ((2^64 - 104), .node 60), ((2^64 - 96), .node 58),
      ((2^64 - 88), .node 56), ((2^64 - 80), .node 54), ((2^64 - 72), .node 52),
      ((2^64 - 64), .node 50), ((2^64 - 56), .node 48), ((2^64 - 48), .node 22),
      ((2^64 - 40), .node 21), ((2^64 - 32), .node 20), ((2^64 - 24), .node 19),
      ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]

set_option maxRecDepth 50000 in
lift_loops F (A64.cfg32 callees) AArch64.Calls32.as_if_normcdff_cr heads 4000

/-- At the cut: `x` is no special value, and the result is that of the last part. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [a, v, b] => a = up (lo x) ∧ lo v = lo x ∧ lo b = lo x &&& 0x7fffffff#32 ∧
    Span.Is (lo x) [(0x32800000, 0x40bfffff), (0xb2800000, 0xc167ffff)] ∧
      MathCore.as_if_normcdff_cr (lo x) = Normcdf.last (lo x)
  | _, _ => False

/-- No cut comes after the cut. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_normcdff_cr AArch64.Calls32.as_if_normcdff_cr) := by
  refine A64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp -zeta only [AsIf.Machine.lo_up, Normcdf.source]
    generalize Normcdf.last y = r
    word_cases [Normcdf.outer, ASIF_BLOOM1_NORMCDF, ASIF_BLOOM2_NORMCDF]
  loop_pieces
  · machine_goal [x] [a, v, b]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp -zeta only [AsIf.Machine.lo_up] at inv ⊢
    obtain ⟨rfl, hv, hb, r, e⟩ := inv
    simp -zeta only [hv, hb]
    with_lets
      word_cases [Normcdf.last, asif_df_2prod, asif_df_2sum, ↑Exps.scaleNumber,
        ↑Exps.rtoNumber, (e)]

end as_if_normcdff_cr

end AsIf.AArch64.Machine32
