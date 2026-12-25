import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Parts
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.BesselUp
import AsIf.Machine.Math32.TrigRange
import AsIf.Machine.Math32.Lets
import AsIf.Machine.Math32.BesselLast
import AsIf.Machine.Math32.LoopLoose
import AsIf.Machine.Math32.Loop

/-!
The x86-64 code of `as_if_j1f_cr` computes the definition in Source.lean. The premise is the same
statement for the functions that the code calls.
The proof is cut where the search in the table of cases meets the main code. Without the cut, the
kernel needs more than 8 GB for the program.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_j1f_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
    C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
    C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
    C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
    C.asif_mc_sincos_reduced_regs X86.Calls32.asif_mc_sincos_reduced_regs,
    C.asif_bessel_payne_hanek_regs X86.Calls32.asif_bessel_payne_hanek_regs,
    C.asif_bessel_inv_sqrt_norm X86.Calls32.asif_bessel_inv_sqrt_norm]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xc4ec, {
    vars := [(5, .word, 32), (14, .word, 32), (15, .word, 32), (20, .half, 64),
      (32, .half, 32), (33, .word, 63)]
    regs := [(3, .node 3), (4, .plus 4 (2^64 - 152)), (12, .node 12), (13, .node 13),
      (21, .node 17)]
    saved := [(0, .node 127), ((2^64 - 32), .node 3), ((2^64 - 24), .node 14),
      ((2^64 - 16), .node 15), ((2^64 - 8), .node 5)] })]

set_option maxRecDepth 50000 in
lift_loops F (X64.cfg32 callees) X86.Calls32.as_if_j1f_cr heads 4000

/-- At the cut: `x` is no special value, and the result is that of the last part. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [s, a, w, v, b, _] => s = up (lo x &&& 0x80000000#32) ∧
    a = up (lo x &&& 0x7fffffff#32) ∧
    w = up (lo x) ∧
    lo v = lo x ∧
    lo b = (lo x &&& 0x7fffffff#32) ∧
    Span.Is (lo x) [(0x39000000, 0x7f7fffff), (0xb9000000, 0xff7fffff)] ∧
    MathCore.as_if_j1f_cr (lo x) = J1f.last (lo x)
  | _, _ => False

/-- No cut comes after the cut. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_j1f_cr X86.Calls32.as_if_j1f_cr) := by
  refine X64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp -zeta only [AsIf.Machine.lo_up, J1f.source]
    generalize J1f.last y = r
    word_cases [J1f.outer, Bessel.even_left, Bessel.even_right]
  loop_pieces
  · word_last [x] [s, a, w, v, b, c]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp -zeta only [AsIf.Machine.lo_up] at inv ⊢
    obtain ⟨rfl, rfl, rfl, h3, h4, r, e⟩ := inv
    simp -zeta only [h3, h4]
    with_lets
      have _r := TrigRange.bessel_hi (y &&& 0x7fffffff#32)
      word_cases [J1f.last, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod,
          Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right',
          Bessel.add_not, Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right,
          BesselUp.left', BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, (e)]

end as_if_j1f_cr

end AsIf.X86.Machine32
