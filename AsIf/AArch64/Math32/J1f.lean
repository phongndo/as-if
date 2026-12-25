import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Parts
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.BesselUp
import AsIf.Machine.Math32.TrigRange
import AsIf.Machine.Math32.Lets
import AsIf.Machine.Math32.BesselLast
import AsIf.Machine.Math32.LoopLoose
import AsIf.Machine.Math32.Loop

/-!
The AArch64 code of `as_if_j1f_cr` computes the definition in Source.lean. The premise is the same
statement for the functions that the code calls.
The proof is cut where the search in the table of cases meets the main code. Without the cut, the
kernel needs more than 8 GB for the program.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_j1f_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
    C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
    C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_df_div AArch64.Calls32.asif_df_div,
    C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
    C.asif_mc_sincos_reduced_regs AArch64.Calls32.asif_mc_sincos_reduced_regs,
    C.asif_bessel_payne_hanek_regs AArch64.Calls32.asif_bessel_payne_hanek_regs,
    C.asif_bessel_inv_sqrt_norm AArch64.Calls32.asif_bessel_inv_sqrt_norm]
/-- Where a float is moved to a word: any word that is the same float. -/
abbrev loose (off : Nat) : List Nat :=
  let o := off - AArch64.Image32.as_if_j1f_cr.offset
  cond (Nat.beq o 0x434) [32] <|
  []

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xe3d4, {
    vars := [(8, .word, 7), (19, .word, 32), (20, .word, 32), (21, .word, 8), (22, .word, 31),
      (32, .half, 64), (48, .word, 31)]
    regs := [(25, .node 25), (26, .node 26), (27, .node 27), (28, .node 28), (29, .node 29),
      (31, .plus 31 (2^64 - 144)), (50, .node 50)]
    saved := [((2^64 - 128), .node 62), ((2^64 - 120), .node 60), ((2^64 - 112), .node 58),
      ((2^64 - 104), .node 56), ((2^64 - 96), .node 54), ((2^64 - 88), .node 52),
      ((2^64 - 80), .node 50), ((2^64 - 72), .node 48), ((2^64 - 64), .node 24),
      ((2^64 - 56), .node 23), ((2^64 - 48), .node 22), ((2^64 - 40), .node 21),
      ((2^64 - 32), .node 20), ((2^64 - 24), .node 19), ((2^64 - 16), .node 29),
      ((2^64 - 8), .node 30)] })]

set_option maxRecDepth 50000 in
lift_loops F (fun c cut => { A64.cfg32 callees c cut with loose })
  AArch64.Calls32.as_if_j1f_cr heads 4000

/-- At the cut: `x` is no special value, and the result is that of the last part. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [h, s, w, e, a, v, b] => h = up ((lo x &&& 0x7fffffff#32) >>> 24) ∧
    s = up (lo x &&& 0x80000000#32) ∧
    w = up (lo x) ∧
    e = up ((lo x &&& 0x7fffffff#32) >>> 23) ∧
    a = up (lo x &&& 0x7fffffff#32) ∧
    lo v = lo x ∧
    lo b = (lo x &&& 0x7fffffff#32) ∧
    Span.Is (lo x) [(0x39000000, 0x7f7fffff), (0xb9000000, 0xff7fffff)] ∧
    MathCore.as_if_j1f_cr (lo x) = J1f.last (lo x)
  | _, _ => False

/-- No cut comes after the cut. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_j1f_cr AArch64.Calls32.as_if_j1f_cr) := by
  refine A64.fn32_of_loops_loose F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp -zeta only [AsIf.Machine.lo_up, J1f.source]
    generalize J1f.last y = r
    word_cases [J1f.outer, Bessel.even_left, Bessel.even_right]
  loop_pieces
  · word_last [x] [h, s, w, e, a, v, b]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp -zeta only [AsIf.Machine.lo_up] at inv ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, h5, h6, r, e⟩ := inv
    simp -zeta only [h5, h6]
    with_lets
      have _r := TrigRange.bessel_hi (y &&& 0x7fffffff#32)
      word_cases [J1f.last, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod,
          Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right',
          Bessel.add_not, Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right,
          BesselUp.left', BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, (e)]

end as_if_j1f_cr

end AsIf.AArch64.Machine32
