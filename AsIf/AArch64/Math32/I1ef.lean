import AsIf.Machine.Math32.BesselCuts
import AsIf.Machine.Math32.BesselRange
import AsIf.Machine.Math32.BesselUp
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.SignBit
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `as_if_i1ef_cr` computes the definition in Source.lean. The premise is the
same statement for the functions that the code calls. The proof is cut behind the table of hard
cases (`Machine/Math32/BesselCuts.lean`). Each part of the arguments has a theorem of its own
(`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_i1ef_cr

abbrev callees : Callees := [C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs,
  C.asif_bessel_inv_sqrt_norm AArch64.Calls32.asif_bessel_inv_sqrt_norm,
  C.asif_df_add AArch64.Calls32.asif_df_add]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xfdf8, {
    vars := [(9, .word, 32), (20, .word, 32), (21, .word, 8), (32, .half, 64), (48, .word, 31)]
    regs := [(19, .node 19), (22, .node 22), (23, .node 23), (24, .node 24), (25, .node 25),
      (26, .node 26), (27, .node 27), (28, .node 28), (29, .node 29),
      (31, .plus 31 (2^64 - 80)), (50, .node 50), (52, .node 52), (54, .node 54),
      (56, .node 56), (58, .node 58), (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 80), .node 54), ((2^64 - 72), .node 52), ((2^64 - 64), .node 50),
      ((2^64 - 56), .node 48), ((2^64 - 48), .node 22), ((2^64 - 40), .node 21),
      ((2^64 - 32), .node 20), ((2^64 - 24), .node 19), ((2^64 - 16), .node 29),
      ((2^64 - 8), .node 30)] })]

set_option maxRecDepth 50000 in
lift_loops F (A64.cfg32 callees) AArch64.Calls32.as_if_i1ef_cr heads 4000

/-- Behind the table: the values that are used later, and the C source at this place. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [v0, v1, v2, v3, v4] =>
    v0 = up (lo x) ∧ v1 = up (lo x &&& 0x80000000#32) ∧ v2 = up ((lo x &&& 0x7fffffff#32) >>> 23) ∧
      lo v3 = lo x ∧ v4 = up (lo x &&& 0x7fffffff#32) ∧
    Span.Is (lo x) [(0x1000000, 0x7f7fffff), (0x81000000, 0xff7fffff)] ∧
    MathCore.as_if_i1ef_cr (lo x) = I1ef.main (lo x)
  | _, _ => False

/-- There is no jump back. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
theorem start : A64.StartOk callees
    (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) heads F.prog Inv := by
  unfold A64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, I1ef.source]
  generalize I1ef.main y = r
  word_cases [I1ef.start, ASIF_BLOOM1_I1E, ASIF_BLOOM2_I1E, SignBit.join, SignBit.join']

set_option maxRecDepth 50000 in
theorem part0 : A64.PartAt callees
    (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x1000000, 0x407fffff), (0x81000000, 0xc07fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, h4, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 h4 r e s
  simp -zeta only [AsIf.Machine.lo_up, h0, h1, h2, h3, h4, e]
  clear e
  word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
    Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
    BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals
    refine I1ef.mag_ok r ?_
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part1 : A64.PartAt callees
    (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x40800000, 0x40ffffff), (0xc0800000, 0xc0ffffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, h4, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 h4 r e s
  simp -zeta only [AsIf.Machine.lo_up, h0, h1, h2, h3, h4, e]
  clear e
  word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
    Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
    BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals
    refine I1ef.mag_ok r ?_
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part2 : A64.PartAt callees
    (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x41000000, 0x4c7fffff), (0xc1000000, 0xcc7fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, h4, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 h4 r e s
  simp -zeta only [AsIf.Machine.lo_up, h0, h1, h2, h3, h4, e]
  clear e
  word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
    Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
    BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals
    refine I1ef.mag_ok r ?_
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part3 : A64.PartAt callees
    (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x4c800000, 0x577fffff), (0xcc800000, 0xd77fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, h4, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 h4 r e s
  simp -zeta only [AsIf.Machine.lo_up, h0, h1, h2, h3, h4, e]
  clear e
  word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
    Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
    BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals
    refine I1ef.mag_ok r ?_
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part4 : A64.PartAt callees
    (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x57800000, 0x7f7fffff), (0xd7800000, 0xff7fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, h4, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 h4 r e s
  simp -zeta only [AsIf.Machine.lo_up, h0, h1, h2, h3, h4, e]
  clear e
  word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
    Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
    BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals
    refine I1ef.mag_ok r ?_
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

theorem others : A64.PartAt callees
    (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x0, 0xffffff), (0x7f800000, 0x80ffffff), (0xff800000, 0xffffffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4]
  obtain ⟨_, _, _, _, _, r, _⟩ := inv
  exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_i1ef_cr AArch64.Calls32.as_if_i1ef_cr) :=
  A64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x1000000, 0x407fffff), (0x81000000, 0xc07fffff)], [(0x40800000, 0x40ffffff), (0xc0800000,
      0xc0ffffff)], [(0x41000000, 0x4c7fffff), (0xc1000000, 0xcc7fffff)], [(0x4c800000, 0x577fffff),
      (0xcc800000, 0xd77fffff)], [(0x57800000, 0x7f7fffff), (0xd7800000, 0xff7fffff)], [(0x0,
      0xffffff), (0x7f800000, 0x80ffffff), (0xff800000, 0xffffffff)]]
    (by decide +kernel) rfl
    ⟨part0, part1, part2, part3, part4, others, trivial⟩

end as_if_i1ef_cr

end AsIf.AArch64.Machine32
