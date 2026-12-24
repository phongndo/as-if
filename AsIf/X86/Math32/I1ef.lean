import AsIf.Machine.Math32.BesselCuts
import AsIf.Machine.Math32.BesselRange
import AsIf.Machine.Math32.BesselUp
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.SignBit
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `as_if_i1ef_cr` computes the definition in Source.lean. The premise is the
same statement for the functions that the code calls. The proof is cut behind the table of hard
cases (`Machine/Math32/BesselCuts.lean`). Each part of the arguments has a theorem of its own
(`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_i1ef_cr

abbrev callees : Callees := [C.asif_df_add_f X86.Calls32.asif_df_add_f,
  C.asif_df_mul X86.Calls32.asif_df_mul, C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_exp_df_scaled_regs X86.Calls32.asif_exp_df_scaled_regs,
  C.asif_bessel_inv_sqrt_norm X86.Calls32.asif_bessel_inv_sqrt_norm,
  C.asif_df_add X86.Calls32.asif_df_add]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xe0c0, {
    vars := [(0, .word, 32), (5, .word, 32), (14, .word, 32), (20, .half, 64), (24, .half, 32),
      (25, .word, 63)]
    regs := [(3, .node 3), (4, .plus 4 (2^64 - 72)), (12, .node 12), (13, .node 13),
      (15, .node 15), (21, .node 17)]
    saved := [(0, .node 127), ((2^64 - 24), .node 3), ((2^64 - 16), .node 14),
      ((2^64 - 8), .node 5)] })]

set_option maxRecDepth 50000 in
lift_loops F (X64.cfg32 callees) X86.Calls32.as_if_i1ef_cr heads 4000

/-- Behind the table: the values that are used later, and the C source at this place. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [v0, v1, v2, v3, v4, _] =>
    v0 = up (lo x) ∧ v1 = up (lo x &&& 0x80000000#32) ∧ v2 = up (lo x &&& 0x7fffffff#32) ∧
      lo v3 = lo x ∧ lo v4 = lo x &&& 0x7fffffff#32 ∧
    Span.Is (lo x) [(0x1000000, 0x7f7fffff), (0x81000000, 0xff7fffff)] ∧
    MathCore.as_if_i1ef_cr (lo x) = I1ef.main (lo x)
  | _, _ => False

/-- There is no jump back. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
theorem start : X64.StartOk callees
    (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) heads F.prog Inv := by
  unfold X64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, I1ef.source]
  generalize I1ef.main y = r
  word_cases [I1ef.start, ASIF_BLOOM1_I1E, ASIF_BLOOM2_I1E, SignBit.join, SignBit.join']

set_option maxRecDepth 50000 in
theorem part0 : X64.PartAt callees
    (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x1000000, 0x407fffff), (0x81000000, 0xc07fffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4, u5]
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
    have _n := I1ef.mag_range r
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part1 : X64.PartAt callees
    (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x40800000, 0x40ffffff), (0xc0800000, 0xc0ffffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4, u5]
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
    have _n := I1ef.mag_range r
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part2 : X64.PartAt callees
    (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x41000000, 0x4c7fffff), (0xc1000000, 0xcc7fffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4, u5]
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
    have _n := I1ef.mag_range r
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part3 : X64.PartAt callees
    (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x4c800000, 0x577fffff), (0xcc800000, 0xd77fffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4, u5]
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
    have _n := I1ef.mag_range r
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

set_option maxRecDepth 50000 in
theorem part4 : X64.PartAt callees
    (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x57800000, 0x7f7fffff), (0xd7800000, 0xff7fffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4, u5]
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
    have _n := I1ef.mag_range r
    word_cases [I1ef.main, I1ef.mag, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      Bessel.even_left, Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not,
      Bessel.not_add, Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left',
      BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift, SignBit.join, SignBit.join']
  all_goals trivial

theorem others : X64.PartAt callees
    (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) heads Inv left F.pieces
    [(0x0, 0xffffff), (0x7f800000, 0x80ffffff), (0xff800000, 0xffffffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3, v4, u5]
  obtain ⟨_, _, _, _, _, r, _⟩ := inv
  exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_i1ef_cr X86.Calls32.as_if_i1ef_cr) :=
  X64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x1000000, 0x407fffff), (0x81000000, 0xc07fffff)], [(0x40800000, 0x40ffffff), (0xc0800000,
      0xc0ffffff)], [(0x41000000, 0x4c7fffff), (0xc1000000, 0xcc7fffff)], [(0x4c800000, 0x577fffff),
      (0xcc800000, 0xd77fffff)], [(0x57800000, 0x7f7fffff), (0xd7800000, 0xff7fffff)], [(0x0,
      0xffffff), (0x7f800000, 0x80ffffff), (0xff800000, 0xffffffff)]]
    (by decide +kernel) rfl
    ⟨part0, part1, part2, part3, part4, others, trivial⟩

end as_if_i1ef_cr

end AsIf.X86.Machine32
