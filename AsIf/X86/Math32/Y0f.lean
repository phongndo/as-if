import AsIf.Machine.Math32.BesselCuts
import AsIf.Machine.Math32.BesselUp
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.TrigRange
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `as_if_y0f_cr` computes the definition in Source.lean. The premise is the
same statement for the functions that the code calls. The proof is cut behind the table of hard
cases and behind the quadrant of the phase (`Machine/Math32/BesselCuts.lean`). Each part of the
arguments has a theorem of its own (`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_y0f_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_mc_sincos_reduced_regs X86.Calls32.asif_mc_sincos_reduced_regs,
  C.asif_lgamma_log_df_pos Math32.logCallX64,
  C.asif_bessel_payne_hanek_regs X86.Calls32.asif_bessel_payne_hanek_regs,
  C.asif_bessel_inv_sqrt_norm X86.Calls32.asif_bessel_inv_sqrt_norm]

/-- What is in the registers and in the frame at the cuts. -/
def heads : Heads := [(0xc997, {
    vars := [(14, .word, 32), (32, .half, 64)]
    regs := [(3, .node 3), (4, .plus 4 (2^64 - 120)), (5, .node 5), (12, .node 12),
      (13, .node 13), (15, .node 15), (33, .node 17)]
    saved := [(0, .node 127), ((2^64 - 16), .node 3), ((2^64 - 8), .node 14)] }),
  (0xcd22, {
    vars := [(3, .word, 32), (14, .word, 32), (16, .s, 32), (20, .s, 32), (32, .half, 64)]
    slots := [((2^64 - 72), .s, 32), ((2^64 - 64), .word, 64), ((2^64 - 56), .s, 32),
      ((2^64 - 48), .word, 64)]
    regs := [(4, .plus 4 (2^64 - 120)), (5, .node 5), (12, .node 12), (13, .node 13),
      (15, .node 15), (33, .const 0)]
    saved := [(0, .node 127), ((2^64 - 16), .node 3), ((2^64 - 8), .node 14)] })]

set_option maxRecDepth 50000 in
lift_loops F (X64.cfg32 callees) X86.Calls32.as_if_y0f_cr heads 4000

/-- Behind each cut: the values that are used later, and the C source at this place. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [v0, v1] =>
    v0 = up (lo x) ∧ lo v1 = lo x ∧
    Span.Is (lo x) [(0x1, 0x7f7fffff)] ∧
    MathCore.as_if_y0f_cr (lo x) = Y0f.main (lo x)
  | [x], [_, w1, w2, w3, w4, w5, _, w7, _] =>
    w1 = up (lo x) ∧ lo w2 = (Y0f.turn (lo x)).1.hi ∧ lo w3 = (Y0f.turn (lo x)).1.lo ∧
      lo w4 = lo x ∧ lo w5 = (Y0f.turn (lo x)).2.hi ∧ lo w7 = (Y0f.turn (lo x)).2.lo ∧
    Span.Is (lo x) [(0x41000000, 0x7f7fffff)] ∧
    MathCore.as_if_y0f_cr (lo x) = Y0f.rest (lo x) (Y0f.turn (lo x))
  | _, _ => False

/-- The second cut is behind the first one. -/
def left (_ : List W64) (off : Nat) (_ : List W64) : Nat :=
  cond (Nat.beq off 0xc997) 1 0

set_option maxRecDepth 50000 in
theorem start : X64.StartOk callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads F.prog Inv := by
  unfold X64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, Y0f.source]
  generalize Y0f.main y = r
  word_cases [Y0f.start, ↓Y0f.cases]

set_option maxRecDepth 50000 in
theorem part0 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x1, 0x327fffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨_, _, _, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part1 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x32800000, 0x3f400000)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨_, _, _, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part2 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x3f400001, 0x3fb00000)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨_, _, _, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part3 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x3fb00001, 0x40400000)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨_, _, _, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part4 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x40400001, 0x40b00000)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨_, _, _, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part5 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x40b00001, 0x40ffffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨_, _, _, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part6 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x41000000, 0x5bffffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, Y0f.turn]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h1, h2, h3, h4, h5, h7, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h1 h2 h3 h4 h5 h7 r e s
    simp -zeta only [AsIf.Machine.lo_up, h1, h2, h3, h4, h5, h7, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.rest, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]

set_option maxRecDepth 50000 in
theorem part7 : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x5c000000, 0x7f7fffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 r e s
    simp -zeta only [AsIf.Machine.lo_up, h0, h1, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.main, Y0f.turn]
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h1, h2, h3, h4, h5, h7, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h1 h2 h3 h4 h5 h7 r e s
    simp -zeta only [AsIf.Machine.lo_up, h1, h2, h3, h4, h5, h7, e]
    clear e
    have _r := TrigRange.bessel_hi y
    word_cases [Y0f.rest, asif_bessel_eval_df_poly, asif_df_2sum, asif_df_2prod, Bessel.even_left,
      Bessel.even_right, Bessel.even_left', Bessel.even_right', Bessel.add_not, Bessel.not_add,
      Bessel.zero_sub, BesselUp.left, BesselUp.right, BesselUp.left', BesselUp.right',
      BesselUp.not_shift, BesselUp.not_sshift]

theorem others : X64.PartAt callees
    (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) heads Inv left F.pieces
    [(0x0, 0x0), (0x7f800000, 0xffffffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1]
    obtain ⟨_, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim
  · machine_goal [x] [u0, w1, w2, w3, w4, w5, u6, w7, u8]
    obtain ⟨_, _, _, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_y0f_cr X86.Calls32.as_if_y0f_cr) :=
  X64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x1, 0x327fffff)], [(0x32800000, 0x3f400000)], [(0x3f400001, 0x3fb00000)], [(0x3fb00001,
      0x40400000)], [(0x40400001, 0x40b00000)], [(0x40b00001, 0x40ffffff)], [(0x41000000,
      0x5bffffff)], [(0x5c000000, 0x7f7fffff)], [(0x0, 0x0), (0x7f800000, 0xffffffff)]]
    (by decide +kernel) rfl
    ⟨part0, part1, part2, part3, part4, part5, part6, part7, others, trivial⟩

end as_if_y0f_cr

end AsIf.X86.Machine32
