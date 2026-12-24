import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.HardCases
import AsIf.Machine.Math32.GammaCall
import AsIf.Machine.Math32.GammaMask
import AsIf.Machine.Math32.TgammaCall
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `as_if_tgammaf_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut behind the table of hard cases (`Machine/Math32/HardCases.lean`). Each part of the
arguments has a theorem of its own (`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_tgammaf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallX64, C.asif_tgamma_25_df X86.Calls32.asif_tgamma_25_df,
  C.asif_tgamma_pos_df_regs X86.Calls32.asif_tgamma_pos_df_regs,
  C.asif_tgamma_sinpi_half_df X86.Calls32.asif_tgamma_sinpi_half_df]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xaf34, {
    vars := [(0, .word, 32), (1, .word, 31), (16, .half, 64)]
    regs := [(4, .plus 4 (2^64 - 88)), (5, .node 5), (12, .node 12), (13, .node 13),
      (15, .node 15), (17, .node 17)]
    saved := [(0, .node 127), ((2^64 - 16), .node 3), ((2^64 - 8), .node 14)] }),
  (0xb0cf, {
    vars := [(16, .s, 32), (20, .s, 32)]
    slots := [((2^64 - 56), .s, 32), ((2^64 - 40), .s, 32)]
    regs := [(4, .plus 4 (2^64 - 88)), (5, .node 5), (12, .node 12), (13, .node 13),
      (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 32), .node 17), ((2^64 - 16), .node 3),
      ((2^64 - 8), .node 14)] })]

set_option maxRecDepth 50000 in
lift_loops F (X64.cfg32 callees) X86.Calls32.as_if_tgammaf_cr heads 4000

/-- Behind the table: the registers that are used later, and the C source at this place. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [v0, v1, v2] =>
    v0 = up (lo x) ∧ v1 = up (lo x &&& 0x7fffffff#32) ∧ lo v2 = lo x ∧
    Span.Is (lo x)
      [(0x200001, 0x420c290f), (0x80200001, 0xc227ffff)] ∧
    MathCore.as_if_tgammaf_cr (lo x) = Tgammaf.main (lo x)
  | [x], [w0, w1, w2, w3] =>
    lo w0 = (TgammaCall.rest (lo x)).hi ∧
    lo w1 = (TgammaCall.rest (lo x)).lo ∧
    lo w2 = TgammaCall.quot (lo x) ∧
    lo w3 = fmul (lo x) 0x5f800000#32 ∧
    Span.Is (lo x)
      [(0x25000000, 0x327fffff), (0xa5000000, 0xb27fffff)] ∧
    MathCore.as_if_tgammaf_cr (lo x) = TgammaCall.small (lo x)
  | _, _ => False

/-- It is smaller at the next cut. -/
def left (_ : List W64) (off : Nat) (_ : List W64) : Nat := cond (Nat.beq off 0xaf34) 1 0

set_option maxRecDepth 50000 in
theorem start : X64.StartOk callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads F.prog Inv := by
  unfold X64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, Tgammaf.source]
  generalize Tgammaf.main y = r
  word_cases [Tgammaf.start, ↓Tgammaf.cases, ASIF_BLOOM1_TGAMMA, ASIF_BLOOM2_TGAMMA,
    GammaCall.odd_shift, GammaCall.even_shift, TgammaCall.floor_below, TgammaCall.floor_not_above]
  cases y == 0x7f800000#32 <;> word_cases []

set_option maxRecDepth 50000 in
theorem part0 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x200001, 0x24ffffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [Tgammaf.main, asif_df_2sum, asif_df_2prod, Bessel.zero_sub, TgammaCall.xor_field,
      Bessel.xor_exponent, TgammaCall.above, TgammaCall.below, TgammaCall.sign_zero,
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one,
      TgammaCall.clz_high]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part1 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x80200001, 0xa4ffffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [Tgammaf.main, asif_df_2sum, asif_df_2prod, Bessel.zero_sub, TgammaCall.xor_field,
      Bessel.xor_exponent, TgammaCall.above, TgammaCall.below, TgammaCall.sign_zero,
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one,
      TgammaCall.clz_high]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part2 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x25000000, 0x327fffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [TgammaCall.main_small, TgammaCall.quot, TgammaCall.rest_is]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, h3, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 r e s ⊢
    simp only [h0, h1, h2, h3, e, TgammaCall.same_low h3]
    clear e
    word_cases [TgammaCall.small, TgammaCall.above_half, TgammaCall.below_half, TgammaCall.step,
      GammaCall.in_place, TgammaCall.small_number, GammaMask.fraction, TgammaCall.scaled_number,
      TgammaCall.negative_left, TgammaCall.negative_right]

set_option maxRecDepth 50000 in
theorem part3 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0xa5000000, 0xb27fffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [TgammaCall.main_small, TgammaCall.quot, TgammaCall.rest_is]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, h3, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 r e s ⊢
    simp only [h0, h1, h2, h3, e, TgammaCall.same_low h3]
    clear e
    word_cases [TgammaCall.small, TgammaCall.above_half, TgammaCall.below_half, TgammaCall.step,
      GammaCall.in_place, TgammaCall.small_number, GammaMask.fraction, TgammaCall.scaled_number,
      TgammaCall.negative_left, TgammaCall.negative_right]

set_option maxRecDepth 50000 in
theorem part4 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x32800000, 0x3effffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [Tgammaf.main, asif_df_2sum, asif_df_2prod, Bessel.zero_sub, TgammaCall.xor_field,
      Bessel.xor_exponent, TgammaCall.above, TgammaCall.below, TgammaCall.sign_zero,
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one,
      TgammaCall.clz_high]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part5 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0xb2800000, 0xbeffffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [Tgammaf.main, asif_df_2sum, asif_df_2prod, Bessel.zero_sub, TgammaCall.xor_field,
      Bessel.xor_exponent, TgammaCall.above, TgammaCall.below, TgammaCall.sign_zero,
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one,
      TgammaCall.clz_high]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part6 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x3f000000, 0x420c290f)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [Tgammaf.main, asif_df_2sum, asif_df_2prod, Bessel.zero_sub, TgammaCall.xor_field,
      Bessel.xor_exponent, TgammaCall.above, TgammaCall.below, TgammaCall.sign_zero,
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one,
      TgammaCall.clz_high]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part7 : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0xbf000000, 0xc227ffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    obtain ⟨h0, h1, h2, r, e⟩ := inv
    have s := hp.2.2
    simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
    simp only [h0, h1, h2, e]
    clear e
    word_cases [Tgammaf.main, asif_df_2sum, asif_df_2prod, Bessel.zero_sub, TgammaCall.xor_field,
      Bessel.xor_exponent, TgammaCall.above, TgammaCall.below, TgammaCall.sign_zero,
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one,
      TgammaCall.clz_high]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem rest : X64.PartAt callees
    (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x0, 0x200000), (0x420c2910, 0x80200000), (0xc2280000, 0xffffffff)] := by
  unfold X64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨_, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_tgammaf_cr X86.Calls32.as_if_tgammaf_cr) :=
  X64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x200001, 0x24ffffff)], [(0x80200001, 0xa4ffffff)], [(0x25000000, 0x327fffff)],
      [(0xa5000000, 0xb27fffff)], [(0x32800000, 0x3effffff)], [(0xb2800000, 0xbeffffff)],
      [(0x3f000000, 0x420c290f)], [(0xbf000000, 0xc227ffff)], [(0x0, 0x200000), (0x420c2910,
      0x80200000), (0xc2280000, 0xffffffff)]]
    (by decide +kernel) rfl ⟨part0, part1, part2, part3, part4, part5, part6, part7, rest, trivial⟩

end as_if_tgammaf_cr

end AsIf.X86.Machine32
