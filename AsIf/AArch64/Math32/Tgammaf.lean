import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.HardCases
import AsIf.Machine.Math32.GammaCall
import AsIf.Machine.Math32.GammaMask
import AsIf.Machine.Math32.TgammaCall
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `as_if_tgammaf_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut behind the table of hard cases (`Machine/Math32/HardCases.lean`). Each part of the
arguments has a theorem of its own (`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_tgammaf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_tgamma_25_df AArch64.Calls32.asif_tgamma_25_df,
  C.asif_tgamma_pos_df_regs AArch64.Calls32.asif_tgamma_pos_df_regs,
  C.asif_tgamma_sinpi_half_df AArch64.Calls32.asif_tgamma_sinpi_half_df]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xd08c, {
    vars := [(8, .word, 32), (9, .word, 31), (32, .half, 64)]
    regs := [(21, .node 21), (22, .node 22), (23, .node 23), (24, .node 24), (25, .node 25),
      (26, .node 26), (27, .node 27), (28, .node 28), (31, .plus 31 (2^64 - 80)),
      (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 80), .node 58), ((2^64 - 72), .node 56), ((2^64 - 64), .node 54),
      ((2^64 - 56), .node 52), ((2^64 - 48), .node 50), ((2^64 - 40), .node 48),
      ((2^64 - 32), .node 20), ((2^64 - 24), .node 19), ((2^64 - 16), .node 29),
      ((2^64 - 8), .node 30)] }),
  (0xd1f4, {
    vars := [(32, .s, 32), (34, .s, 32), (54, .s, 32), (56, .s, 32)]
    regs := [(21, .node 21), (22, .node 22), (23, .node 23), (24, .node 24), (25, .node 25),
      (26, .node 26), (27, .node 27), (28, .node 28), (31, .plus 31 (2^64 - 80)),
      (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 80), .node 58), ((2^64 - 72), .node 56), ((2^64 - 64), .node 54),
      ((2^64 - 56), .node 52), ((2^64 - 48), .node 50), ((2^64 - 40), .node 48),
      ((2^64 - 32), .node 20), ((2^64 - 24), .node 19), ((2^64 - 16), .node 29),
      ((2^64 - 8), .node 30)] })]

set_option maxRecDepth 50000 in
lift_loops F (A64.cfg32 callees) AArch64.Calls32.as_if_tgammaf_cr heads 4000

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
    lo w2 = fmul (lo x) 0x5f800000#32 ∧
    lo w3 = TgammaCall.quot (lo x) ∧
    Span.Is (lo x)
      [(0x25000000, 0x327fffff), (0xa5000000, 0xb27fffff)] ∧
    MathCore.as_if_tgammaf_cr (lo x) = TgammaCall.small (lo x)
  | _, _ => False

/-- It is smaller at the next cut. -/
def left (_ : List W64) (off : Nat) (_ : List W64) : Nat := cond (Nat.beq off 0xd08c) 1 0

set_option maxRecDepth 50000 in
theorem start : A64.StartOk callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads F.prog Inv := by
  unfold A64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, Tgammaf.source]
  generalize Tgammaf.main y = r
  word_cases [Tgammaf.start, ↓Tgammaf.cases, ASIF_BLOOM1_TGAMMA, ASIF_BLOOM2_TGAMMA,
    GammaCall.odd_shift, GammaCall.even_shift]

set_option maxRecDepth 50000 in
theorem part0 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x200001, 0x24ffffff)] := by
  unfold A64.PartAt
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
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part1 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x80200001, 0xa4ffffff)] := by
  unfold A64.PartAt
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
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part2 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x25000000, 0x327fffff)] := by
  unfold A64.PartAt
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
    simp only [h0, h1, h2, h3, e]
    clear e
    word_cases [TgammaCall.small, TgammaCall.above_half, TgammaCall.below_half, TgammaCall.step,
      GammaCall.in_place, TgammaCall.small_number, GammaMask.fraction]

set_option maxRecDepth 50000 in
theorem part3 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0xa5000000, 0xb27fffff)] := by
  unfold A64.PartAt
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
    simp only [h0, h1, h2, h3, e]
    clear e
    word_cases [TgammaCall.small, TgammaCall.above_half, TgammaCall.below_half, TgammaCall.step,
      GammaCall.in_place, TgammaCall.small_number, GammaMask.fraction]

set_option maxRecDepth 50000 in
theorem part4 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x32800000, 0x3effffff)] := by
  unfold A64.PartAt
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
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part5 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0xb2800000, 0xbeffffff)] := by
  unfold A64.PartAt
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
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part6 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x3f000000, 0x420c290f)] := by
  unfold A64.PartAt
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
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

set_option maxRecDepth 50000 in
theorem part7 : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0xbf000000, 0xc227ffff)] := by
  unfold A64.PartAt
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
      TgammaCall.sign_one, TgammaCall.signed_zero, TgammaCall.signed_one, TgammaCall.fraction_one]
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem rest : A64.PartAt callees
    (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) heads Inv left F.pieces
    [(0x0, 0x200000), (0x420c2910, 0x80200000), (0xc2280000, 0xffffffff)] := by
  unfold A64.PartAt
  loop_pieces
  · machine_goal [x] [v0, v1, v2]
    obtain ⟨_, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim
  · machine_goal [x] [w0, w1, w2, w3]
    obtain ⟨_, _, _, _, r, _⟩ := inv
    exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_tgammaf_cr AArch64.Calls32.as_if_tgammaf_cr) :=
  A64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x200001, 0x24ffffff)], [(0x80200001, 0xa4ffffff)], [(0x25000000, 0x327fffff)],
      [(0xa5000000, 0xb27fffff)], [(0x32800000, 0x3effffff)], [(0xb2800000, 0xbeffffff)],
      [(0x3f000000, 0x420c290f)], [(0xbf000000, 0xc227ffff)], [(0x0, 0x200000), (0x420c2910,
      0x80200000), (0xc2280000, 0xffffffff)]]
    (by decide +kernel) rfl ⟨part0, part1, part2, part3, part4, part5, part6, part7, rest, trivial⟩

end as_if_tgammaf_cr

end AsIf.AArch64.Machine32
