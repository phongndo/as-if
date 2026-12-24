import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.HardCases
import AsIf.Machine.Math32.GammaCall
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Bessel
import AsIf.Machine.Math32.Lists

/-!
The AArch64 code of `as_if_digammaf_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut behind the table of hard cases (`Machine/Math32/HardCases.lean`). Each part of the
arguments has a theorem of its own (`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_digammaf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_mc_sincos_reduced_regs AArch64.Calls32.asif_mc_sincos_reduced_regs,
  C.as_if_logf_cr AArch64.Calls32.as_if_logf_cr,
  C.asif_digamma_ge1_df AArch64.Calls32.asif_digamma_ge1_df,
  C.asif_digamma_pos_df AArch64.Calls32.asif_digamma_pos_df]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0x11bdc, {
    vars := [(8, .word, 31), (19, .word, 32), (32, .half, 64)]
    regs := [(23, .node 23), (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27),
      (28, .node 28), (31, .plus 31 (2^64 - 80)), (56, .node 56), (58, .node 58),
      (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 80), .node 54), ((2^64 - 72), .node 52), ((2^64 - 64), .node 50),
      ((2^64 - 56), .node 48), ((2^64 - 48), .node 22), ((2^64 - 40), .node 21),
      ((2^64 - 32), .node 20), ((2^64 - 24), .node 19), ((2^64 - 16), .node 29),
      ((2^64 - 8), .node 30)] })]

set_option maxRecDepth 50000 in
lift_loops F (A64.cfg32 callees) AArch64.Calls32.as_if_digammaf_cr heads 4000

/-- Behind the table: the registers that are used later, and the C source at this place. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [v0, v1, v2] =>
    v0 = up (lo x &&& 0x7fffffff#32) ∧ v1 = up (lo x) ∧ lo v2 = lo x ∧
    Span.Is (lo x)
      [(0x1, 0x7f7fffff), (0x80000001, 0xcaffffff)] ∧
    MathCore.as_if_digammaf_cr (lo x) = Digammaf.main (lo x)
  | _, _ => False

/-- There is no jump back. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
theorem start : A64.StartOk callees
    (C.as_if_digammaf_cr AArch64.Calls32.as_if_digammaf_cr) heads F.prog Inv := by
  unfold A64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, Digammaf.source]
  generalize Digammaf.main y = r
  word_cases [Digammaf.start, ↓Digammaf.cases]

set_option maxRecDepth 50000 in
theorem part0 : A64.PartAt callees
    (C.as_if_digammaf_cr AArch64.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x1, 0x327fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
  simp only [h0, h1, h2, e]
  clear e
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit]

set_option maxRecDepth 50000 in
theorem part1 : A64.PartAt callees
    (C.as_if_digammaf_cr AArch64.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x80000001, 0xb27fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
  simp only [h0, h1, h2, e]
  clear e
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit]

set_option maxRecDepth 50000 in
theorem part2 : A64.PartAt callees
    (C.as_if_digammaf_cr AArch64.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x32800000, 0x7f7fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
  simp only [h0, h1, h2, e]
  clear e
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit]

set_option maxRecDepth 50000 in
theorem part3 : A64.PartAt callees
    (C.as_if_digammaf_cr AArch64.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0xb2800000, 0xcaffffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
  simp only [h0, h1, h2, e]
  clear e
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit]

theorem rest : A64.PartAt callees
    (C.as_if_digammaf_cr AArch64.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x0, 0x0), (0x7f800000, 0x80000000), (0xcb000000, 0xffffffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨_, _, _, r, _⟩ := inv
  exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_digammaf_cr AArch64.Calls32.as_if_digammaf_cr) :=
  A64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x1, 0x327fffff)], [(0x80000001, 0xb27fffff)], [(0x32800000, 0x7f7fffff)], [(0xb2800000,
      0xcaffffff)], [(0x0, 0x0), (0x7f800000, 0x80000000), (0xcb000000, 0xffffffff)]]
    (by decide +kernel) rfl ⟨part0, part1, part2, part3, rest, trivial⟩

end as_if_digammaf_cr

end AsIf.AArch64.Machine32
