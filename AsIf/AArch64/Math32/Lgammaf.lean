import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.HardCases
import AsIf.Machine.Math32.GammaCall
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.LgammaCall
import AsIf.Machine.Math32.Lists

/-!
The AArch64 code of `as_if_lgammaf_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut behind the table of hard cases (`Machine/Math32/HardCases.lean`). Each part of the
arguments has a theorem of its own (`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_lgammaf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_lgamma_log_df_pos Math32.logCallA64,
  C.asif_lgamma_sinpi_half_df AArch64.Calls32.asif_lgamma_sinpi_half_df,
  C.asif_lgamma_2_div_t AArch64.Calls32.asif_lgamma_2_div_t,
  C.asif_lgamma_log1p_df AArch64.Calls32.asif_lgamma_log1p_df,
  C.asif_lgamma_pos_df AArch64.Calls32.asif_lgamma_pos_df]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0xdbf8, {
    vars := [(8, .word, 32), (9, .word, 31), (32, .half, 64)]
    regs := [(19, .node 19), (20, .node 20), (21, .node 21), (22, .node 22), (23, .node 23),
      (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27), (28, .node 28),
      (31, .plus 31 (2^64 - 64)), (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 64), .node 58), ((2^64 - 56), .node 56), ((2^64 - 48), .node 54),
      ((2^64 - 40), .node 52), ((2^64 - 32), .node 50), ((2^64 - 24), .node 48),
      ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]

set_option maxRecDepth 50000 in
lift_loops F (A64.cfg32 callees) AArch64.Calls32.as_if_lgammaf_cr heads 4000

/-- Behind the table: the registers that are used later, and the C source at this place. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [v0, v1, v2] =>
    v0 = up (lo x) ∧ v1 = up (lo x &&& 0x7fffffff#32) ∧ lo v2 = lo x ∧
    Span.Is (lo x)
      [(0x1, 0x7f7fffff), (0x80000001, 0xff7fffff)] ∧
    MathCore.as_if_lgammaf_cr (lo x) = Lgammaf.main (lo x)
  | _, _ => False

/-- There is no jump back. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
theorem start : A64.StartOk callees
    (C.as_if_lgammaf_cr AArch64.Calls32.as_if_lgammaf_cr) heads F.prog Inv := by
  unfold A64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, Lgammaf.source]
  generalize Lgammaf.main y = r
  word_cases [Lgammaf.start, ↓Lgammaf.cases]

set_option maxRecDepth 50000 in
theorem part0 : A64.PartAt callees
    (C.as_if_lgammaf_cr AArch64.Calls32.as_if_lgammaf_cr) heads Inv left F.pieces
    [(0x1, 0x7f7fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
  simp only [h0, h1, h2, e]
  clear e
  have sine := LgammaCall.sine y
  have next := LgammaCall.next y
  have low := LgammaCall.low y
  have turn := LgammaCall.turn y
  word_cases [Lgammaf.main, asif_df_2sum, Bool.cond_self, LgammaCall.trunc_whole,
    LgammaCall.trunc_not_below, LgammaCall.trunc_above]

set_option maxRecDepth 50000 in
theorem part1 : A64.PartAt callees
    (C.as_if_lgammaf_cr AArch64.Calls32.as_if_lgammaf_cr) heads Inv left F.pieces
    [(0x80000001, 0xbeffffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
  simp only [h0, h1, h2, e]
  clear e
  have sine := LgammaCall.sine y
  have next := LgammaCall.next y
  have low := LgammaCall.low y
  have turn := LgammaCall.turn y
  word_cases [Lgammaf.main, asif_df_2sum, Bool.cond_self, LgammaCall.trunc_whole,
    LgammaCall.trunc_not_below, LgammaCall.trunc_above]

set_option maxRecDepth 50000 in
theorem part2 : A64.PartAt callees
    (C.as_if_lgammaf_cr AArch64.Calls32.as_if_lgammaf_cr) heads Inv left F.pieces
    [(0xbf000000, 0xff7fffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 r e s ⊢
  simp only [h0, h1, h2, e]
  clear e
  have sine := LgammaCall.sine y
  have next := LgammaCall.next y
  have low := LgammaCall.low y
  have turn := LgammaCall.turn y
  word_cases [Lgammaf.main, asif_df_2sum, Bool.cond_self, LgammaCall.trunc_whole,
    LgammaCall.trunc_not_below, LgammaCall.trunc_above]

theorem rest : A64.PartAt callees
    (C.as_if_lgammaf_cr AArch64.Calls32.as_if_lgammaf_cr) heads Inv left F.pieces
    [(0x0, 0x0), (0x7f800000, 0x80000000), (0xff800000, 0xffffffff)] := by
  unfold A64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2]
  obtain ⟨_, _, _, r, _⟩ := inv
  exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_lgammaf_cr AArch64.Calls32.as_if_lgammaf_cr) :=
  A64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x1, 0x7f7fffff)], [(0x80000001, 0xbeffffff)], [(0xbf000000, 0xff7fffff)], [(0x0, 0x0),
      (0x7f800000, 0x80000000), (0xff800000, 0xffffffff)]]
    (by decide +kernel) rfl ⟨part0, part1, part2, rest, trivial⟩

end as_if_lgammaf_cr

end AsIf.AArch64.Machine32
