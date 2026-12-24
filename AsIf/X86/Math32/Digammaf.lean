import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.OnParts
import AsIf.Machine.Math32.HardCases
import AsIf.Machine.Math32.GammaCall
import AsIf.Machine.Math32.GammaMask
import AsIf.Machine.Math32.DigammaCall
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Bessel
import AsIf.Machine.Math32.Lists

/-!
The x86-64 code of `as_if_digammaf_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut behind the table of hard cases (`Machine/Math32/HardCases.lean`). Each part of the
arguments has a theorem of its own (`Machine/Math32/OnParts.lean`).
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_digammaf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_mul X86.Calls32.asif_df_mul, C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_mc_sincos_reduced_regs X86.Calls32.asif_mc_sincos_reduced_regs,
  C.as_if_logf_cr X86.Calls32.as_if_logf_cr,
  C.asif_digamma_ge1_df X86.Calls32.asif_digamma_ge1_df,
  C.asif_digamma_pos_df X86.Calls32.asif_digamma_pos_df]

/-- What is in the registers and in the frame at the cut. -/
def heads : Heads := [(0x100b8, {
    vars := [(0, .word, 1), (5, .word, 31), (14, .word, 32), (24, .half, 64)]
    regs := [(4, .plus 4 (2^64 - 88)), (12, .node 12), (13, .node 13), (15, .node 15),
      (16, .const 0x7fc00000), (25, .node 17)]
    saved := [(0, .node 127), ((2^64 - 24), .node 3), ((2^64 - 16), .node 14),
      ((2^64 - 8), .node 5)] })]

set_option maxRecDepth 50000 in
lift_loops F (X64.cfg32 callees) X86.Calls32.as_if_digammaf_cr heads 4000

/-- Behind the table: the registers that are used later, and the C source at this place. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [v0, v1, v2, v3] =>
    v0 = up (lo x >>> 31) ∧ v1 = up (lo x &&& 0x7fffffff#32) ∧ v2 = up (lo x) ∧ lo v3 = lo x ∧
    Span.Is (lo x)
      [(0x1, 0x7f7fffff), (0x80000001, 0xcaffffff)] ∧
    MathCore.as_if_digammaf_cr (lo x) = Digammaf.main (lo x)
  | _, _ => False

/-- There is no jump back. -/
def left (_ : List W64) (_ : Nat) (_ : List W64) : Nat := 0

set_option maxRecDepth 50000 in
theorem start : X64.StartOk callees
    (C.as_if_digammaf_cr X86.Calls32.as_if_digammaf_cr) heads F.prog Inv := by
  unfold X64.StartOk
  machine_goal [x]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  simp only [AsIf.Machine.lo_up, Digammaf.source]
  generalize Digammaf.main y = r
  word_cases [Digammaf.start, ↓Digammaf.cases]

set_option maxRecDepth 50000 in
theorem part0 : X64.PartAt callees
    (C.as_if_digammaf_cr X86.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x1, 0x327fffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 r e s ⊢
  simp only [h0, h1, h2, h3, e]
  clear e
  have cot := DigammaCall.picot y
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit,
    GammaMask.below, GammaMask.fneg_nan]

set_option maxRecDepth 50000 in
theorem part1 : X64.PartAt callees
    (C.as_if_digammaf_cr X86.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x80000001, 0xb27fffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 r e s ⊢
  simp only [h0, h1, h2, h3, e]
  clear e
  have cot := DigammaCall.picot y
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit,
    GammaMask.below, GammaMask.fneg_nan]

set_option maxRecDepth 50000 in
theorem part2 : X64.PartAt callees
    (C.as_if_digammaf_cr X86.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x32800000, 0x7f7fffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 r e s ⊢
  simp only [h0, h1, h2, h3, e]
  clear e
  have cot := DigammaCall.picot y
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit,
    GammaMask.below, GammaMask.fneg_nan]

set_option maxRecDepth 50000 in
theorem part3 : X64.PartAt callees
    (C.as_if_digammaf_cr X86.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0xb2800000, 0xcaffffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3]
  obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
  obtain ⟨h0, h1, h2, h3, r, e⟩ := inv
  have s := hp.2.2
  simp only [On, AsIf.Machine.lo_up] at h0 h1 h2 h3 r e s ⊢
  simp only [h0, h1, h2, h3, e]
  clear e
  have cot := DigammaCall.picot y
  word_cases [Digammaf.main, asif_df_2sum, Bessel.neg_sub_clz, GammaCall.mask_bit,
    GammaMask.below, GammaMask.fneg_nan]

theorem rest : X64.PartAt callees
    (C.as_if_digammaf_cr X86.Calls32.as_if_digammaf_cr) heads Inv left F.pieces
    [(0x0, 0x0), (0x7f800000, 0x80000000), (0xcb000000, 0xffffffff)] := by
  unfold X64.PartAt
  loop_pieces
  machine_goal [x] [v0, v1, v2, v3]
  obtain ⟨_, _, _, _, r, _⟩ := inv
  exact (Span.Is.meet r hp.2.2 (by decide +kernel)).absurd.elim

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_digammaf_cr X86.Calls32.as_if_digammaf_cr) :=
  X64.fn32_of_loops_parts F.lifted h Inv left start
    [[(0x1, 0x327fffff)], [(0x80000001, 0xb27fffff)], [(0x32800000, 0x7f7fffff)], [(0xb2800000,
      0xcaffffff)], [(0x0, 0x0), (0x7f800000, 0x80000000), (0xcb000000, 0xffffffff)]]
    (by decide +kernel) rfl ⟨part0, part1, part2, part3, rest, trivial⟩

end as_if_digammaf_cr

end AsIf.X86.Machine32
