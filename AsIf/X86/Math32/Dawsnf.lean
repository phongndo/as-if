import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.DawsnRange
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `as_if_dawsnf_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut at the head of the loop that all large arguments share and at the last addition,
which gives a number (`Machine/Math32/DawsnRange.lean`).
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_dawsnf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_mc_dawson_tail X86.Calls32.asif_mc_dawson_tail]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0x12f7c, {
    vars := [(0, .word, 32), (3, .word, 32), (5, .word, 32), (24, .half, 32), (25, .word, 63),
      (28, .half, 64)]
    regs := [(4, .plus 4 (2^64 - 72)), (12, .node 12), (13, .node 13), (14, .node 14),
      (15, .node 15), (29, .node 17)]
    saved := [(0, .node 127), ((2^64 - 16), .node 3), ((2^64 - 8), .node 5)] }),
  (0x13089, {
    vars := [(5, .word, 32), (16, .s, 32), (20, .s, 32)]
    regs := [(4, .plus 4 (2^64 - 72)), (12, .node 12), (13, .node 13), (14, .node 14),
      (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 16), .node 3), ((2^64 - 8), .node 5)] })]

set_option maxRecDepth 50000 in
lift_loops F (X64.cfg32 callees) X86.Calls32.as_if_dawsnf_cr heads 4000

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [_, _, s, a, _, v] =>
    lo s = lo x &&& 0x80000000#32 ∧ lo a = lo x &&& 0x7fffffff#32 ∧ lo v = lo x ∧
    Span.Is (lo x &&& 0x7fffffff#32) [(0x39000000, 0x467fffff)] ∧
      MathCore.as_if_dawsnf_cr (lo x) = Dawsn.last (lo x)
  | [x], [s, h, l] => lo s = lo x &&& 0x80000000#32 ∧ fadd (lo h) (lo l) =
      fadd (Dawsn.value (lo x &&& 0x7fffffff#32)).hi (Dawsn.value (lo x &&& 0x7fffffff#32)).lo ∧
    Span.Is (lo x &&& 0x7fffffff#32) [(0x39000000, 0x467fffff)] ∧
      MathCore.as_if_dawsnf_cr (lo x) = Dawsn.last (lo x)
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (off : Nat) (_ : List W64) : Nat := cond (Nat.beq off 0x12f7c) 1 0

set_option maxRecDepth 50000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_dawsnf_cr X86.Calls32.as_if_dawsnf_cr) := by
  refine X64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp only [AsIf.Machine.lo_up, Dawsn.source]
    generalize Dawsn.last y = r
    word_cases [Dawsn.outer, Dawsn.tail_number, Dawsn.scale_number]
  loop_pieces
  · machine_goal [x] [u1, u2, s, a, u3, v]
    obtain ⟨hs, ha, hv, r, e⟩ := inv
    simp only [hs, ha, hv, AsIf.Machine.lo_up]
    word_cases [Dawsn.value, Dawsn.tail, asif_dawsn_eval_df_poly, asif_df_2prod, (e)]
  · machine_goal [x] [s, h, l]
    obtain ⟨hs, e, r, g⟩ := inv
    have n := Dawsn.number r
    rw [← e] at n
    rw [g]
    word_cases [Dawsn.last, (hs), (n), ← e]

end as_if_dawsnf_cr

end AsIf.X86.Machine32
