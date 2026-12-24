import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.DawsnRange
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `as_if_dawsnf_cr` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The proof is cut at the head of the loop that all large arguments share and at the last addition,
which gives a number (`Machine/Math32/DawsnRange.lean`).
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_dawsnf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_mc_dawson_tail AArch64.Calls32.asif_mc_dawson_tail]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0x14aec, {
    vars := [(19, .word, 31), (20, .word, 32), (32, .half, 64), (48, .word, 31)]
    regs := [(21, .node 21), (22, .node 22), (23, .node 23), (24, .node 24), (25, .node 25),
      (26, .node 26), (27, .node 27), (28, .node 28), (29, .node 29),
      (31, .plus 31 (2^64 - 96)), (50, .node 50)]
    saved := [((2^64 - 96), .node 62), ((2^64 - 88), .node 60), ((2^64 - 80), .node 58),
      ((2^64 - 72), .node 56), ((2^64 - 64), .node 54), ((2^64 - 56), .node 52),
      ((2^64 - 48), .node 50), ((2^64 - 40), .node 48), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] }),
  (0x14be0, {
    vars := [(20, .word, 32), (32, .s, 32), (34, .s, 32)]
    regs := [(21, .node 21), (22, .node 22), (23, .node 23), (24, .node 24), (25, .node 25),
      (26, .node 26), (27, .node 27), (28, .node 28), (31, .plus 31 (2^64 - 96))]
    saved := [((2^64 - 96), .node 62), ((2^64 - 88), .node 60), ((2^64 - 80), .node 58),
      ((2^64 - 72), .node 56), ((2^64 - 64), .node 54), ((2^64 - 56), .node 52),
      ((2^64 - 48), .node 50), ((2^64 - 40), .node 48), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]

set_option maxRecDepth 50000 in
lift_loops F (A64.cfg32 callees) AArch64.Calls32.as_if_dawsnf_cr heads 4000

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [a, s, v, b] => lo s = lo x &&& 0x80000000#32 ∧ lo a = lo x &&& 0x7fffffff#32 ∧
    lo b = lo x &&& 0x7fffffff#32 ∧ lo v = lo x ∧
    Span.Is (lo x &&& 0x7fffffff#32) [(0x39000000, 0x467fffff)] ∧
      MathCore.as_if_dawsnf_cr (lo x) = Dawsn.last (lo x)
  | [x], [s, h, l] => lo s = lo x &&& 0x80000000#32 ∧ fadd (lo h) (lo l) =
      fadd (Dawsn.value (lo x &&& 0x7fffffff#32)).hi (Dawsn.value (lo x &&& 0x7fffffff#32)).lo ∧
    Span.Is (lo x &&& 0x7fffffff#32) [(0x39000000, 0x467fffff)] ∧
      MathCore.as_if_dawsnf_cr (lo x) = Dawsn.last (lo x)
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (off : Nat) (_ : List W64) : Nat := cond (Nat.beq off 0x14aec) 1 0

set_option maxRecDepth 50000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_dawsnf_cr AArch64.Calls32.as_if_dawsnf_cr) := by
  refine A64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp only [AsIf.Machine.lo_up, Dawsn.source]
    generalize Dawsn.last y = r
    word_cases [Dawsn.outer, Dawsn.tail_number, Dawsn.scale_number]
  loop_pieces
  · machine_goal [x] [a, s, v, b]
    obtain ⟨hs, ha, hb, hv, r, e⟩ := inv
    simp only [hs, hb, hv, AsIf.Machine.lo_up]
    word_cases [Dawsn.value, Dawsn.tail, asif_dawsn_eval_df_poly, asif_df_2prod, (e)]
  · machine_goal [x] [s, h, l]
    obtain ⟨hs, e, r, g⟩ := inv
    have n := Dawsn.number r
    rw [← e] at n
    rw [g]
    word_cases [Dawsn.last, (hs), (n), ← e]

end as_if_dawsnf_cr

end AsIf.AArch64.Machine32
