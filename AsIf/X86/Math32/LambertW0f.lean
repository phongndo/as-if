import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Lambert
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `as_if_lambert_w0f_cr` computes the definition in Source.lean, if
`Lambert.InRange` holds. That premise is about the definition only: the iterates that it converts to
integers are not large. real/AsIfReal/Machine/LambertW0f.lean proves it and has the theorem without
it. The other premise is the same statement for the functions that the code calls.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_lambert_w0f_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f,
  C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_exp_df_scaled_regs X86.Calls32.asif_exp_df_scaled_regs,
  C.as_if_logf_cr X86.Calls32.as_if_logf_cr,
  C.as_if_rsqrtf_cr X86.Calls32.as_if_rsqrtf_cr]
def heads : Heads := [(0x11524, {
    vars := [(3, .word, 32), (16, .s, 32), (20, .s, 64)]
    slots := [((2^64 - 40), .half, 64)]
    regs := [(4, .plus 4 (2^64 - 56)), (5, .node 5), (12, .node 12), (13, .node 13),
      (14, .node 14), (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 8), .node 3)] })]
lift_loops F (X64.cfg32 callees) X86.Calls32.as_if_lambert_w0f_cr heads 4000

/-- In each round: the argument, and the rounds that are left from the pair on. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [c, p, q, h] => lo h = lo x ∧ Lambert.Go (lo x) (lo c) ⟨lo p, lo q⟩
  | _, _ => False

def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [c, _, _, _] => (lo c).toNat
  | _ => 0

theorem fn_of_range (range : Lambert.InRange) {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_lambert_w0f_cr X86.Calls32.as_if_lambert_w0f_cr) := by
  refine X64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp only [AsIf.Machine.lo_up, Lambert.source]
    word_cases [Lambert.outer, Lambert.guess, Lambert.Go.enter range, Lambert.log_number range,
      Lambert.number_above]
  loop_pieces
  · machine_goal [x] [c, p, q, h]
    obtain ⟨hh, g⟩ := inv
    refine ⟨g.now, ?_⟩
    simp only [hh, Lambert.minus_power, fmul_fneg_left, Lambert.add_product', Lambert.eta,
      AsIf.Machine.lo_up]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [g.done t]
      simp only [Lambert.round, Lambert.minus_zero, Lambert.minus_half]
    · have n := g.next t
      have := g.less
      simp only [Lambert.round, Lambert.minus_zero, Lambert.minus_half] at n
      exact ⟨⟨trivial, n⟩, by omega⟩

end as_if_lambert_w0f_cr

end AsIf.X86.Machine32
