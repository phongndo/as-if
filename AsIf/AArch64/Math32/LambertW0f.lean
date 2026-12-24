import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Lambert
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `as_if_lambert_w0f_cr` computes the definition in Source.lean, if
`Lambert.InRange` holds. That premise is about the definition only: the iterates that it converts to
integers are not large. real/AsIfReal/Machine/LambertW0f.lean proves it and has the theorem without
it. The other premise is the same statement for the functions that the code calls.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_lambert_w0f_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs,
  C.as_if_logf_cr AArch64.Calls32.as_if_logf_cr,
  C.as_if_rsqrtf_cr AArch64.Calls32.as_if_rsqrtf_cr]
def heads : Heads := [(0x12f80, {
    vars := [(19, .word, 32), (50, .s, 32), (52, .s, 64), (54, .half, 64)]
    regs := [(20, .const 0xbf800000), (21, .node 21), (22, .node 22), (23, .node 23),
      (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27), (28, .node 28),
      (31, .plus 31 (2^64 - 112))]
    saved := [((2^64 - 96), .node 62), ((2^64 - 88), .node 60), ((2^64 - 80), .node 58),
      ((2^64 - 72), .node 56), ((2^64 - 64), .node 54), ((2^64 - 56), .node 52),
      ((2^64 - 48), .node 50), ((2^64 - 40), .node 48), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]
lift_loops F (A64.cfg32 callees) AArch64.Calls32.as_if_lambert_w0f_cr heads 4000

/-- In each round: the argument, and the rounds that are left from the pair on. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [c, p, q, h] => lo h = lo x ∧ c = up (lo c) ∧ Lambert.Go (lo x) (lo c) ⟨lo p, lo q⟩
  | _, _ => False

def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [c, _, _, _] => (lo c).toNat
  | _ => 0

theorem fn_of_range (range : Lambert.InRange) {E : Env} {Ab : State → Prop}
    (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_lambert_w0f_cr AArch64.Calls32.as_if_lambert_w0f_cr) := by
  refine A64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    obtain ⟨y, rfl⟩ : ∃ y : W, x = up y := ⟨lo x, (List.cons.inj hp.1).1.symm⟩
    simp only [AsIf.Machine.lo_up, Lambert.source]
    word_cases [Lambert.outer, Lambert.guess, Lambert.Go.enter range, Lambert.log_number range,
      Lambert.number_above]
  loop_pieces
  · machine_goal [x] [c, p, q, h]
    obtain ⟨hh, hc, g⟩ := inv
    refine ⟨g.now, ?_⟩
    simp only [hh, Lambert.last_round hc, Lambert.minus_power, fmul_fneg_right,
      Lambert.add_product, Lambert.eta, AsIf.Machine.lo_up]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [g.done t]
      simp only [Lambert.round, Lambert.minus_zero, Lambert.minus_half]
    · have n := g.next t
      have := g.less
      simp only [Lambert.round, Lambert.minus_zero, Lambert.minus_half] at n
      exact ⟨⟨trivial, trivial, n⟩, by omega⟩

end as_if_lambert_w0f_cr

end AsIf.AArch64.Machine32
