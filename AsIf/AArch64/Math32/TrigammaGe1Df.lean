import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Trigamma
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_trigamma_ge1_df` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The loop adds 1 to `x` until it is at least 10. The condition of the contract gives that it ends
(`Machine/Math32/Trigamma.lean`).

The theorem has a condition on the arguments, `pre` of `C.asif_trigamma_ge1_df` in Contracts.lean:
`Span.Is (lo x_hi) [(0x3f000000, 0x7f800000)] ∧
Span.Is (cond (MathCore.flt (lo x_hi) 0x41200000#32) (lo x_lo) 0#32)
[(0, 0x35800000), (0x80000000, 0xb5800000)]`. In numbers: `x_hi` is from 0.5 to infinity, and if it
is less than 10, `x_lo` is from `-2^-20` to `2^-20`.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_trigamma_ge1_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0x11e44, {
    vars := [(32, .s, 64), (34, .s, 64), (48, .s, 64), (50, .s, 64)]
    regs := [(19, .node 19), (20, .node 20), (21, .node 21), (22, .node 22), (23, .node 23),
      (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27), (28, .node 28),
      (31, .plus 31 (2^64 - 96)), (56, .const 0x41200000)]
    saved := [((2^64 - 80), .node 62), ((2^64 - 72), .node 60), ((2^64 - 64), .node 58),
      ((2^64 - 56), .node 56), ((2^64 - 48), .node 54), ((2^64 - 40), .node 52),
      ((2^64 - 32), .node 50), ((2^64 - 24), .node 48), ((2^64 - 16), .node 29),
      ((2^64 - 8), .node 30)] })]

lift_loops F (A64.cfg32 callees) AArch64.Calls32.asif_trigamma_ge1_df heads 600

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [u, v, b, a] => Trigamma.At ⟨lo x, lo y⟩ (⟨lo a, lo b⟩, ⟨lo u, lo v⟩) ∧
    flt (lo u) 0x41200000#32 = true
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [u, v, b, a] => Trigamma.left (⟨lo a, lo b⟩, ⟨lo u, lo v⟩)
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_trigamma_ge1_df AArch64.Calls32.asif_trigamma_ge1_df) := by
  refine A64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x, y]
    have g : Trigamma.At ⟨lo x, lo y⟩ _ := Trigamma.start (Trigamma.ends_of hp.2.1 hp.2.2)
    refine ⟨fun t => ⟨g, t⟩, fun t => ?_⟩
    rw [g.done t]
    word_cases [Trigamma.last]
  loop_pieces
  · machine_goal [x, y] [u, v, b, a]
    obtain ⟨g, less⟩ := inv
    have g := g.next less
    simp -zeta only [AsIf.Machine.lo_up]
    refine ⟨fun t => ⟨⟨g.1, t⟩, g.2⟩, fun t => ?_⟩
    rw [g.1.done t]
    word_cases [Trigamma.last, Trigamma.round]

end asif_trigamma_ge1_df

end AsIf.AArch64.Machine32
