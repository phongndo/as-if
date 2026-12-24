import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Trigamma
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_trigamma_ge1_df` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The loop adds 1 to `x` until it is at least 10. The condition of the contract gives that it ends
(`Machine/Math32/Trigamma.lean`).

The theorem has a condition on the arguments, `pre` of `C.asif_trigamma_ge1_df` in Contracts.lean:
`Span.Is (lo x_hi) [(0x3f000000, 0x7f800000)] ∧
Span.Is (cond (MathCore.flt (lo x_hi) 0x41200000#32) (lo x_lo) 0#32)
[(0, 0x35800000), (0x80000000, 0xb5800000)]`. In numbers: `x_hi` is from 0.5 to infinity, and if it
is less than 10, `x_lo` is from `-2^-20` to `2^-20`.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_trigamma_ge1_df

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f,
  C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f,
  C.asif_df_div X86.Calls32.asif_df_div]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0x1037e, {
    vars := [(24, .s, 64), (25, .word, 64), (28, .s, 64), (29, .word, 64)]
    slots := [((2^64 - 32), .s, 32), ((2^64 - 28), .s, 32)]
    regs := [(3, .node 3), (4, .plus 4 (2^64 - 40)), (5, .node 5), (12, .node 12),
      (13, .node 13), (14, .node 14), (15, .node 15)]
    saved := [(0, .node 127)] })]

lift_loops F (X64.cfg32 callees) X86.Calls32.asif_trigamma_ge1_df heads 600

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [u, _, v, _, b, a] => Trigamma.At ⟨lo x, lo y⟩ (⟨lo a, lo b⟩, ⟨lo u, lo v⟩) ∧
    flt (lo u) 0x41200000#32 = true
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [u, _, v, _, b, a] => Trigamma.left (⟨lo a, lo b⟩, ⟨lo u, lo v⟩)
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_trigamma_ge1_df X86.Calls32.asif_trigamma_ge1_df) := by
  refine X64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x, y]
    have g : Trigamma.At ⟨lo x, lo y⟩ _ := Trigamma.start (Trigamma.ends_of hp.2.1 hp.2.2)
    refine ⟨fun t => ⟨g, t⟩, fun t => ?_⟩
    rw [g.done t]
    word_cases [Trigamma.last]
  loop_pieces
  · machine_goal [x, y] [u, w1, v, w2, b, a]
    obtain ⟨g, less⟩ := inv
    have g := g.next less
    simp only [AsIf.Machine.lo_up]
    intro _ _
    refine ⟨fun t => ⟨⟨g.1, t⟩, g.2⟩, fun t => ?_⟩
    rw [g.1.done t]
    word_cases [Trigamma.last, Trigamma.round]

end asif_trigamma_ge1_df

end AsIf.X86.Machine32
