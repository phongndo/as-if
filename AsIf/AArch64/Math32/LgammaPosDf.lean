import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Lgamma
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_lgamma_pos_df` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The number of factors in the loop depends on `y`, so the proof has an invariant for it
(`Machine/Math32/Lgamma.lean`).

The theorem has a condition on the arguments, `pre` of `C.asif_lgamma_pos_df` in Contracts.lean:
`Span.Is (lo y_hi) [(1, 0x7f800000)] ∧
Span.Is (cond (MathCore.fle 0x41200000#32 (lo y_hi)) 0#32 (lo y_lo))
[(0, 0x37800000), (0x80000000, 0xb7800000)]`. In numbers: `y_hi` is more than 0 and can be infinity,
and if it is less than 10, `y_lo` is from `-2^-16` to `2^-16`.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_pos_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_lgamma_log_df_pos logCallA64,
  C.asif_lgamma_2_div_t AArch64.Calls32.asif_lgamma_2_div_t,
  C.asif_lgamma_log1p_df AArch64.Calls32.asif_lgamma_log1p_df]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0xda20, {
    vars := [(19, .word, 32), (20, .word, 64), (21, .word, 32), (48, .s, 64), (50, .half, 64),
      (52, .s, 64), (54, .s, 64)]
    regs := [(23, .node 23), (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27),
      (28, .node 28), (31, .plus 31 (2^64 - 96)), (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 96), .node 58), ((2^64 - 88), .node 56), ((2^64 - 80), .node 54),
      ((2^64 - 72), .node 52), ((2^64 - 64), .node 50), ((2^64 - 56), .node 48),
      ((2^64 - 48), .node 22), ((2^64 - 40), .node 21), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]

lift_loops F (A64.cfg32 callees) AArch64.Calls32.asif_lgamma_pos_df heads 600

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [k, j, m, l, h, q, p] => m = up (lo m) ∧ lo l = lo y ∧ lo h = lo x ∧
    Lgamma.At ⟨lo x, lo y⟩ (lo k) (lo j) (lo m) ⟨lo p, lo q⟩
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [_, _, m, _, _, _, _] => (lo m).toNat
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_lgamma_pos_df AArch64.Calls32.asif_lgamma_pos_df) := by
  refine A64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x, y]
    have f : Lgamma.Fine ⟨lo x, lo y⟩ := hp.2
    refine ⟨fun h1 => ⟨f.first, ?_⟩, fun h1 => ⟨fun h2 => ?_, fun h2 =>
      ⟨fun h3 => ?_, fun h3 => ⟨fun h4 => ?_, fun h4 => ?_⟩⟩⟩⟩
    · word_cases [asif_lgamma_pos_df]
    · refine ⟨f.first, f.half h1 h2, ?_⟩
      word_cases [asif_lgamma_pos_df]
    · refine ⟨f.middle h1 h2 h3, ?_⟩
      word_cases [asif_lgamma_pos_df]
    · word_cases [asif_lgamma_pos_df]
    · have g := Lgamma.start f h1 h2 h3 h4
      have s := (f.good h1 h4).some
      rw [show toIntA (floorf (fadd (lo x) 0xbfc00000#32)) = Lgamma.count (lo x)
        from (f.same h1 h4).2]
      refine ⟨fun t => absurd (s.symm.trans t) Bool.false_ne_true, fun _ => ?_⟩
      simp -zeta only [AsIf.Machine.lo_up]
      refine ⟨?_, ?_, ?_, g⟩ <;> first | rfl | trivial
  loop_pieces
  · machine_goal [x, y] [k, j, m, l, h, q, p]
    obtain ⟨hm, hl, hh, g⟩ := inv
    rw [hh, hl, g.unsigned]
    simp -zeta only [AsIf.Machine.lo_up]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have t : lo m = 1#32 := congrArg lo (eq_of_beq t)
      rw [t] at g
      obtain ⟨e, z⟩ := g.done
      refine ⟨z, ?_⟩
      rw [e]
      word_cases [Lgamma.last, Lgamma.factor]
    · have t : lo m ≠ 1#32 := fun e =>
        have e : m = up 1#32 := hm.trans (congrArg up e)
        ne_of_beq_false t e
      refine ⟨⟨?_, ?_, ?_, g.next t⟩, g.smaller⟩ <;> first | rfl | trivial

end asif_lgamma_pos_df

end AsIf.AArch64.Machine32
