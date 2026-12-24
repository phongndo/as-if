import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Lgamma
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_lgamma_pos_df` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The number of factors in the loop depends on `y`, so the proof has an invariant for it
(`Machine/Math32/Lgamma.lean`).

The theorem has a condition on the arguments, `pre` of `C.asif_lgamma_pos_df` in Contracts.lean:
`Span.Is (lo y_hi) [(1, 0x7f800000)] ∧
Span.Is (cond (MathCore.fle 0x41200000#32 (lo y_hi)) 0#32 (lo y_lo))
[(0, 0x37800000), (0x80000000, 0xb7800000)]`. In numbers: `y_hi` is more than 0 and can be infinity,
and if it is less than 10, `y_lo` is from `-2^-16` to `2^-16`.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_pos_df

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f,
  C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_lgamma_log_df_pos logCallX64,
  C.asif_lgamma_2_div_t X86.Calls32.asif_lgamma_2_div_t,
  C.asif_lgamma_log1p_df X86.Calls32.asif_lgamma_log1p_df]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0xba49, {
    vars := [(3, .word, 32), (5, .word, 64), (14, .word, 32), (28, .half, 64), (29, .word, 64)]
    slots := [((2^64 - 96), .s, 32), ((2^64 - 92), .s, 32), ((2^64 - 88), .s, 64),
      ((2^64 - 72), .half, 64)]
    regs := [(4, .plus 4 (2^64 - 104)), (12, .node 12), (13, .node 13), (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 24), .node 3), ((2^64 - 16), .node 14),
      ((2^64 - 8), .node 5)] })]

lift_loops F (X64.cfg32 callees) X86.Calls32.asif_lgamma_pos_df heads 600

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [k, j, n, h, _, p, q, l,
    h2] => n = up (0#32 - lo k) ∧ lo h = lo x ∧ lo l = lo y ∧ lo h2 = lo x ∧
    Lgamma.At ⟨lo x, lo y⟩ (lo k) (lo j) (lo k - lo j + 1#32) ⟨lo p, lo q⟩
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [k, j, _, _, _, _, _, _, _] => (lo k - lo j + 1#32).toNat
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_lgamma_pos_df X86.Calls32.asif_lgamma_pos_df) := by
  refine X64.fn32_of_loops F.lifted h Inv left ?_ ?_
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
      rw [show toIntX (floorf (fadd (lo x) 0xbfc00000#32)) = Lgamma.count (lo x)
        from (f.same h1 h4).1]
      refine ⟨fun t => absurd (s.symm.trans t) Bool.false_ne_true, fun _ => ?_⟩
      simp -zeta only [AsIf.Machine.lo_up]
      have e : ∀ c : W, c - lo 1#64 + 1#32 = c := fun c => BitVec.sub_add_cancel c 1#32
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, g⟩ <;> first | rfl | trivial
  loop_pieces
  · machine_goal [x, y] [k, j, n, h, h1, p, q, l, h2]
    obtain ⟨hn, hh, hl, h2, g⟩ := inv
    subst hn
    rw [hh, hl, h2]
    simp -zeta only [AsIf.Machine.lo_up, Lgamma.one_less]
    refine ⟨fun t => ?_, fun t => ⟨⟨?_, ?_, ?_, ?_, g.next (Lgamma.go t)⟩, g.smaller⟩⟩
    · rw [Lgamma.stop t] at g
      obtain ⟨e, z⟩ := g.done
      refine ⟨z, ?_⟩
      rw [e]
      word_cases [Lgamma.last, Lgamma.factor]
    all_goals first | rfl | trivial

end asif_lgamma_pos_df

end AsIf.X86.Machine32
