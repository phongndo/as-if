import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.E1e
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_e1e_gt_df` computes the definition in Source.lean. The premise is the same
statement for the functions that the code calls. The number of rounds depends on `x`, so the proof
has an invariant for each of the two loops (`Machine/Math32/E1e.lean`).
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_e1e_gt_df

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_div X86.Calls32.asif_df_div]
/-- The two loops: what is in the registers and in the frame at each head. -/
def heads : Heads := [(0x11cbf, {
    vars := [(3, .word, 64), (5, .word, 64), (16, .s, 64), (20, .s, 64), (40, .s, 64),
      (41, .word, 64)]
    slots := [((2^64 - 20), .s, 64)]
    regs := [(4, .plus 4 (2^64 - 24)), (12, .node 12), (13, .node 13), (14, .node 14),
      (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 16), .node 3), ((2^64 - 8), .node 5)] }),
  (0x11c8a, {
    vars := [(0, .word, 32), (1, .word, 32), (16, .s, 64), (40, .s, 64)]
    regs := [(4, .plus 4 (2^64 - 24)), (12, .node 12), (13, .node 13), (14, .node 14),
      (15, .node 15), (20, .const 0), (41, .node 17), (76, .node 76), (77, .node 77)]
    saved := [(0, .node 127), ((2^64 - 16), .node 3), ((2^64 - 8), .node 5)] })]

lift_loops F (X64.cfg32 callees) X86.Calls32.asif_e1e_gt_df heads 600

/-- At a head: the state of the C source after some rounds. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [k, j, c, y] => y = x ∧ k = up (lo k) ∧ lo j = 2#32 * lo k + 1#32 ∧
    E1e.Tail (lo x) (lo k) (lo c)
  | [x], [k, j, u, v, y, _, z] => y = x ∧ z = x ∧ k = up (lo k) ∧ lo j = 2#32 * lo k + 1#32 ∧
    E1e.Main (lo x) (lo k) ⟨lo u, lo v⟩
  | _, _ => False
/-- It is smaller at the next head. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [k, _, _, _] => 100 + (lo k).toNat
  | k::_ => (lo k).toNat
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_e1e_gt_df X86.Calls32.asif_e1e_gt_df) := by
  refine X64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    refine ⟨fun h => ⟨rfl, rfl, rfl, rfl, E1e.Main.start h⟩, fun h => ?_⟩
    have e : ∀ n, E1e.count (lo x) = lo n → n = 18#64 ∨ n = 32#64 ∨ n = 52#64 →
        x = x ∧ n = up (lo n) ∧ lo (up (lo n <<< 1 + 1#32)) = 2#32 * lo n + 1#32 ∧
          E1e.Tail (lo x) (lo n) (lo 0#64) := by
      rintro n e (rfl | rfl | rfl)
      · exact ⟨rfl, rfl, rfl, .start e (.inl rfl)⟩
      · exact ⟨rfl, rfl, rfl, .start e (.inr (.inl rfl))⟩
      · exact ⟨rfl, rfl, rfl, .start e (.inr (.inr rfl))⟩
    refine e _ ?_ ?_
    · unfold E1e.count
      rw [h]
      cases fle 0x40c00000#32 (lo x) <;> cases fle 0x40200000#32 (lo x) <;> rfl
    · cases fle 0x40c00000#32 (lo x) <;> cases fle 0x40200000#32 (lo x) <;> decide
  loop_pieces
  · machine_goal [x] [k, j, u, v, y, z, q]
    obtain ⟨rfl, rfl, hk, hj, g⟩ := inv
    have le := g.le
    rw [hj]
    intro w3 w4 w7 w8 w11 w14 w15
    have e : DF.mk w14 w15 = E1e.step (lo q) (lo k) ⟨lo u, lo v⟩ :=
      congrArg (fun s => asif_df_div _ (asif_df_add s _)) (E1e.sum_eq ..)
    clear_value w14 w15
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [g.done (E1e.two_yes t), ← e]
      have := congrArg
        (fun s => asif_df_div ⟨0x3f800000#32, 0#32⟩ (asif_df_add s ⟨fneg w14, fneg w15⟩))
        (E1e.sum_eq (lo q) 0x3f800000#32)
      exact ⟨congrArg DF.hi this, congrArg DF.lo this⟩
    · have t := E1e.two_no t
      simp only [AsIf.Machine.lo_up, true_and]
      rw [e, E1e.pred le.1]
      exact ⟨⟨E1e.twice_pred _, g.next t⟩, by omega⟩
  · machine_goal [x] [k, j, c, y]
    obtain ⟨rfl, hk, hj, g⟩ := inv
    have le := g.le
    rw [hj]
    intro w1
    have lt : k.toNat = (lo k).toNat := (congrArg BitVec.toNat hk).trans (toNat_up _)
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have t := of_decide_eq_true t
      have g := g.done (lt ▸ t)
      rw [show E1e.tail (lo y) (lo k) (lo c) = lo (up w1) from (Machine.lo_up w1).symm] at g
      exact ⟨⟨rfl, rfl, rfl, rfl, g⟩, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 100 _)⟩
    · have t := of_decide_eq_false t
      have t : 18 ≤ (lo k).toNat := lt ▸ Nat.le_of_not_lt t
      simp only [AsIf.Machine.lo_up, true_and]
      rw [E1e.pred (by omega)]
      exact ⟨⟨E1e.twice_pred _, g.next t⟩, by omega⟩

end asif_e1e_gt_df

end AsIf.X86.Machine32
