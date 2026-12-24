import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.E1e
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_e1e_gt_df` computes the definition in Source.lean. The premise is the same
statement for the functions that the code calls. The number of rounds depends on `x`, so the proof
has an invariant for each of the two loops (`Machine/Math32/E1e.lean`).
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_e1e_gt_df

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_div AArch64.Calls32.asif_df_div]
/-- The two loops: what is in the registers and in the frame at each head. -/
def heads : Heads := [(0x13724, {
    vars := [(19, .word, 64), (20, .word, 64), (32, .s, 64), (34, .s, 64), (48, .s, 64)]
    regs := [(21, .node 21), (22, .node 22), (23, .node 23), (24, .node 24), (25, .node 25),
      (26, .node 26), (27, .node 27), (28, .node 28), (31, .plus 31 (2^64 - 48)),
      (52, .node 52), (54, .node 54), (56, .node 56), (58, .node 58), (60, .node 60),
      (62, .node 62)]
    saved := [((2^64 - 48), .node 50), ((2^64 - 40), .node 48), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] }),
  (0x136e4, {
    vars := [(8, .word, 32), (9, .word, 32), (32, .s, 64), (48, .s, 64)]
    regs := [(21, .node 21), (22, .node 22), (23, .node 23), (24, .node 24), (25, .node 25),
      (26, .node 26), (27, .node 27), (28, .node 28), (31, .plus 31 (2^64 - 48)),
      (34, .const 0), (52, .node 52), (54, .node 54), (56, .node 56), (58, .node 58),
      (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 48), .node 50), ((2^64 - 40), .node 48), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]

lift_loops F (A64.cfg32 callees) AArch64.Calls32.asif_e1e_gt_df heads 600

/-- At a head: the state of the C source after some rounds. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x], [j, k, c, y] => y = x ∧ k = up (lo k) ∧ j = up (2#32 * lo k + 1#32) ∧
    E1e.Tail (lo x) (lo k) (lo c)
  | [x], [k, j, u, v, y] => y = x ∧ k = up (lo k) ∧ j = up (2#32 * lo k + 1#32) ∧
    E1e.Main (lo x) (lo k) ⟨lo u, lo v⟩
  | _, _ => False
/-- It is smaller at the next head. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [_, k, _, _] => 100 + (lo k).toNat
  | k::_ => (lo k).toNat
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_e1e_gt_df AArch64.Calls32.asif_e1e_gt_df) := by
  refine A64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x]
    refine ⟨fun h => ⟨rfl, rfl, rfl, E1e.Main.start h⟩, fun h => ?_⟩
    have e : ∀ n, E1e.count (lo x) = lo n → n = 18#64 ∨ n = 32#64 ∨ n = 52#64 →
        x = x ∧ n = up (lo n) ∧ up (lo n <<< 1 + 1#32) = up (2#32 * lo n + 1#32) ∧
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
  · machine_goal [x] [k, j, u, v, q]
    obtain ⟨rfl, hk, rfl, g⟩ := inv
    have le := g.le
    simp (zeta := false) only [AsIf.Machine.lo_up, true_and]
    rw [(E1e.unsigned (by omega)).2.1, (E1e.unsigned (by omega)).2.2]
    intro w3 w4 w7 w8 w11 w14 w15
    have e : DF.mk w14 w15 = E1e.step (lo q) (lo k) ⟨lo u, lo v⟩ :=
      congrArg (fun s => asif_df_div _ (asif_df_add s _)) (E1e.sum_eq ..)
    clear_value w14 w15
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have t := E1e.two_no' t
      rw [e, E1e.pred le.1, E1e.twice_pred]
      exact ⟨⟨rfl, g.next t⟩, by omega⟩
    · rw [g.done (E1e.two_yes' t), ← e]
      have := congrArg
        (fun s => asif_df_div ⟨0x3f800000#32, 0#32⟩ (asif_df_add s ⟨fneg w14, fneg w15⟩))
        (E1e.sum_eq (lo q) 0x3f800000#32)
      exact ⟨congrArg DF.hi this, congrArg DF.lo this⟩
  · machine_goal [x] [j, k, c, y]
    obtain ⟨rfl, hk, rfl, g⟩ := inv
    have le := g.le
    have lt : k.toNat = (lo k).toNat := (congrArg BitVec.toNat hk).trans (toNat_up _)
    simp (zeta := false) only [AsIf.Machine.lo_up, true_and]
    rw [(E1e.unsigned le.2).2.1, (E1e.unsigned le.2).1]
    intro w1
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have t := of_decide_eq_true t
      exact ⟨⟨rfl, rfl, g.done (lt ▸ t)⟩, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 100 _)⟩
    · have t := of_decide_eq_false t
      have t : 18 ≤ (lo k).toNat := lt ▸ Nat.le_of_not_lt t
      rw [E1e.pred (by omega), E1e.twice_pred]
      exact ⟨⟨rfl, g.next t⟩, by omega⟩

end asif_e1e_gt_df

end AsIf.AArch64.Machine32
