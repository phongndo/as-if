import AsIf.Machine.Link
import AsIf.Machine.Loop
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Fmodf

/-! The bytes of `as_if_fmodf_cr` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The division of the loop. -/
def Fmodf.loopHeads : Heads := [(0x6864, {
    vars := [(8, .word, 32), (9, .word, 64), (10, .word, 32), (11, .word, 24), (12, .word, 32),
      (13, .word, 32)]
    regs := [(19, .node 19), (20, .node 20), (21, .node 21), (22, .node 22), (23, .node 23),
      (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27), (28, .node 28),
      (29, .node 29), (30, .node 30), (31, .node 31), (48, .node 48), (50, .node 50),
      (52, .node 52), (54, .node 54), (56, .node 56), (58, .node 58), (60, .node 60),
      (62, .node 62)] })]

lift_loops Fmodf (A64.cfg []) Calls64.as_if_fmodf_cr Fmodf.loopHeads 700

/-- `w8` has the bits of `x`, and `w13` counts up to zero. -/
def Fmodf.Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [x', m, j, n, k, c] =>
    x' = up (lo x) ∧ k = up (lo k) ∧ j = up (lo j) ∧ c = up (lo c) ∧ lo c ≠ 0#32 ∧
      Math64.Fmodf.Loop (lo x) (lo y) m n (lo k) (lo j) (0#32 - lo c)
  | _, _ => False

def Fmodf.left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := match vs with
  | [_, _, _, _, _, c] => (0#32 - lo c).toNat
  | _ => 0

theorem fmodf_cr {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.fmodf_cr Calls64.as_if_fmodf_cr) := by
  refine A64.fn₀_of_loops Fmodf.lifted nofun Fmodf.Inv Fmodf.left ?_ ?_
  · machine_goal [x, y]
    have lt := BitVec.isLt (as_if_fmodf_cr (lo x) (lo y))
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h1 := Bool.not_eq_true' .. |>.mp ((Math64.Fmodf.arm_first x y).symm.trans h1)
      intro b1
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · have h2 := (Math64.Fmodf.arm_second x y rfl).symm.trans h2
        exact ⟨(Math64.Fmodf.second_case h1 h2).symm, lt⟩
      have h2 := (Math64.Fmodf.arm_second x y rfl).symm.trans h2
      have g := Math64.Fmodf.start (x := lo x) (y := lo y) ⟨h1, h2⟩
      rw [← Math64.Fmodf.sig_fst x, ← Math64.Fmodf.sig_fst y, ← Math64.Fmodf.sig_snd x,
        ← Math64.Fmodf.sig_snd y] at g
      intro x2 x3 x4 w5 w6 x7
      change Math64.Fmodf.Loop (lo x) (lo y) x4 x7 w6 w5 (w6 / 40#32) at g
      clear_value x4 x7 w6 w5
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · obtain ⟨p, q⟩ := (g.none h3).arm_last (Math64.Fmodf.shift_mod64 w6)
        exact ⟨p, q, lt⟩
      · rw [Math64.Fmodf.count_arm h3]
        simp only [AsIf.Machine.lo_up, true_and]
        obtain ⟨p, q⟩ := g.enter h3 rfl
        exact ⟨p, q⟩
    · have h1 := Bool.not_eq_false' .. |>.mp ((Math64.Fmodf.arm_first x y).symm.trans h1)
      exact ⟨(Math64.Fmodf.first_case h1).symm, lt⟩
  loop_pieces
  machine_goal [x, y] [x', m, j, n, k, c]
  have lt := BitVec.isLt (as_if_fmodf_cr (lo x) (lo y))
  obtain ⟨hx, hk, hj, hc, c0, g⟩ := inv
  subst hx
  generalize lo k = K at *
  generalize lo j = J at *
  generalize lo c = C at *
  subst hk hj hc
  intro x1
  have e1 : x1 = (m <<< 40) % n := Math64.Fmodf.msub_eq _ g.ne
  clear_value x1
  subst e1
  simp only [AsIf.Machine.lo_up, div40, true_and]
  rw [Math64.Fmodf.carry_arm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, q, r⟩ := g.step c0 (ne_of_beq_false (Bool.not_eq_true' .. |>.mp h))
    exact ⟨⟨p, q⟩, r⟩
  · have g := g.last_step (eq_of_beq (Bool.not_eq_false' .. |>.mp h))
    obtain ⟨p, q⟩ := g.arm_last (Math64.Fmodf.shift_arm K)
    exact ⟨p, q, lt⟩

end AsIf.AArch64.Machine64
