import AsIf.Machine.Link
import AsIf.Machine.Loop
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Fmodf

/-! The bytes of `as_if_fmodf_cr` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The division of the loop. -/
def Fmodf.loopHeads : Heads := [(0x5b2a, {
    vars := [(1, .word, 32), (2, .word, 64), (6, .word, 32), (7, .word, 32), (8, .word, 64),
      (9, .word, 32), (10, .word, 32)]
    regs := [(3, .node 3), (4, .node 4), (5, .node 5), (12, .node 12), (13, .node 13),
      (14, .node 14), (15, .node 15), (77, .node 77)]
    saved := [(0, .node 127)] })]

lift_loops Fmodf (X64.cfg []) Calls64.as_if_fmodf_cr Fmodf.loopHeads 700

/-- `ecx` has the bits of `x`, and `r10d` counts up to zero. -/
def Fmodf.Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [x', m, k, j, n, k', c] =>
    x' = up (lo x) ∧ k = up (lo k) ∧ k' = k ∧ j = up (lo j) ∧ c = up (lo c) ∧ lo c ≠ 0#32 ∧
      Math64.Fmodf.Loop (lo x) (lo y) m n (lo k) (lo j) (0#32 - lo c)
  | _, _ => False

def Fmodf.left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := match vs with
  | [_, _, _, _, _, _, c] => (0#32 - lo c).toNat
  | _ => 0

theorem fmodf_cr {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.fmodf_cr Calls64.as_if_fmodf_cr) := by
  refine X64.fn₀_of_loops Fmodf.lifted nofun Fmodf.Inv Fmodf.left ?_ ?_
  · machine_goal [x, y]
    have lt := BitVec.isLt (as_if_fmodf_cr (lo x) (lo y))
    intro x1
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h1 := Bool.not_eq_true' .. |>.mp ((Math64.Fmodf.x86_first x y _).symm.trans h1)
      intro w2 x3
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · have h2 := (Math64.Fmodf.x86_second x y).symm.trans h2
        exact ⟨(Math64.Fmodf.second_case h1 h2).symm, lt⟩
      have h2 := (Math64.Fmodf.x86_second x y).symm.trans h2
      have g := Math64.Fmodf.start (x := lo x) (y := lo y) ⟨h1, h2⟩
      rw [← Math64.Fmodf.sig_fst x, ← Math64.Fmodf.sig_fst y, ← Math64.Fmodf.sig_snd x,
        ← Math64.Fmodf.sig_snd y] at g
      intro x4 x5 x6 w7 x8 w9
      change Math64.Fmodf.Loop (lo x) (lo y) x6 x8 w9 w7 (w9 / 40#32) at g
      clear_value x6 x8 w9 w7
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · have g := g.none h3
        exact ⟨g.div_ok, fun u e => ⟨g.x86_last (Math64.Fmodf.shift_x86 w9) e, lt⟩⟩
      · rw [Math64.Fmodf.count_x86 h3]
        simp only [AsIf.Machine.lo_up, true_and]
        obtain ⟨p, q⟩ := g.enter h3 rfl
        exact ⟨p, q⟩
    · have h1 := Bool.not_eq_false' .. |>.mp ((Math64.Fmodf.x86_first x y _).symm.trans h1)
      exact ⟨(Math64.Fmodf.first_case h1).symm, lt⟩
  loop_pieces
  machine_goal [x, y] [x', m, k, j, n, k', c]
  have lt := BitVec.isLt (as_if_fmodf_cr (lo x) (lo y))
  obtain ⟨hx, hk, hk', hj, hc, c0, g⟩ := inv
  subst hk' hx
  generalize lo k' = K at *
  generalize lo j = J at *
  generalize lo c = C at *
  subst hk hj hc
  refine ⟨g.div_ok, ?_⟩
  intro x1
  have e1 : x1 = (m <<< 40) % n := Math64.Fmodf.rem_eq _ g.ne
  clear_value x1
  subst e1
  simp only [AsIf.Machine.lo_up, div40, true_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have g := g.last_step (eq_of_beq h)
    exact fun u e => ⟨g.x86_last (Math64.Fmodf.shift_x86 K) e, lt⟩
  · obtain ⟨p, q, r⟩ := g.step c0 (ne_of_beq_false h)
    exact ⟨⟨p, q⟩, r⟩

end AsIf.X86.Machine64
