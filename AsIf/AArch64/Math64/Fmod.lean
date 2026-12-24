import AsIf.Machine.Link
import AsIf.Machine.Loop
import AsIf.AArch64.Calls64
import AsIf.AArch64.Math64.Div128
import AsIf.Machine.Math64.Fmod

/-! The bytes of `as_if_fmod_cr` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

abbrev Fmod.callees : Callees := [Math64.umodti3 Calls64.__umodti3]

/-- The call in the loop. -/
def Fmod.loopHeads : Heads := [(0x6978, {
    vars := [(1, .word, 64), (19, .word, 53), (21, .word, 64), (22, .word, 64),
      (23, .word, 32)]
    regs := [(20, .node 32), (25, .node 25), (26, .node 26), (27, .node 27), (28, .node 28),
      (31, .plus 31 (2^64 - 64)), (48, .node 48), (50, .node 50), (52, .node 52),
      (54, .node 54), (56, .node 56), (58, .node 58), (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 64), .node 24), ((2^64 - 56), .node 23), ((2^64 - 48), .node 22),
      ((2^64 - 40), .node 21), ((2^64 - 32), .node 20), ((2^64 - 24), .node 19),
      ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]

lift_loops Fmod (A64.cfg Fmod.callees) Calls64.as_if_fmod_cr Fmod.loopHeads 700

/-- `w23` counts up to zero. -/
def Fmod.Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [m, n, j, d, c] =>
    c = up (lo c) ∧ lo c ≠ 0#32 ∧ Math64.Fmod.Loop x y m n d j (0#32 - lo c)
  | _, _ => False

def Fmod.left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := match vs with
  | [_, _, _, _, c] => (0#32 - lo c).toNat
  | _ => 0

theorem fmod_cr {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.binary' as_if_fmod_cr Calls64.as_if_fmod_cr) := by
  refine A64.fn₀_of_loops Fmod.lifted (fun d m => by cases List.mem_singleton.1 m; exact umodti3)
    Fmod.Inv Fmod.left ?_ ?_
  · machine_goal [x, y]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h1 := Bool.not_eq_true' .. |>.mp ((Math64.Fmod.arm_first x y).symm.trans h1)
      intro x1 b2
      refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · have h2 := (Math64.Fmod.arm_second x y rfl).symm.trans h2
        exact (Math64.Fmod.second_case h1 h2).symm
      have h2 := (Math64.Fmod.arm_second x y rfl).symm.trans h2
      have g := Math64.Fmod.start (x := x) (y := y) rfl rfl ⟨h1, h2⟩
      rw [← Math64.Fmod.sig_fst x, ← Math64.Fmod.sig_fst y, ← Math64.Fmod.sig_snd x,
        ← Math64.Fmod.sig_snd y, Math64.Fmod.count_eq] at g
      intro x3 x4 x5 x6 x7
      change Math64.Fmod.Loop x y x4 x7 x6 x5 (lo (x6 >>> 6)) at g
      clear_value x4 x7 x6 x5
      refine ⟨fun h4 => ⟨fun h5 => ?_, fun h5 => ?_⟩, fun h4 => ?_⟩
      · have g := g.none h4
        obtain ⟨p, q⟩ := g.short_end h5
        rw [Math64.Fmodf.msub_eq _ g.ne]
        exact Math64.Fmod.arm_end p q
      · have g := g.none h4
        obtain ⟨p, q⟩ := g.long_end h5 (.inr rfl)
        exact ⟨g.ne, Math64.Fmod.arm_end p q⟩
      · obtain ⟨p, q⟩ := g.enter h4
        rw [AsIf.Machine.lo_up]
        exact ⟨rfl, p, q⟩
    · have h1 := Bool.not_eq_false' .. |>.mp ((Math64.Fmod.arm_first x y).symm.trans h1)
      exact (Math64.Fmod.first_case h1).symm
  loop_pieces
  machine_goal [x, y] [m, n, j, d, c]
  obtain ⟨hc, c0, g⟩ := inv
  generalize lo c = C at *
  subst hc
  refine ⟨g.ne, ?_⟩
  intro x1
  rw [Math64.Fmodf.carry_arm]
  simp only [AsIf.Machine.lo_up, true_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, q, r⟩ := g.step c0 (ne_of_beq_false (Bool.not_eq_true' .. |>.mp h))
    exact ⟨⟨p, q⟩, r⟩
  · have g : Math64.Fmod.Loop x y x1 n d j 0#32 :=
      g.last_step (eq_of_beq (Bool.not_eq_false' .. |>.mp h))
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · obtain ⟨p, q⟩ := g.short_end h5
      rw [Math64.Fmodf.msub_eq _ g.ne]
      exact Math64.Fmod.arm_end p q
    · obtain ⟨p, q⟩ := g.long_end h5 (.inr rfl)
      exact Math64.Fmod.arm_end p q

end AsIf.AArch64.Machine64
