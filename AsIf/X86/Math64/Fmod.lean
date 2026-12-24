import AsIf.Machine.Link
import AsIf.Machine.Loop
import AsIf.X86.Calls64
import AsIf.X86.Math64.Div128
import AsIf.Machine.Math64.Fmod

/-! The bytes of `as_if_fmod_cr` in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

abbrev Fmod.callees : Callees := [Math64.umodti3 Calls64.__umodti3]

/-- The call in the loop. -/
def Fmod.loopHeads : Heads := [(0x5c51, {
    vars := [(0, .word, 64), (3, .word, 53), (12, .word, 64), (13, .word, 32), (15, .word, 64)]
    regs := [(4, .plus 4 (2^64 - 40)), (5, .node 5), (14, .node 16)]
    saved := [(0, .node 127), ((2^64 - 40), .node 3), ((2^64 - 32), .node 12),
      ((2^64 - 24), .node 13), ((2^64 - 16), .node 14), ((2^64 - 8), .node 15)] })]

lift_loops Fmod (X64.cfg Fmod.callees) Calls64.as_if_fmod_cr Fmod.loopHeads 700

/-- `r13d` counts up to zero. -/
def Fmod.Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [m, n, d, c, j] =>
    c = up (lo c) ∧ lo c ≠ 0#32 ∧ Math64.Fmod.Loop x y m n d j (0#32 - lo c)
  | _, _ => False

def Fmod.left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := match vs with
  | [_, _, _, c, _] => (0#32 - lo c).toNat
  | _ => 0

theorem fmod_cr {E : Env} {Ab : State → Prop} :
    X64.Fn₀ E Ab (Math64.binary' as_if_fmod_cr Calls64.as_if_fmod_cr) := by
  refine X64.fn₀_of_loops Fmod.lifted (fun d m => by cases List.mem_singleton.1 m; exact umodti3)
    Fmod.Inv Fmod.left ?_ ?_
  · machine_goal [x, y]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [Math64.Fmod.ule_inf] at h1
      exact (Math64.Fmod.first_case h1).symm
    rw [Math64.Fmod.ule_inf] at h1
    have second := @Math64.Fmod.second_case x y h1
    rw [Math64.Fmod.inf_ule, Math64.Fmod.pred_inf]
    refine ⟨fun h2 => ⟨fun h3 => ?_, fun h3 => ?_⟩, fun h2 => ?_⟩
    · have g := Math64.Fmod.start (x := x) (y := y) rfl rfl ⟨h1, by
        rw [Bool.or_assoc, Bool.not_eq_true' .. |>.mp h2, Bool.not_eq_true' .. |>.mp h3]
        rfl⟩
      rw [← Math64.Fmod.sig_fst x, ← Math64.Fmod.sig_fst y, ← Math64.Fmod.sig_snd x,
        ← Math64.Fmod.sig_snd y, Math64.Fmod.count_eq] at g
      intro x1 x2 x3 x4 x5 x6
      change Math64.Fmod.Loop x y x3 x5 x6 x4 (lo (x6 >>> 6)) at g
      clear_value x3 x5 x6 x4
      refine ⟨fun h4 => ⟨fun h5 => ?_, fun h5 => ?_⟩, fun h4 => ?_⟩
      · have g := g.none h4
        obtain ⟨p, q⟩ := g.short_end h5
        rw [Math64.Fmodf.rem_eq _ g.ne]
        exact ⟨g.div_ok, Math64.Fmod.x86_end p q⟩
      · have g := g.none h4
        obtain ⟨p, q⟩ := g.long_end h5 (.inl rfl)
        exact ⟨g.ne, Math64.Fmod.x86_end p q⟩
      · obtain ⟨p, q⟩ := g.enter h4
        rw [AsIf.Machine.lo_up]
        exact ⟨rfl, p, q⟩
    · rw [Bool.not_eq_false'] at h3
      exact (second (by rw [Bool.or_assoc, h3, Bool.or_true])).symm
    · rw [Bool.not_eq_false'] at h2
      exact (second (by rw [h2, Bool.true_or, Bool.true_or])).symm
  loop_pieces
  machine_goal [x, y] [m, n, d, c, j]
  obtain ⟨hc, c0, g⟩ := inv
  generalize lo c = C at *
  subst hc
  refine ⟨g.ne, ?_⟩
  intro x1
  simp only [AsIf.Machine.lo_up, true_and]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have g : Math64.Fmod.Loop x y x1 n d j 0#32 := g.last_step (eq_of_beq h)
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · obtain ⟨p, q⟩ := g.short_end h5
      rw [Math64.Fmodf.rem_eq _ g.ne]
      exact ⟨g.div_ok, Math64.Fmod.x86_end p q⟩
    · obtain ⟨p, q⟩ := g.long_end h5 (.inl rfl)
      exact Math64.Fmod.x86_end p q
  · obtain ⟨p, q, r⟩ := g.step c0 (ne_of_beq_false h)
    exact ⟨⟨p, q⟩, r⟩

end AsIf.X86.Machine64
