import AsIf.Machine.Proof
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Log1pWays

/-! `as_if_log1p_cr` and its guess in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound

/-- The functions that `log1p_guess` calls. -/
abbrev Log1pGuess.callees : Callees :=
  [Math64.log1p_dd Calls64.asif_m64_log1p_dd, Math64.dd_near Calls64.asif_m64_dd_near]

lift_program Log1pGuess (A64.cfg Log1pGuess.callees) Calls64.asif_m64_log1p_guess 200

theorem log1p_guess {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Log1pGuess.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.log1p_guess Calls64.asif_m64_log1p_guess) := by
  refine A64.fn_of Log1pGuess.prog_eq Log1pGuess.checks h ?_
  machine_goal [x]
  have num (p : Bool) : lo (cond p 64#64 69#64) = cond p 64#32 69#32 := by cases p <;> decide
  simp only [num]
  exact ⟨hp, AboveMinusOne.guess hp, rfl, rfl, BitVec.isLt _⟩

lift_program Log1pNear (A64.cfg [Math64.regs Calls64.asif_m64_hyper_above])
  Calls64.asif_m64_log1p_near 200

theorem log1p_near {E : Env} {Ab : State → Prop}
    (h : A64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    A64.Fn E Ab (Math64.log1p_near Calls64.asif_m64_log1p_near) := by
  refine A64.fn_of Log1pNear.prog_eq Log1pNear.checks
    (l := [Math64.hyper_above Calls64.asif_m64_hyper_above]) (List.forall_mem_singleton.mpr h) ?_
  machine_goal [i, u, c]
  have mid := midM_or c
  dsimp only at mid ⊢
  rw [mid]
  obtain ⟨y, z⟩ := mid_args c
  exact log1p_near_way y z hp

/-- The functions that `as_if_log1p_cr` calls. -/
noncomputable abbrev Log1p.callees : Callees :=
  [Math64.log1p_guess Calls64.asif_m64_log1p_guess, Math64.log1p_near Calls64.asif_m64_log1p_near]

lift_program Log1p (A64.cfg [Math64.regs Calls64.asif_m64_log1p_guess,
  Math64.regs Calls64.asif_m64_log1p_near]) Calls64.as_if_log1p_cr 200

theorem log1p {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Log1p.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_log1p_cr Calls64.as_if_log1p_cr) := by
  refine A64.fn_of Log1p.prog_eq Log1p.checks (l := Log1p.callees) h ?_
  machine_goal [x]
  obtain ⟨-, small, rest⟩ := guess_ways (log1p_eq · x) (log1p_near_mono ..)
  rw [field_11, log1p_small_test, Bool.or_comm, ← Bool.not_and, log1p_out_test, Bool.not_not]
  refine ⟨small, fun p => ⟨fun q => ?_, fun q => ?_⟩⟩
  · have out := (rest p).1 q
    unfold log1pEdge at out
    refine ⟨fun i => ?_, fun i => ⟨fun o => ?_, fun o => ?_⟩⟩
    · rw [i] at out; exact out
    · rw [i, o] at out; exact out
    · rw [i, o] at out; exact out
  · obtain ⟨sure, slow⟩ := (rest p).2 q
    refine ⟨log1p_inside q, fun r => ?_, fun r => ?_⟩
    · obtain ⟨e, v⟩ := slow (by rw [bne, r]; rfl) hp
      exact ⟨e, (BitVec.or_comm ..).trans v⟩
    · exact (BitVec.or_comm ..).trans (sure (by rw [bne, r]; rfl))

end AsIf.AArch64.Machine64
