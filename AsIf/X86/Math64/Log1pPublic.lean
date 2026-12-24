import AsIf.Machine.Proof
import AsIf.X86.Calls64
import AsIf.Machine.Math64.Log1pWays

/-! `as_if_log1p_cr` and its guess in the image for x86-64 Linux. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64 AsIf.Machine.Math64.PowerRound

/-- The functions that `log1p_guess` calls. -/
abbrev Log1pGuess.callees : Callees :=
  [Math64.log1p_dd Calls64.asif_m64_log1p_dd, Math64.dd_near Calls64.asif_m64_dd_near]

lift_program Log1pGuess (X64.cfg Log1pGuess.callees) Calls64.asif_m64_log1p_guess 200

theorem log1p_guess {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Log1pGuess.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.log1p_guess Calls64.asif_m64_log1p_guess) := by
  refine X64.fn_of Log1pGuess.prog_eq Log1pGuess.checks h ?_
  machine_goal [x]
  have neg (p : Bool) : (0#64 - bit64 p).slt 0#64 = p := by cases p <;> decide
  rw [neg, not_above]
  have num (p : Bool) : bit (!p) * 5#32 + 64#32 = cond p 64#32 69#32 := by cases p <;> decide
  simp only [not_above, num]
  have pre := AboveMinusOne.guess hp
  refine ⟨hp, fun s => ?_, fun s => ?_⟩
  · have l : (guessQ x).lo = (asif_m64_log1p_dd x).lo := by
      unfold guessQ; rw [(Bool.not_eq_true' _).mp s]; rfl
    rw [← l]
    exact ⟨pre, rfl, rfl, BitVec.isLt _⟩
  · have l : (guessQ x).lo = dneg (asif_m64_log1p_dd x).lo := by
      unfold guessQ; rw [(Bool.not_eq_false' _).mp s]; rfl
    rw [← l]
    exact ⟨pre, rfl, rfl, BitVec.isLt _⟩

lift_program Log1pNear (X64.cfg [Math64.regs Calls64.asif_m64_hyper_above])
  Calls64.asif_m64_log1p_near 200

theorem log1p_near {E : Env} {Ab : State → Prop}
    (h : X64.Fn E Ab (Math64.hyper_above Calls64.asif_m64_hyper_above)) :
    X64.Fn E Ab (Math64.log1p_near Calls64.asif_m64_log1p_near) := by
  refine X64.fn_of Log1pNear.prog_eq Log1pNear.checks
    (l := [Math64.hyper_above Calls64.asif_m64_hyper_above]) (List.forall_mem_singleton.mpr h) ?_
  machine_goal [i, u, c]
  have mid := midM_eq c
  dsimp only at mid ⊢
  rw [← mid]
  obtain ⟨y, z⟩ := mid_args c
  exact log1p_near_way y z hp

/-- The functions that `as_if_log1p_cr` calls. -/
noncomputable abbrev Log1p.callees : Callees :=
  [Math64.log1p_guess Calls64.asif_m64_log1p_guess, Math64.log1p_near Calls64.asif_m64_log1p_near]

lift_program Log1p (X64.cfg [Math64.regs Calls64.asif_m64_log1p_guess,
  Math64.regs Calls64.asif_m64_log1p_near]) Calls64.as_if_log1p_cr 200

theorem log1p {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Log1p.callees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_log1p_cr Calls64.as_if_log1p_cr) := by
  refine X64.fn_of Log1p.prog_eq Log1p.checks (l := Log1p.callees) h ?_
  machine_goal [x]
  obtain ⟨-, small, rest⟩ := guess_ways (log1p_eq · x) (log1p_near_mono ..)
  dsimp only
  rw [log1p_small_test, log1p_out_test]
  refine ⟨small, fun p => ⟨fun q => ?_, fun q => ?_⟩⟩
  · have q := (Bool.not_eq_true' _).mp q
    obtain ⟨sure, slow⟩ := (rest p).2 q
    refine ⟨log1p_inside q, fun r => ?_, fun r => ?_⟩
    · obtain ⟨e, v⟩ := slow (by rw [bne, r]; rfl) hp
      exact ⟨e, (BitVec.or_comm ..).trans v⟩
    · exact (BitVec.or_comm ..).trans (sure (by rw [bne, r]; rfl))
  · have out := (rest p).1 ((Bool.not_eq_false' _).mp q)
    unfold log1pEdge at out
    refine ⟨fun i => ?_, fun i => ⟨fun o => ?_, fun o => ?_⟩⟩
    · rw [i] at out; exact out
    · rw [i, o] at out; exact out
    · rw [i, o] at out; exact out

end AsIf.X86.Machine64
