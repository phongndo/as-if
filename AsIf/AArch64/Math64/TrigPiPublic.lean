import AsIf.Machine.Math64.TrigPiPublic
import AsIf.Machine.Proof
import AsIf.AArch64.Math64.TrigNear
import AsIf.AArch64.Math64.TrigPi

/-! `as_if_sinpi_cr` and `as_if_cospi_cr` in the image for Apple silicon, over the functions
that they call. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The functions that `sinpi` and `cospi` call. -/
noncomputable abbrev Trig.piCallees : Callees :=
  [Math64.sinpi_tiny Calls64.asif_m64_sinpi_tiny, Math64.sinpi_guess Calls64.asif_m64_sinpi_guess,
    Math64.sinpi_near Calls64.asif_m64_sinpi_near]

abbrev Trig.piRegs : Callees :=
  [Math64.regs Calls64.asif_m64_sinpi_tiny, Math64.regs Calls64.asif_m64_sinpi_guess,
    Math64.regs Calls64.asif_m64_sinpi_near]

lift_program Trig.Sinpi (A64.cfg Trig.piRegs) Calls64.as_if_sinpi_cr 300

theorem sinpi {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.piCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_sinpi_cr Calls64.as_if_sinpi_cr) := by
  refine A64.fn_of Trig.Sinpi.prog_eq Trig.Sinpi.checks (l := Trig.piCallees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.test_finite]
  refine ⟨fun a => ?_, fun a => (Math64.Trig.sinpi_special ((Bool.not_eq_false' _).mp a)).symm⟩
  have a := (Bool.not_eq_true' _).mp a
  have pn := Math64.Trig.part_num a
  rw [Math64.Trig.ge_test (Math64.Trig.mag_num a) (by decide +kernel)]
  refine ⟨fun b => (Math64.Trig.sinpi_big a b).symm, fun b => ?_⟩
  refine ⟨fun z => (Math64.Trig.sinpi_zero a b z).symm, fun z => ⟨pn, ?_⟩⟩
  have half := Math64.Trig.part_half a b
  have key := Math64.Trig.sinpi_ending a b z hp
  have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
  rw [(Math64.Trig.part_in a b).1.i64.2, Math64.Trig.xor_last]
  dsimp only at key
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [show Math64.Trig.guessPi (dabs (Math64.Trig.part x)) = asif_m64_sinpi_tiny
      (dabs (Math64.Trig.part x)) by unfold Math64.Trig.guessPi; rw [c]; rfl] at key
    obtain ⟨slow, fast⟩ := key
    refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
    · rw [(slow s).2]; exact BitVec.or_comm ..
    · rw [fast s]; exact BitVec.or_comm ..
  · rw [show Math64.Trig.guessPi (dabs (Math64.Trig.part x)) = asif_m64_sinpi_guess 0#32
      (dabs (Math64.Trig.part x)) by unfold Math64.Trig.guessPi; rw [c]; rfl] at key
    obtain ⟨slow, fast⟩ := key
    refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
    · rw [(slow s).2]; exact BitVec.or_comm ..
    · rw [fast s]; exact BitVec.or_comm ..

lift_program Trig.Cospi (A64.cfg Trig.piRegs) Calls64.as_if_cospi_cr 300

theorem cospi {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.piCallees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_cospi_cr Calls64.as_if_cospi_cr) := by
  refine A64.fn_of Trig.Cospi.prog_eq Trig.Cospi.checks (l := Trig.piCallees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.test_finite]
  refine ⟨fun a => ?_, fun a => (Math64.Trig.cospi_special ((Bool.not_eq_false' _).mp a)).symm⟩
  have a := (Bool.not_eq_true' _).mp a
  have pn := Math64.Trig.part_num a
  rw [Math64.Trig.ge_test (Math64.Trig.mag_num a) (by decide +kernel)]
  refine ⟨fun b => (Math64.Trig.cospi_big a b).symm, fun b => ?_⟩
  have half := Math64.Trig.part_half a b
  have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
  rw [(Math64.Trig.part_in a b).1.i64.2]
  refine ⟨fun c => (Math64.Trig.cospi_small a b c).symm, fun c => ?_⟩
  obtain ⟨slow, fast⟩ := Math64.Trig.cospi_ending a b c hp
  refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
  · rw [(slow s).2]; exact BitVec.or_comm ..
  · rw [fast s]; exact BitVec.or_comm ..

/-! ### What is still a hypothesis

The search of the slow path. -/

section
variable {E : Env} {Ab : State → Prop}
  (above : A64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above))
include above

theorem Trig.pi_proved : ∀ d ∈ Trig.piCallees, A64.Fn E Ab d := by
  intro d m
  simp only [Trig.piCallees, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact sinpi_tiny
  · exact sinpi_guess
  · exact sinpi_near above

theorem Trig.sinpi_over : A64.Fn E Ab (Math64.unary as_if_sinpi_cr Calls64.as_if_sinpi_cr) :=
  sinpi (Trig.pi_proved above)

theorem Trig.cospi_over : A64.Fn E Ab (Math64.unary as_if_cospi_cr Calls64.as_if_cospi_cr) :=
  cospi (Trig.pi_proved above)
end

end AsIf.AArch64.Machine64
