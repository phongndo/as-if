import AsIf.Machine.Math64.TrigPublic
import AsIf.Machine.Proof
import AsIf.AArch64.Math64.Trig
import AsIf.AArch64.Math64.TrigNear
import AsIf.AArch64.Math64.TrigReduce
import AsIf.AArch64.Math64.TrigRound

/-! `as_if_sin_cr` and `as_if_cos_cr` in the image for AArch64 macOS, over the functions
that they call. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The functions that the sine and the cosine call. -/
noncomputable abbrev Trig.callees : Callees :=
  [Math64.quarter_turns Calls64.asif_m64_quarter_turns,
    Math64.sine_core Calls64.asif_m64_sine_core, Math64.sine_round Calls64.asif_m64_sine_round,
    Math64.trig_near Calls64.asif_m64_trig_near]

abbrev Trig.regs : Callees :=
  [Math64.regs Calls64.asif_m64_quarter_turns, Math64.regs Calls64.asif_m64_sine_core,
    Math64.regs Calls64.asif_m64_sine_round, Math64.regs Calls64.asif_m64_trig_near]

lift_program Trig.Sin (A64.cfg Trig.regs) Calls64.as_if_sin_cr 300

theorem sin {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_sin_cr Calls64.as_if_sin_cr) := by
  refine A64.fn_of Trig.Sin.prog_eq Trig.Sin.checks (l := Trig.callees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.field_arm, Math64.Trig.test_finite, Math64.Trig.test_997]
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · exact (Math64.Trig.sin_small ((Bool.not_eq_true' _).mp a) b).symm
  · have a := (Bool.not_eq_true' _).mp a
    obtain ⟨slow, fast⟩ := Math64.Trig.sin_ending a b hp
    have fin := Math64.Trig.core_finite 0#32 (Math64.Trig.mag x)
    refine ⟨Math64.Trig.turns_range (by decide) a b, ?_⟩
    simp only [Math64.Trig.lo_pack]
    refine ⟨⟨fin.hi, fin.lo⟩, fun c => ⟨(slow c).1, ?_⟩, fun c => ?_⟩
    · rw [(slow c).2, ← Math64.Trig.sin_sign]
      exact BitVec.or_comm ..
    · rw [fast c, ← Math64.Trig.sin_sign]
  · exact (Math64.Trig.sin_special ((Bool.not_eq_false' _).mp a)).symm

lift_program Trig.Cos (A64.cfg Trig.regs) Calls64.as_if_cos_cr 300

theorem cos {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.callees, A64.Fn E Ab d) :
    A64.Fn E Ab (Math64.unary as_if_cos_cr Calls64.as_if_cos_cr) := by
  refine A64.fn_of Trig.Cos.prog_eq Trig.Cos.checks (l := Trig.callees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.field_arm, Math64.Trig.test_finite, Math64.Trig.test_249]
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · exact (Math64.Trig.cos_small ((Bool.not_eq_true' _).mp a) b).symm
  · have a := (Bool.not_eq_true' _).mp a
    obtain ⟨slow, fast⟩ := Math64.Trig.cos_ending a b hp
    have fin := Math64.Trig.core_finite 1#32 (Math64.Trig.mag x)
    refine ⟨Math64.Trig.turns_range (by decide) a b, ?_⟩
    simp only [Math64.Trig.lo_pack]
    refine ⟨⟨fin.hi, fin.lo⟩, fun c => ⟨(slow c).1, ?_⟩, fun c => ?_⟩
    · rw [(slow c).2, ← Math64.Trig.cos_sign]
      exact BitVec.or_comm ..
    · rw [fast c, ← Math64.Trig.cos_sign]
  · exact (Math64.Trig.cos_special ((Bool.not_eq_false' _).mp a)).symm

/-! ### What is still a hypothesis

The search of the slow path. -/

section
variable {E : Env} {Ab : State → Prop}
  (above : A64.Fn E Ab (Math64.trig_above Calls64.asif_m64_trig_above))
include above

theorem Trig.proved : ∀ d ∈ Trig.callees, A64.Fn E Ab d := by
  intro d m
  simp only [Trig.callees, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact quarter_turns
  · exact sine_core
  · exact sine_round
  · exact trig_near above

theorem Trig.sin_over : A64.Fn E Ab (Math64.unary as_if_sin_cr Calls64.as_if_sin_cr) :=
  sin (Trig.proved above)

theorem Trig.cos_over : A64.Fn E Ab (Math64.unary as_if_cos_cr Calls64.as_if_cos_cr) :=
  cos (Trig.proved above)
end

end AsIf.AArch64.Machine64
