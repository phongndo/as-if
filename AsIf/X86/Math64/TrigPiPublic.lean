import AsIf.Machine.Math64.TrigPiPublic
import AsIf.Machine.Proof
import AsIf.X86.Math64.TrigNear
import AsIf.X86.Math64.TrigPi

/-! `as_if_sinpi_cr` and `as_if_cospi_cr` in the image for x86-64 Linux, over the functions
that they call. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-- The functions that `sinpi` and `cospi` call. -/
noncomputable abbrev Trig.piCallees : Callees :=
  [Math64.sinpi_tiny Calls64.asif_m64_sinpi_tiny, Math64.sinpi_guess Calls64.asif_m64_sinpi_guess,
    Math64.sinpi_near Calls64.asif_m64_sinpi_near]

abbrev Trig.piRegs : Callees :=
  [Math64.regs Calls64.asif_m64_sinpi_tiny, Math64.regs Calls64.asif_m64_sinpi_guess,
    Math64.regs Calls64.asif_m64_sinpi_near]

lift_program Trig.Sinpi (X64.cfg Trig.piRegs) Calls64.as_if_sinpi_cr 300

theorem sinpi {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.piCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_sinpi_cr Calls64.as_if_sinpi_cr) := by
  refine X64.fn_of Trig.Sinpi.prog_eq Trig.Sinpi.checks (l := Trig.piCallees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.test_finite]
  refine ⟨fun a => ?_, fun a => (Math64.Trig.sinpi_special ((Bool.not_eq_false' _).mp a)).symm⟩
  have a := (Bool.not_eq_true' _).mp a
  have n0 : isNaN64 0#64 = false := by decide +kernel
  have pn := Math64.Trig.part_num a
  refine ⟨pn, ?_⟩
  cases b : dle 0x4340000000000000#64 (Math64.Trig.mag x) with
  | true =>
    simp only [Math64.Trig.mask_off]
    refine ⟨fun z => absurd z (by decide +kernel), fun _ => ⟨fun z => absurd z (by decide +kernel),
      fun _ => ?_⟩⟩
    exact (Math64.Trig.sinpi_big a b).symm
  | false =>
    simp only [Math64.Trig.mask_on, Bool.cond_false, Math64.Trig.ne_test pn n0]
    refine ⟨fun z => ?_, fun z => ⟨fun n => ?_, fun _ => ?_⟩⟩
    · have z := (Bool.not_eq_true' _).mp z
      have half := Math64.Trig.part_half a b
      have key := Math64.Trig.sinpi_ending a b z hp
      have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
      rw [(Math64.Trig.part_in a b).1.i64.1,
        show Math64.Trig.part x &&& 0x7fffffffffffffff#64 = dabs (Math64.Trig.part x) from rfl]
      rw [Math64.Trig.lt_test ga (by decide +kernel)]
      dsimp only at key
      refine ⟨fun c => ?_, fun c => ?_⟩
      · rw [show Math64.Trig.guessPi (dabs (Math64.Trig.part x)) = asif_m64_sinpi_guess 0#32
          (dabs (Math64.Trig.part x)) by
            unfold Math64.Trig.guessPi
            rw [(Bool.not_eq_true' _).mp c]; rfl] at key
        obtain ⟨slow, fast⟩ := key
        refine ⟨half, fun s => ⟨(slow s).1, ?_⟩, fun s => ?_⟩
        · rw [(slow s).2, BitVec.xor_comm x]; exact BitVec.or_comm ..
        · rw [fast s, BitVec.xor_comm x]; exact BitVec.or_comm ..
      · rw [show Math64.Trig.guessPi (dabs (Math64.Trig.part x)) = asif_m64_sinpi_tiny
          (dabs (Math64.Trig.part x)) by
            unfold Math64.Trig.guessPi
            rw [(Bool.not_eq_false' _).mp c]; rfl] at key
        obtain ⟨slow, fast⟩ := key
        refine ⟨half, fun s => ⟨(slow s).1, ?_⟩, fun s => ?_⟩
        · rw [(slow s).2, BitVec.xor_comm x]; exact BitVec.or_comm ..
        · rw [fast s, BitVec.xor_comm x]; exact BitVec.or_comm ..
    · rw [pn, n0] at n; cases n
    · exact (Math64.Trig.sinpi_zero a b ((Bool.not_eq_false' _).mp z)).symm

lift_program Trig.Cospi (X64.cfg Trig.piRegs) Calls64.as_if_cospi_cr 300

theorem cospi {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.piCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_cospi_cr Calls64.as_if_cospi_cr) := by
  refine X64.fn_of Trig.Cospi.prog_eq Trig.Cospi.checks (l := Trig.piCallees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.test_finite]
  refine ⟨fun a => ?_, fun a => (Math64.Trig.cospi_special ((Bool.not_eq_false' _).mp a)).symm⟩
  have a := (Bool.not_eq_true' _).mp a
  have pn := Math64.Trig.part_num a
  refine ⟨fun b => ⟨fun z => absurd z (by decide +kernel), fun _ => ?_⟩, fun b => ?_⟩
  · rw [Math64.Trig.cospi_big a b, b, Bool.cond_true]; exact BitVec.zero_or
  · have half := Math64.Trig.part_half a b
    have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
    rw [(Math64.Trig.part_in a b).1.i64.1, Math64.Trig.lt_test ga (by decide +kernel), b,
      Bool.cond_false]
    refine ⟨fun c => ?_, fun c => ?_⟩
    · obtain ⟨slow, fast⟩ := Math64.Trig.cospi_ending a b ((Bool.not_eq_true' _).mp c) hp
      refine ⟨half, fun s => ⟨ga, (slow s).1, ?_⟩, fun s => ?_⟩
      · rw [(slow s).2]; exact BitVec.or_comm ..
      · rw [fast s]; exact BitVec.or_comm ..
    · exact (Math64.Trig.cospi_small a b ((Bool.not_eq_false' _).mp c)).symm

/-! ### What is still a hypothesis

The search of the slow path. -/

section
variable {E : Env} {Ab : State → Prop}
  (above : X64.Fn E Ab (Math64.sinpi_above Calls64.asif_m64_sinpi_above))
include above

theorem Trig.pi_proved : ∀ d ∈ Trig.piCallees, X64.Fn E Ab d := by
  intro d m
  simp only [Trig.piCallees, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact sinpi_tiny
  · exact sinpi_guess
  · exact sinpi_near above

theorem Trig.sinpi_over : X64.Fn E Ab (Math64.unary as_if_sinpi_cr Calls64.as_if_sinpi_cr) :=
  sinpi (Trig.pi_proved above)

theorem Trig.cospi_over : X64.Fn E Ab (Math64.unary as_if_cospi_cr Calls64.as_if_cospi_cr) :=
  cospi (Trig.pi_proved above)
end

end AsIf.X86.Machine64
