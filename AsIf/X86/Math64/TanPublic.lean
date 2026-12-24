import AsIf.Machine.Math64.TanPublic
import AsIf.Machine.Proof
import AsIf.X86.Math64.Round
import AsIf.X86.Math64.Trig
import AsIf.X86.Math64.TrigNear
import AsIf.X86.Math64.TrigPi
import AsIf.X86.Math64.TrigReduce

/-! `as_if_tan_cr` and `as_if_tanpi_cr` in the image for x86-64 Linux, over the functions
that they call. `Places` says that the quotient of the sine and the cosine is finite. -/

namespace AsIf.X86.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

/-! ### The guesses -/

abbrev Trig.quotientCallees : Callees :=
  [Math64.sine_core Calls64.asif_m64_sine_core, Math64.dd_near Calls64.asif_m64_dd_near]

lift_program Trig.TanGuess (X64.cfg Trig.quotientCallees) Calls64.asif_m64_tan_guess 300

theorem tan_guess {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.tan_guess Calls64.asif_m64_tan_guess) := by
  refine X64.fn_of Trig.TanGuess.prog_eq Trig.TanGuess.checks (l := Trig.quotientCallees)
    (fun d m => by
      simp only [Trig.quotientCallees, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact sine_core
      · exact dd_near) ?_
  machine_goal [x, y, j]
  exact ⟨hp, rfl, rfl, BitVec.isLt _⟩

abbrev Trig.tanpiCallees : Callees := [Math64.tan_guess Calls64.asif_m64_tan_guess]

lift_program Trig.TanpiGuess (X64.cfg Trig.tanpiCallees) Calls64.asif_m64_tanpi_guess 300

theorem tanpi_guess (pl : Places) {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.tanpi_guess Calls64.asif_m64_tanpi_guess) := by
  refine X64.fn_of Trig.TanpiGuess.prog_eq Trig.TanpiGuess.checks
    (fun d m => by cases List.mem_singleton.1 m; exact tan_guess) ?_
  machine_goal [g]
  have i : (Un.d2iX 32).eval (drint (dmul g 0x4080000000000000#64)) =
    up (d2i32 (Math64.Trig.steps g)) := (Math64.Trig.steps_cut (Nat.le_of_lt hp.2)).i32.1
  have f := pl.tanpi g hp.1 hp.2
  dsimp only
  rw [i, lo_up']
  exact ⟨⟨f.hi, f.lo⟩, rfl, rfl, BitVec.isLt _⟩

/-! ### `as_if_tan_cr` -/

noncomputable abbrev Trig.tanCallees : Callees :=
  [Math64.quarter_turns Calls64.asif_m64_quarter_turns,
    Math64.tan_guess Calls64.asif_m64_tan_guess, Math64.tan_near Calls64.asif_m64_tan_near]

abbrev Trig.tanRegs : Callees :=
  [Math64.regs Calls64.asif_m64_quarter_turns, Math64.regs Calls64.asif_m64_tan_guess,
    Math64.regs Calls64.asif_m64_tan_near]

lift_program Trig.Tan (X64.cfg Trig.tanRegs) Calls64.as_if_tan_cr 300

theorem tan (pl : Places) {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.tanCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_tan_cr Calls64.as_if_tan_cr) := by
  refine X64.fn_of Trig.Tan.prog_eq Trig.Tan.checks (l := Trig.tanCallees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.test_finite, Math64.Trig.test_249]
  refine ⟨fun a => ⟨fun b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · exact (Math64.Trig.tan_small ((Bool.not_eq_true' _).mp a) b).symm
  · have a := (Bool.not_eq_true' _).mp a
    obtain ⟨slow, fast⟩ := Math64.Trig.tan_ending a b hp
    have range := Math64.Trig.tan_range a b
    have fin := pl.tan _ range.1 range.2
    refine ⟨Math64.Trig.turns_range (by decide) a b, ?_⟩
    simp only [Math64.Trig.lo_pack]
    refine ⟨⟨fin.hi, fin.lo⟩, fun c => ⟨(slow c).1, ?_⟩, fun c => ?_⟩
    · rw [(slow c).2, ← Math64.Trig.tan_sign, BitVec.xor_comm x]
      exact BitVec.or_comm ..
    · rw [fast c, ← Math64.Trig.tan_sign, BitVec.xor_comm x]
  · exact (Math64.Trig.tan_special ((Bool.not_eq_false' _).mp a)).symm

/-! ### `as_if_tanpi_cr` -/

noncomputable abbrev Trig.tanpiFnCallees : Callees :=
  [Math64.sinpi_tiny Calls64.asif_m64_sinpi_tiny, Math64.tanpi_guess Calls64.asif_m64_tanpi_guess,
    Math64.tanpi_near Calls64.asif_m64_tanpi_near]

abbrev Trig.tanpiRegs : Callees :=
  [Math64.regs Calls64.asif_m64_sinpi_tiny, Math64.regs Calls64.asif_m64_tanpi_guess,
    Math64.regs Calls64.asif_m64_tanpi_near]

lift_program Trig.Tanpi (X64.cfg Trig.tanpiRegs) Calls64.as_if_tanpi_cr 300

theorem tanpi {E : Env} {Ab : State → Prop} (h : ∀ d ∈ Trig.tanpiFnCallees, X64.Fn E Ab d) :
    X64.Fn E Ab (Math64.unary as_if_tanpi_cr Calls64.as_if_tanpi_cr) := by
  refine X64.fn_of Trig.Tanpi.prog_eq Trig.Tanpi.checks (l := Trig.tanpiFnCallees) h ?_
  machine_goal [x]
  simp only [Math64.Trig.test_finite]
  refine ⟨fun a => ?_, fun a => (Math64.Trig.tanpi_special ((Bool.not_eq_false' _).mp a)).symm⟩
  have a := (Bool.not_eq_true' _).mp a
  have pn := Math64.Trig.part_num a
  have n0 : isNaN64 0#64 = false := by decide +kernel
  have nh : isNaN64 0x3fe0000000000000#64 = false := by decide +kernel
  refine ⟨pn, ?_⟩
  cases b : dle 0x4340000000000000#64 (Math64.Trig.mag x) with
  | true =>
    simp only [Math64.Trig.mask_off]
    refine ⟨fun z => absurd z (by decide +kernel), fun _ => ⟨fun z => absurd z (by decide +kernel),
      fun _ => ?_⟩⟩
    rw [Math64.Trig.tanpi_big a b, Bool.cond_true, BitVec.xor_zero]
  | false =>
    have ga : isNaN64 (dabs (Math64.Trig.part x)) = false := (Math64.Trig.nan_abs _).trans pn
    simp only [Math64.Trig.mask_on, Bool.cond_false, Math64.Trig.ne_test pn n0]
    rw [(Math64.Trig.part_in a b).1.i64.1,
      show Math64.Trig.part x &&& 0x7fffffffffffffff#64 = dabs (Math64.Trig.part x) from rfl,
      Math64.Trig.lt_test ga (by decide +kernel), Math64.Trig.ne_test ga nh]
    refine ⟨fun z => ?_, fun z => ⟨fun n => ?_, fun _ => ?_⟩⟩
    · have z := (Bool.not_eq_true' _).mp z
      refine ⟨fun p => ?_, fun p => ⟨fun n => ?_, fun _ => ?_⟩⟩
      · have p := (Bool.not_eq_true' _).mp p
        have half := Math64.Trig.part_half a b
        have key := Math64.Trig.tanpi_ending a b z p hp
        dsimp only at key
        refine ⟨fun c => ?_, fun c => ?_⟩
        · have c := (Bool.not_eq_true' _).mp c
          rw [Math64.Trig.guess_other c] at key
          obtain ⟨slow, fast⟩ := key
          refine ⟨⟨Math64.Trig.not_tiny half c, Math64.Trig.below_half half p⟩,
              fun s => ⟨(slow s).1, ?_⟩, fun s => ?_⟩
          · rw [(slow s).2, BitVec.xor_comm x]; exact BitVec.or_comm ..
          · rw [fast s, BitVec.xor_comm x]; exact BitVec.or_comm ..
        · have c := (Bool.not_eq_false' _).mp c
          rw [Math64.Trig.guess_tiny c] at key
          obtain ⟨slow, fast⟩ := key
          refine ⟨half, fun s => ⟨(slow s).1, ?_⟩, fun s => ?_⟩
          · rw [(slow s).2, BitVec.xor_comm x]; exact BitVec.or_comm ..
          · rw [fast s, BitVec.xor_comm x]; exact BitVec.or_comm ..
      · rw [ga, nh] at n; cases n
      · rw [Math64.Trig.tanpi_pole a b z ((Bool.not_eq_false' _).mp p), BitVec.xor_comm x]
        exact Math64.Trig.pole_word _
    · rw [pn, n0] at n; cases n
    · exact (Math64.Trig.tanpi_zero a b ((Bool.not_eq_false' _).mp z)).symm

/-! ### What is still a hypothesis

`Places`, and the searches of the slow path. -/

section
variable (pl : Places) {E : Env} {Ab : State → Prop}
include pl

theorem Trig.tan_over (above : X64.Fn E Ab (Math64.tan_above Calls64.asif_m64_tan_above)) :
    X64.Fn E Ab (Math64.unary as_if_tan_cr Calls64.as_if_tan_cr) :=
  tan pl fun d m => by
    simp only [Trig.tanCallees, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact quarter_turns
    · exact tan_guess
    · exact tan_near above

theorem Trig.tanpi_over (above : X64.Fn E Ab (Math64.tanpi_above Calls64.asif_m64_tanpi_above)) :
    X64.Fn E Ab (Math64.unary as_if_tanpi_cr Calls64.as_if_tanpi_cr) :=
  tanpi fun d m => by
    simp only [Trig.tanpiFnCallees, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact sinpi_tiny
    · exact tanpi_guess pl
    · exact tanpi_near above
end

end AsIf.X86.Machine64
