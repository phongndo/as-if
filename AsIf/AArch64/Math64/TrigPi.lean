import AsIf.AArch64.Math64.Trig
import AsIf.AArch64.Math64.TrigRound
import AsIf.Machine.Math64.TrigPi

/-! The first guess of `sinpi` and `cospi` in the image for Apple silicon. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

namespace Trig

abbrev tinyCallees : Callees := [Math64.sine_hard Calls64.asif_m64_sine_hard]

lift_program SinpiTiny (A64.cfg tinyCallees) Calls64.asif_m64_sinpi_tiny 200

abbrev guessCallees : Callees :=
  [Math64.sine_core Calls64.asif_m64_sine_core, Math64.sine_round Calls64.asif_m64_sine_round]

lift_program SinpiGuess (A64.cfg guessCallees) Calls64.asif_m64_sinpi_guess 200

end Trig

theorem sinpi_tiny {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.sinpi_tiny Calls64.asif_m64_sinpi_tiny) := by
  refine A64.fn_of Trig.SinpiTiny.prog_eq Trig.SinpiTiny.checks
    (fun d m => by cases List.mem_singleton.1 m; exact sine_hard) ?_
  machine_goal [g]
  have f := Math64.Trig.tiny_finite (g := g) hp
  exact ⟨⟨f.hi, f.lo⟩, rfl, rfl, BitVec.isLt _⟩

theorem sinpi_guess {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.sinpi_guess Calls64.asif_m64_sinpi_guess) := by
  refine A64.fn_of Trig.SinpiGuess.prog_eq Trig.SinpiGuess.checks (l := Trig.guessCallees)
    (fun d m => by
      simp only [Trig.guessCallees, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact sine_core
      · exact sine_round) ?_
  machine_goal [s, g]
  have i : (Un.d2iA 32).eval (drint (dmul g 0x4080000000000000#64)) =
    up (d2i32 (Math64.Trig.steps g)) := (Math64.Trig.steps_cut hp).i32.2
  dsimp only
  rw [i]
  cases c : lo s == 0#32 <;> simp only [Bool.cond_true, Bool.cond_false, lo_up']
  · rw [Math64.Trig.guess_cos c]
    have f := Math64.Trig.core_cos hp (256#32 - d2i32 (Math64.Trig.steps g))
    rw [← Math64.Trig.core_fnmadd hp] at f ⊢
    exact ⟨⟨f.hi, f.lo⟩, rfl, rfl, BitVec.isLt _⟩
  · rw [Math64.Trig.guess_sin c]
    have f := Math64.Trig.core_sin hp (d2i32 (Math64.Trig.steps g))
    exact ⟨⟨f.hi, f.lo⟩, rfl, rfl, BitVec.isLt _⟩

end AsIf.AArch64.Machine64
