import AsIf.Machine.Link
import AsIf.AArch64.Calls64
import AsIf.Machine.Math64.Hypot

/-! The functions behind `hypot` in the image for AArch64 macOS. -/

namespace AsIf.AArch64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

lift_program HypotGuess (A64.cfg []) Calls64.asif_m64_hypot_guess 100

/-- **The machine code of `asif_m64_hypot_guess` is right.** -/
theorem hypot_guess {E : Env} {Ab : State → Prop} :
    A64.Fn₀ E Ab (Math64.hypot_guess Calls64.asif_m64_hypot_guess) := by
  refine A64.fn₀_of HypotGuess.prog_eq HypotGuess.checks nofun ?_
  machine_goal [m, n, d, g]
  obtain ⟨k0, k1, e⟩ := Math64.Hypot.guess_eq (g := g) hp
  rw [Math64.Trig.u2d_eq, Math64.Trig.u2d_eq, e]
  exact ⟨k0, k1, rfl⟩

end AsIf.AArch64.Machine64
