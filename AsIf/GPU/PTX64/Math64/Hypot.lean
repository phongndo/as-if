import AsIf.GPU.PTX64.Specs

/-! **The PTX text of `asif_m64_hypot_guess` computes the Lean definition**, for the inputs in the
contract. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_hypot_guess

theorem hypotGuess {W : World} : Fulfils W Lib.asif_m64_hypot_guess Specs.asif_m64_hypot_guess := by
  ptx_start asif_m64_hypot_guess [] [m, n, d, g]
  obtain ⟨k0, k1, e⟩ := Math64.Hypot.guess_eq (g := g) hp
  rw [Math64.Trig.u2d_eq, Math64.Trig.u2d_eq]
  exact ⟨fun c => ⟨k1, Math64.Hypot.guess_below e c⟩, fun c => ⟨k0, Math64.Hypot.guess_above e c⟩⟩

end AsIf.GPU.PTX64.Machine64
