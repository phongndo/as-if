import AsIf.GPU.PTX64.Math64.Trig
import AsIf.GPU.PTX64.Math64.TrigRound
import AsIf.Machine.Math64.TrigPi

/-! The first guess of `sinpi` and `cospi` in the PTX module. -/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64

ptx_lift asif_m64_sinpi_tiny

theorem sinpi_tiny {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_sinpi_tiny Specs.asif_m64_sinpi_tiny := by
  ptx_start asif_m64_sinpi_tiny [sine_hard h] [g]
  have f := Math64.Trig.tiny_finite (g := g) hp
  exact ⟨⟨f.hi, f.lo, by decide, by decide⟩, rfl, rfl, word_lt _⟩

ptx_lift asif_m64_sinpi_guess

theorem sinpi_guess {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_sinpi_guess Specs.asif_m64_sinpi_guess := by
  ptx_start asif_m64_sinpi_guess [sine_core h, sine_round h] [s, g]
  have i := cvt32 (Math64.Trig.steps_cut hp)
  dsimp only
  cases c : lo s == 0#32 <;> simp only [Bool.cond_true, Bool.cond_false, lo_up']
  · rw [Math64.Trig.guess_cos c]
    have f := Math64.Trig.core_cos hp (256#32 - d2i32 (Math64.Trig.steps g))
    rw [← i] at f ⊢
    exact ⟨trivial, ⟨f.hi, f.lo⟩, rfl, rfl, word_lt _⟩
  · rw [Math64.Trig.guess_sin c]
    have f := Math64.Trig.core_sin hp (d2i32 (Math64.Trig.steps g))
    rw [← i] at f ⊢
    exact ⟨trivial, ⟨f.hi, f.lo⟩, rfl, rfl, word_lt _⟩

end AsIf.GPU.PTX64.Machine64
