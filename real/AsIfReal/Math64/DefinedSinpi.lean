import AsIfReal.Math64.DefinedTrigTurn
import AsIfReal.Math64.SineSign
import AsIf.Math64.Defined.Sinpi
import AsIf.Math64.Defined.Cospi

/-! C defines every operation that `sinpi` and `cospi` of `kernels/math64` execute, for all words. -/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Math64.Defined AsIf.Float64 Turn DefinedTurn

/-- What both functions know after the test for infinities and NaNs. -/
theorem DefinedTurn.reduced {x : W64}
    (h : BitVec.ule 0x7ff0000000000000#64 (x &&& 0x7fffffffffffffff#64) = false) :
    asif_m64_half_turns_defined (x &&& 0x7fffffffffffffff#64) = true ∧
      ∀ cosine, asif_m64_sinpi_guess_defined cosine
        (dabs (asif_m64_half_turns (x &&& 0x7fffffffffffffff#64)).f) = true := by
  change BitVec.ule 0x7ff0000000000000#64 (dabs x) = false at h
  change asif_m64_half_turns_defined (dabs x) = true ∧ ∀ cosine,
    asif_m64_sinpi_guess_defined cosine (dabs (asif_m64_half_turns (dabs x)).f) = true
  have fx : finite (dabs x) := by
    have h : ¬ 0x7ff0000000000000 ≤ (dabs x).toNat := of_decide_eq_false h
    change (dabs x).toNat % 2^63 < 0x7ff0000000000000
    omega
  have pos : 0 ≤ real64 (dabs x) := by rw [real64_dabs]; exact abs_nonneg _
  obtain ⟨-, ft, -, f1, -, -⟩ := half_turns fx pos
  exact ⟨half_turns_defined fx pos, fun cosine => sinpi_guess_defined cosine (finite_dabs.mpr ft)
    (by rw [real64_dabs]; exact abs_nonneg _) (by rwa [real64_dabs])⟩

/-- **`as_if_sinpi_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_sinpi_cr_is_defined (fuel : ℕ) (x : W64) :
    as_if_sinpi_cr_defined fuel x = true := by
  unfold as_if_sinpi_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  obtain ⟨h, g⟩ := reduced top
  simp only [h, g, sinpi_tiny_defined, sinpi_near_defined, Bool.cond_self, Bool.true_and]

/-- **`as_if_cospi_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_cospi_cr_is_defined (fuel : ℕ) (x : W64) :
    as_if_cospi_cr_defined fuel x = true := by
  unfold as_if_cospi_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  obtain ⟨h, g⟩ := reduced top
  simp only [h, g, sinpi_near_defined, cond_iff, implies_true, and_true, Bool.true_and]

end AsIfReal.Math64
