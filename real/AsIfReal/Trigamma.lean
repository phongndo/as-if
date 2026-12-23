import AsIfReal.TrigammaAll
import AsIfReal.TrigammaPos
import AsIfReal.TrigammaSmall
import AsIfReal.TrigammaTail
import AsIfReal.TrigammaSpecial

/-!
# `trigammaf`

`as_if_trigammaf_cr` returns the correctly rounded trigamma function, the derivative of the logarithmic derivative of `Real.Gamma`,
for every finite input that is not a pole.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIfReal.Stirling

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

namespace Trigamma
open AsIf.Trigamma AsIfReal.Softsign AsIf.Alg

/-- From `2^33` on the code has its own branch. -/
theorem of_large {x : W} (lo : 0x50000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_trigammaf_cr x = asif_mc_trigamma_tail x (fdiv 0x3f800000#32 x) := by
  have none : x ∉ hardWords := fun m => by
    have t : (hardWords.all fun w => !(Nat.ble 0x50000000 w.toNat && Nat.blt w.toNat 0x7f800000)) = true := by decide +kernel
    have := List.all_eq_true.mp t x m
    rw [Nat.ble_eq.mpr lo, Nat.blt_eq.mpr hi] at this; cases this
  rw [next_eq ⟨by omega, by omega, fun _ => by omega⟩ none]
  unfold next
  dsimp only
  rw [mag_ult_f (by simp; omega), cond_f, sign_test, decide_eq_false (by omega), Bool.not_false, cond_t, BitVec.ule,
    decide_eq_true (by change 0x50000000 ≤ x.toNat; omega), cond_t]

theorem left_binade {c : ℕ} (c0 : 42 ≤ c) (c1 : c < 87) : On c 0 (2^23) := by
  interval_cases c
  exacts [binade42, binade43, binade44, binade45, binade46, binade47, binade48,
    binade49, binade50, binade51, binade52, binade53, binade54, binade55,
    binade56, binade57, binade58, binade59, binade60, binade61, binade62,
    binade63, binade64, binade65, binade66, binade67, binade68, binade69,
    binade70, binade71, binade72, binade73, binade74, binade75, binade76,
    binade77, binade78, binade79, binade80, binade81, binade82, binade83,
    binade84, binade85, binade86]

theorem right_binade {c : ℕ} (c0 : 42 ≤ c) (c1 : c < 97) : OnR c 0 (2^23) := by
  interval_cases c
  exacts [right_binade42, right_binade43, right_binade44, right_binade45, right_binade46, right_binade47, right_binade48,
    right_binade49, right_binade50, right_binade51, right_binade52, right_binade53, right_binade54, right_binade55,
    right_binade56, right_binade57, right_binade58, right_binade59, right_binade60, right_binade61, right_binade62,
    right_binade63, right_binade64, right_binade65, right_binade66, right_binade67, right_binade68, right_binade69,
    right_binade70, right_binade71, right_binade72, right_binade73, right_binade74, right_binade75, right_binade76,
    right_binade77, right_binade78, right_binade79, right_binade80, right_binade81, right_binade82, right_binade83,
    right_binade84, right_binade85, right_binade86, right_binade87, right_binade88, right_binade89, right_binade90,
    right_binade91, right_binade92, right_binade93, right_binade94, right_binade95, right_binade96]

/-- From `2^-22` to `2^33`. -/
theorem right_correct {x : W} (lo : 0x34800000 ≤ x.toNat) (hi : x.toNat < 0x50000000) : Right x :=
  OnR.word (right_binade (c := x.toNat/2^23 - 63) (by omega) (by omega)) (by omega) (by omega) (by omega)

/-- From `2^23` on every number is an integer. -/
theorem whole_large {x : W} (big : 0x4b000000 ≤ x.toNat % 2^31) : ∃ n : ℤ, real x = n := by
  have c := (val_code x).1
  rw [value_fields (by omega)] at c
  have d : ((2^149 : ℕ) : ℤ) ∣ val x := by
    rw [← Int.natAbs_dvd_natAbs, c, Int.natAbs_natCast]
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _
  obtain ⟨n, hn⟩ := d
  refine ⟨n, ?_⟩
  unfold real
  rw [hn, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

/-- Below `-2^-22`. -/
theorem left_correct {x : W} (fx : finite x) (s : 2^31 ≤ x.toNat) (lo : 0x34800000 ≤ x.toNat % 2^31) (np : ∀ m : ℕ, real x ≠ -m) :
    Right x := by
  have f := AsIf.Exp.fields fx
  have ni : ∀ n : ℤ, real x ≠ n := by
    intro n e
    have p : real x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (val_code x).2.2 s) (by positivity)
    refine np n.natAbs ?_
    have : n ≤ 0 := by rw [e] at p; exact_mod_cast p
    rw [e, ← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
  by_cases big : 0x4b000000 ≤ x.toNat % 2^31
  · exact absurd (whole_large big) (by rintro ⟨n, e⟩; exact ni n e)
  exact On.word (left_binade (c := x.toNat % 2^31/2^23 - 63) (by omega) (by omega)) s (by omega) (by omega) ni

end Trigamma

/-- **`as_if_trigammaf_cr` is correctly rounded.** For every finite input that is not a pole of the trigamma function, subnormals included,
the result is the binary32 number nearest to `trigamma x`, ties to even, or `+inf` where the value is at least `2^128 - 2^103`. -/
theorem trigammaf_correct {x : BitVec 32} (fx : finite x) (np : ∀ m : ℕ, real x ≠ -m) :
    Nearest (trigamma (real x)) (as_if_trigammaf_cr x) := by
  have f := AsIf.Exp.fields fx
  have nz : x.toNat % 2^31 ≠ 0 := by
    intro z
    refine np 0 ?_
    have c := (val_code x).1
    rw [z, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  by_cases h0 : x.toNat % 2^31 ≤ 0x1f800000
  · exact Trigamma.least_correct nz h0
  by_cases h1 : x.toNat % 2^31 < 0x34800000
  · exact Trigamma.tiny_correct (by omega) h1
  by_cases s : 2^31 ≤ x.toNat
  · exact Trigamma.left_correct fx s (by omega) np
  by_cases h2 : x.toNat < 0x50000000
  · exact Trigamma.right_correct (by omega) h2
  · rw [Trigamma.of_large (by omega) (by omega)]
    exact Trigamma.tail_correct (by omega) (by omega)

/-- The function of the theorem, as a series and from `Real.Gamma`. -/
theorem trigamma_is {x : ℝ} : trigamma x = deriv (logDeriv Real.Gamma) x ∧ (0 < x → trigamma x = ∑' k : ℕ, 1/(x+k)^2) :=
  ⟨rfl, Stirling.trigamma_sum⟩

end AsIfReal
