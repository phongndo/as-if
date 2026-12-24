import AsIf.Math64.Hypot
import AsIfReal.Math64.Hypotf
import AsIfReal.Math64.Fmod

/-!
Correct rounding of `hypot` of `kernels/math64/hypot.h` for all 2¹²⁸ pairs of words.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64

/-- **Every pair of words** gives the exact `hypot` of the project in binary64. -/
theorem hypot_eq_hypot (x y : W64) : as_if_hypot_cr x y =
    BitVec.ofNat 64 (AsIf.Hypot.hypot .binary64 0x7ff8000000000000 x.toNat y.toNat) :=
  AsIf.Math64.Hypot.eq_hypot x y

/-- **`hypot` is correctly rounded** for all finite `x` and `y`: the nearest binary64 number to
`√(x² + y²)`, ties to even, also for subnormal results. It is infinity when the root is at or above
the midpoint that follows the largest number. -/
theorem hypot_correct {x y : W64} (hx : Float64.finite x) (hy : Float64.finite y) :
    Nearest64 (√(real64 x ^ 2 + real64 y ^ 2)) (as_if_hypot_cr x y) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q := ⟨_, rfl⟩
  have r (w : W64) : real64 w = (Float64.val w : ℝ)/2^q := by rw [hq]; rfl
  have square (w : W64) : (Float64.val w : ℝ)^2 =
      ((value Format.binary64.n (w.toNat % 2^63) ^ 2 : ℕ) : ℝ) := by
    rw [Fmod.val_signed]
    generalize value Format.binary64.n (w.toNat % 2^63) = v
    cases w.msb <;> simp [AsIf.Math64.Widen.signed]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = value Format.binary64.n (x.toNat % 2^63) ^ 2 +
    value Format.binary64.n (y.toNat % 2^63) ^ 2 := ⟨_, rfl⟩
  have sum : real64 x ^ 2 + real64 y ^ 2 = (s:ℝ)/(2^q)^2 := by
    rw [r, r, div_pow, div_pow, ← add_div, square, square, ← Nat.cast_add, ← hs]
  have code : (as_if_hypot_cr x y).toNat = AsIf.Hypot.mag .binary64 s := by
    rw [AsIf.Math64.Hypot.finite_eq hx hy, hs]
    rfl
  have near := nearest_root .binary64 s
  rw [← hq, ← sum, ← code] at near
  exact near

/-- Two zeros of any sign give `+0`. -/
theorem hypot_zero {x y : W64} (hx : x.toNat % 2^63 = 0) (hy : y.toNat % 2^63 = 0) :
    as_if_hypot_cr x y = 0#64 := by
  rw [hypot_eq_hypot]
  unfold AsIf.Hypot.hypot
  change BitVec.ofNat 64 (if x.toNat % 2^63 = 0x7ff0000000000000 ∨
    y.toNat % 2^63 = 0x7ff0000000000000 then _ else
      if 0x7ff0000000000000 < x.toNat % 2^63 ∨ 0x7ff0000000000000 < y.toNat % 2^63 then _ else
        AsIf.Hypot.mag .binary64 (value _ (x.toNat % 2^63) ^ 2 + value _ (y.toNat % 2^63) ^ 2)) = _
  have z : value Format.binary64.n 0 ^ 2 + value Format.binary64.n 0 ^ 2 = 0 := by simp [value]
  rw [hx, hy, ite_eq_right (by omega), ite_eq_right (by omega), z, AsIf.Hypot.mag_zero]

/-- **Infinities and NaNs.** An infinity of either sign gives `+∞`, also next to a NaN. Otherwise a
NaN gives the NaN `0x7ff8000000000000`. -/
theorem hypot_special {x y : W64} (h : ¬ (Float64.finite x ∧ Float64.finite y)) :
    as_if_hypot_cr x y =
      if x.toNat % 2^63 = 0x7ff0000000000000 ∨ y.toNat % 2^63 = 0x7ff0000000000000 then
        0x7ff0000000000000#64
      else 0x7ff8000000000000#64 := AsIf.Math64.Hypot.special_eq h

end AsIfReal.Math64
