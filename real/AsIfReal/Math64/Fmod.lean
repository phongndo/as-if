import AsIf.Math64.Fmod
import AsIfReal.Math64.Fmodf
import AsIfReal.Math64.Nearest

/-!
`fmod` of `kernels/math64/fmod.h` for all 2¹²⁸ pairs of words: the remainder of the division with a
quotient that is rounded toward zero. It is a binary64 number, so the result is exact.
-/

namespace AsIfReal.Math64.Fmod
open AsIf AsIf.Grid AsIf.Math64
open AsIf.Math64.Widen (signed)

theorem msb_sign (w : W64) : w.msb = decide (Format.binary64.sign ≤ w.toNat) := by
  rw [BitVec.msb_eq_decide]
  rfl

/-- A word is its sign bit and its magnitude. -/
theorem val_signed (w : W64) :
    Float64.val w = signed w.msb (value Format.binary64.n (w.toNat % 2^63)) := by
  rw [msb_sign]
  unfold Float64.val EFT.signedVal signed
  simp only [decide_eq_true_eq]
  rfl

/-- The two zeros are the only words of the number zero, so the cases of `fmod_correct` and
`fmod_special` are complementary. -/
theorem real64_eq_zero (w : W64) : real64 w = 0 ↔ w.toNat % 2^63 = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 1074 := ⟨_, rfl⟩
  have r : real64 w = (Float64.val w : ℝ)/2^q := by rw [hq]; rfl
  rw [r, div_eq_zero_iff, or_iff_left (two_pow_pos q).ne', Int.cast_eq_zero, val_signed]
  have z : value Format.binary64.n (w.toNat % 2^63) = 0 ↔ w.toNat % 2^63 = 0 := by
    constructor
    · intro h
      by_contra n
      exact (Division.positive Format.binary64.nt (Nat.pos_of_ne_zero n)).ne' h
    · intro h
      rw [h]
      simp [value]
  rw [← z]
  cases w.msb <;> simp [signed]

/-- The fields of a word that is written from a sign and a finite code. -/
theorem packed_fields {s : Bool} {w : ℕ} (h : w < Format.binary64.inf) :
    (BitVec.ofNat 64 (Format.binary64.pack s w)).msb = s ∧
      (BitVec.ofNat 64 (Format.binary64.pack s w)).toNat % 2^63 = w := by
  have inf : Format.binary64.inf = 0x7ff0000000000000 := rfl
  have sign : Format.binary64.sign = 2^63 := rfl
  have e : (BitVec.ofNat 64 (Format.binary64.pack s w)).toNat = Format.binary64.pack s w := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    unfold Format.pack
    split <;> omega
  have p := Format.packed (f := .binary64) (m := w) s (by omega)
  rw [msb_sign, e]
  exact ⟨p.2, p.1⟩

end AsIfReal.Math64.Fmod

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 Fmod
open AsIf.Math64.Widen (signed)

/-- **`fmod` is exact** for finite `x` and finite `y ≠ 0`: the result is `x - y*n`, where `n` is
`x/y` without its fraction. It is smaller than `y`, and it has the sign bit of `x`, also when it is
zero. -/
theorem fmod_correct {x y : W64} (hx : Float64.finite x) (hy : Float64.finite y)
    (y0 : real64 y ≠ 0) :
    Float64.finite (as_if_fmod_cr x y) ∧
      real64 (as_if_fmod_cr x y) = real64 x - real64 y * truncate (real64 x / real64 y) ∧
      |real64 (as_if_fmod_cr x y)| < |real64 y| ∧ (as_if_fmod_cr x y).msb = x.msb := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 1074 := ⟨_, rfl⟩
  have r (w : W64) : real64 w = (Float64.val w : ℝ)/2^q := by rw [hq]; rfl
  have t := two_pow_pos q
  have b0 : 0 < y.toNat % 2^63 := by
    apply Nat.pos_of_ne_zero
    exact fun e => y0 ((real64_eq_zero y).mpr e)
  obtain ⟨w, hw, vw⟩ := Fmodf.remainder_code .binary64 (a := x.toNat % 2^63) (b := y.toNat % 2^63)
    hx hy b0
  have code : as_if_fmod_cr x y = BitVec.ofNat 64 (Format.binary64.pack x.msb w) := by
    rw [AsIf.Math64.Fmod.eq_fmod, msb_sign,
      ← Optimizations.Remainder.signed 0x7ff8000000000000 hx hy b0 ⟨hw, vw⟩]
  obtain ⟨sign, mag⟩ := packed_fields (s := x.msb) hw
  rw [← code] at sign mag
  have pos : 0 < value Format.binary64.n (y.toNat % 2^63) := Division.positive Format.binary64.nt b0
  have fin : Float64.finite (as_if_fmod_cr x y) := by
    change _ % 2^63 < _
    rw [mag]
    exact hw
  have value_eq : real64 (as_if_fmod_cr x y) =
      (signed x.msb (value Format.binary64.n (x.toNat % 2^63) %
        value Format.binary64.n (y.toNat % 2^63)) : ℝ)/2^q := by
    rw [r, val_signed, sign, mag, vw]
  have size (s : Bool) (n : ℕ) : |(signed s n : ℝ)/2^q| = (n:ℝ)/2^q := by
    rw [abs_div, abs_of_pos t]
    cases s <;> simp [signed]
  refine ⟨fin, ?_, ?_, sign⟩
  · rw [value_eq, r x, r y, val_signed x, val_signed y]
    exact (signed_remainder pos t _ _).symm
  · rw [value_eq, r y, val_signed y, size, size]
    have := Nat.mod_lt (value Format.binary64.n (x.toNat % 2^63)) pos
    gcongr

/-- **The other pairs.** An infinite `x`, a zero `y` and a NaN operand give the NaN
`0x7ff8000000000000`. A finite `x` with an infinite `y` is the result itself. -/
theorem fmod_special {x y : W64}
    (h : ¬ (Float64.finite x ∧ Float64.finite y ∧ y.toNat % 2^63 ≠ 0)) :
    as_if_fmod_cr x y =
      if 0x7ff0000000000000 ≤ x.toNat % 2^63 ∨ 0x7ff0000000000000 < y.toNat % 2^63 ∨
        y.toNat % 2^63 = 0 then 0x7ff8000000000000#64 else x := by
  have h' : ¬ (x.toNat % 2^63 < 0x7ff0000000000000 ∧ y.toNat % 2^63 < 0x7ff0000000000000 ∧
    y.toNat % 2^63 ≠ 0) := h
  rw [AsIf.Math64.Fmod.eq_fmod]
  unfold Optimizations.Remainder.fmod
  change BitVec.ofNat 64 (if 0x7ff0000000000000 ≤ x.toNat % 2^63 ∨
    0x7ff0000000000000 < y.toNat % 2^63 ∨ y.toNat % 2^63 = 0 then _
      else if y.toNat % 2^63 = 0x7ff0000000000000 then _ else _) = _
  by_cases c : 0x7ff0000000000000 ≤ x.toNat % 2^63 ∨ 0x7ff0000000000000 < y.toNat % 2^63 ∨
      y.toNat % 2^63 = 0
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_left (by omega), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

end AsIfReal.Math64
