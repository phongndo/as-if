import AsIf.Math64.Fmodf
import AsIfReal.Math64.Fmaf

/-!
`fmodf` of `kernels/math64/fmodf.h` for all 2⁶⁴ pairs of words: the remainder of the division with a
quotient that is rounded toward zero. It is a binary32 number, so the result is exact.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.EFT.Lane
open AsIf.Math64.Widen (signed)

/-- The integer between `0` and `r` that is nearest to `r`. -/
noncomputable def truncate (r : ℝ) : ℤ := if 0 ≤ r then ⌊r⌋ else ⌈r⌉

theorem truncate_neg (r : ℝ) : truncate (-r) = -truncate r := by
  unfold truncate
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), Int.floor_neg]
  · simp
  · rw [ite_eq_right (by linarith), ite_eq_left h.le, Int.ceil_neg]

theorem truncate_nat (a b : ℕ) : truncate ((a:ℝ)/b) = (a/b : ℕ) := by
  unfold truncate
  rw [ite_eq_left (by positivity)]
  rw [Int.floor_div_natCast, Int.floor_natCast]
  rfl

/-- The remainder of signed numbers, from that of their magnitudes. -/
theorem signed_remainder {a b : ℕ} (hb : 0 < b) {t : ℝ} (ht : 0 < t) (p q : Bool) :
    (signed p a : ℝ)/t - (signed q b : ℝ)/t * truncate ((signed p a : ℝ)/t/((signed q b : ℝ)/t)) =
      (signed p (a % b) : ℝ)/t := by
  have b0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (a:ℝ) = b*(a/b : ℕ) + (a % b : ℕ) := by exact_mod_cast (Nat.div_add_mod a b).symm
  have cancel (u v : ℝ) : u/t/(v/t) = u/v := div_div_div_cancel_right₀ ht.ne' u v
  rw [cancel]
  cases p <;> cases q <;>
    simp only [signed, Bool.false_eq_true, ite_true, ite_false, Int.cast_neg,
      Int.cast_natCast, neg_div, div_neg, truncate_neg, truncate_nat] <;>
    rw [e] <;> field_simp <;> ring

/-- A word is its sign bit and its magnitude. -/
theorem val_signed_code (w : W) :
    val w = signed w.msb (value Format.binary32.n (w.toNat % 2^31)) := by
  rw [msb32]
  unfold val EFT.signedVal signed
  simp only [decide_eq_true_eq]
  rfl

/-- The two zeros are the only words of the number zero, so the cases of `fmodf_correct` and
`fmodf_special` are complementary. -/
theorem real_eq_zero (w : W) : real w = 0 ↔ w.toNat % 2^31 = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 149 := ⟨_, rfl⟩
  have r : real w = (val w : ℝ)/2^q := by rw [hq]; rfl
  rw [r, div_eq_zero_iff, or_iff_left (two_pow_pos q).ne', Int.cast_eq_zero, val_signed_code]
  have z : value Format.binary32.n (w.toNat % 2^31) = 0 ↔ w.toNat % 2^31 = 0 := by
    constructor
    · intro h
      by_contra n
      exact (Division.positive Format.binary32.nt (Nat.pos_of_ne_zero n)).ne' h
    · intro h
      rw [h]
      simp [value]
  rw [← z]
  cases w.msb <;> simp [signed]

/-- **Every pair of words** gives the exact remainder that the vector expansion of `fmod` uses. -/
theorem fmodf_eq_fmod (x y : W) : as_if_fmodf_cr x y = BitVec.ofNat 32
    (Optimizations.Remainder.fmod .binary32 0x7fc00000 x.toNat y.toNat) := Fmodf.eq_fmod x y

/-- The fields of a word that is written from a sign and a finite code. -/
theorem packed_word {s : Bool} {w : ℕ} (h : w < Format.binary32.inf) :
    (BitVec.ofNat 32 (Format.binary32.pack s w)).msb = s ∧
      (BitVec.ofNat 32 (Format.binary32.pack s w)).toNat % 2^31 = w := by
  have inf : Format.binary32.inf = 0x7f800000 := rfl
  have sign : Format.binary32.sign = 2^31 := rfl
  have e : (BitVec.ofNat 32 (Format.binary32.pack s w)).toNat = Format.binary32.pack s w := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    unfold Format.pack
    split <;> omega
  have p := Format.packed (f := .binary32) (m := w) s (by omega)
  rw [msb32, e]
  exact ⟨p.2, p.1⟩

/-- **`fmodf` is exact** for finite `x` and finite `y ≠ 0`: the result is `x - y*n`, where `n` is
`x/y` without its fraction. It is smaller than `y`, and it has the sign bit of `x`, also when it is
zero. -/
theorem fmodf_correct {x y : W} (hx : finite x) (hy : finite y) (y0 : real y ≠ 0) :
    finite (as_if_fmodf_cr x y) ∧
      real (as_if_fmodf_cr x y) = real x - real y * truncate (real x / real y) ∧
      |real (as_if_fmodf_cr x y)| < |real y| ∧ (as_if_fmodf_cr x y).msb = x.msb := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 149 := ⟨_, rfl⟩
  have r (w : W) : real w = (val w : ℝ)/2^q := by rw [hq]; rfl
  have t := two_pow_pos q
  have b0 : 0 < y.toNat % 2^31 := by
    apply Nat.pos_of_ne_zero
    exact fun e => y0 ((real_eq_zero y).mpr e)
  obtain ⟨w, hw, vw⟩ := Fmodf.remainder_code .binary32 (a := x.toNat % 2^31) (b := y.toNat % 2^31)
    hx hy b0
  have code : as_if_fmodf_cr x y = BitVec.ofNat 32 (Format.binary32.pack x.msb w) := by
    rw [fmodf_eq_fmod, msb32, ← Optimizations.Remainder.signed 0x7fc00000 hx hy b0 ⟨hw, vw⟩]
  obtain ⟨sign, mag⟩ := packed_word (s := x.msb) hw
  rw [← code] at sign mag
  have pos : 0 < value Format.binary32.n (y.toNat % 2^31) := Division.positive Format.binary32.nt b0
  have fin : finite (as_if_fmodf_cr x y) := by
    change _ % 2^31 < _
    rw [mag]
    exact hw
  have value_eq : real (as_if_fmodf_cr x y) =
      (signed x.msb (value Format.binary32.n (x.toNat % 2^31) %
        value Format.binary32.n (y.toNat % 2^31)) : ℝ)/2^q := by
    rw [r, val_signed_code, sign, mag, vw]
  have size (s : Bool) (n : ℕ) : |(signed s n : ℝ)/2^q| = (n:ℝ)/2^q := by
    rw [abs_div, abs_of_pos t]
    cases s <;> simp [signed]
  refine ⟨fin, ?_, ?_, sign⟩
  · rw [value_eq, r x, r y, val_signed_code x, val_signed_code y]
    exact (signed_remainder pos t _ _).symm
  · rw [value_eq, r y, val_signed_code y, size, size]
    have := Nat.mod_lt (value Format.binary32.n (x.toNat % 2^31)) pos
    gcongr

/-- **The other pairs.** An infinite `x`, a zero `y` and a NaN operand give the NaN `0x7fc00000`.
A finite `x` with an infinite `y` is the result itself. -/
theorem fmodf_special {x y : W} (h : ¬ (finite x ∧ finite y ∧ y.toNat % 2^31 ≠ 0)) :
    as_if_fmodf_cr x y =
      if 0x7f800000 ≤ x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31 ∨ y.toNat % 2^31 = 0 then
        0x7fc00000#32
      else x := by
  have h' : ¬ (x.toNat % 2^31 < 0x7f800000 ∧ y.toNat % 2^31 < 0x7f800000 ∧ y.toNat % 2^31 ≠ 0) := h
  rw [fmodf_eq_fmod]
  unfold Optimizations.Remainder.fmod
  change BitVec.ofNat 32 (if 0x7f800000 ≤ x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31 ∨
    y.toNat % 2^31 = 0 then _ else if y.toNat % 2^31 = 0x7f800000 then _ else _) = _
  by_cases c : 0x7f800000 ≤ x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31 ∨ y.toNat % 2^31 = 0
  · rw [ite_eq_left c, ite_eq_left c]
  · rw [ite_eq_right c, ite_eq_right c, ite_eq_left (by omega), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

end AsIfReal.Math64
