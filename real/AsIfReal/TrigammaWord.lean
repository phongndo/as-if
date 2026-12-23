import AsIfReal.DigammaCell
import AsIfReal.StirlingRound
import AsIf.MathCore.DigammaMain

/-! The inputs of a binade as words. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign AsIfReal.Stirling
open AsIf.Digamma (word unitS unitN)
open AsIfReal.Digamma (mag)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {neg : Bool} {b c i n : ℕ} {x : W}

theorem word_nat (hb : b ≤ 191) (hi : i < 2^23) : (word neg b i).toNat = cond neg (2^31) 0 + ((b+63)*2^23 + i) := by
  unfold word
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega), Nat.add_assoc]

theorem word_mod (hb : b ≤ 191) (hi : i < 2^23) : (word neg b i).toNat % 2^31 = (b+63)*2^23 + i := by
  rw [word_nat hb hi]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

theorem word_abs (hb : b ≤ 191) (hi : i < 2^23) : |real (word neg b i)| = mag b i := by
  unfold real mag unitS unitN
  rw [abs_div, abs_int, (val_code _).1, word_mod hb hi, value_fields (by omega), abs_of_pos (by positivity),
    show ((b+63)*2^23+i) % 2^23 = i by omega, show ((b+63)*2^23+i)/2^23 - 1 = b+62 by omega, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega

theorem word_pos (hb : b ≤ 191) (hi : i < 2^23) : real (word false b i) = mag b i := by
  rw [← word_abs (neg := false) hb hi, abs_of_nonneg]
  exact div_nonneg (by exact_mod_cast (val_code _).2.1 (by rw [word_nat hb hi, Bool.cond_false]; omega)) (by positivity)

theorem word_neg (hb : b ≤ 191) (hi : i < 2^23) : real (word true b i) = -mag b i := by
  rw [← word_abs (neg := true) hb hi, abs_of_nonpos, _root_.neg_neg]
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (val_code _).2.2 (by rw [word_nat hb hi, Bool.cond_true]; omega)) (by positivity)

theorem word_fin (hb : b ≤ 191) (hi : i < 2^23) : finite (word neg b i) := by
  unfold finite; rw [F_sign, F_inf]; have := word_mod (neg := neg) hb hi; omega

theorem word_form (h0 : 64*2^23 ≤ x.toNat % 2^31) :
    x = word (decide (2^31 ≤ x.toNat)) (x.toNat % 2^31/2^23 - 63) (x.toNat % 2^23) := by
  have lt := x.isLt
  refine BitVec.eq_of_toNat_eq ?_
  unfold word
  rw [BitVec.toNat_ofNat]
  by_cases s : 2^31 ≤ x.toNat
  · rw [decide_eq_true s, Bool.cond_true]; omega
  · rw [decide_eq_false s, Bool.cond_false]; omega

theorem mag_form (b i : ℕ) : mag b i = (1 + (i:ℝ)/2^23)*(2^b/2^64) := by
  unfold mag unitS unitN
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rcases le_total b 64 with h | h
  · have e : (2:ℝ)^64 = 2^b*2^(64-b) := by rw [← pow_add]; congr 1; omega
    rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one, pow_add, e]; field_simp
  · have e : (2:ℝ)^b = 2^(b-64)*2^64 := by rw [← pow_add]; congr 1; omega
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, e]; field_simp

theorem mag_ge (h : n ≤ b) : 2^n/2^64 ≤ mag b i := by
  rw [mag_form]
  have a : (2:ℝ)^n/2^64 ≤ 2^b/2^64 := div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two h) (by positivity)
  exact a.trans (le_mul_of_one_le_left (by positivity) (by linarith [show (0:ℝ) ≤ (i:ℝ)/2^23 by positivity]))

theorem mag_lt (hi : i < 2^23) (h : b < n) : mag b i < 2^n/2^64 := by
  rw [mag_form]
  have a : (2:ℝ)^(b+1)/2^64 ≤ 2^n/2^64 := div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two h) (by positivity)
  refine lt_of_lt_of_le ?_ a
  have t : (i:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hi
  have p : (0:ℝ) < 2^b/2^64 := by positivity
  calc (1 + (i:ℝ)/2^23)*(2^b/2^64) < 2*(2^b/2^64) := mul_lt_mul_of_pos_right (by linarith) p
    _ = _ := by rw [pow_succ]; ring

end AsIfReal.Trigamma
