import AsIfReal.Math64.LnSide
import AsIfReal.Math64.Normal
import AsIfReal.Math64.Round
import AsIfReal.Math64.Rounded
import AsIf.Math64.Source.PowerRound

/-!
The exact step of `kernels/math64/power_round.h`: a power `b^y` between two neighbors of the format,
rounded by comparing its logarithm with that of the midpoint.
-/

namespace AsIfReal.Math64.PowerRound
open AsIf AsIf.Grid AsIf.Math64 _root_.AsIf.Dyadic Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The code of a number below `2^53`. -/
theorem small_code {y : W64} (h : |real64 y| < 2^53) : y.toNat % 2^63 < 1076 * 2^52 := by
  by_contra n
  obtain ⟨-, e⟩ := real64_power (w := BitVec.ofNat 64 (1076 * 2^52)) (b := 1076) (by decide)
    (by norm_num) (by norm_num)
  rw [real64_pos (by decide),
    show (BitVec.ofNat 64 (1076 * 2^52)).toNat = 1076 * 2^52 by decide] at e
  have := point_le (f := .binary64) (not_lt.mp n)
  rw [e, ← (real64_code y).1] at this
  norm_num at this h
  linarith

/-- The fields of an argument below `2^53` are the arguments of `asif_m64_ln_side`. -/
theorem argument (y : W64) (h : |real64 y| < 2^53) :
    dyadic (BitVec.setWidth 32 (y >>> 63))
      (cond ((BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32) == 0#32) (y &&& 0xfffffffffffff#64)
        ((y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64))
      (cond ((BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32) == 0#32) 0x432#32
        (0x433#32 - (BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32))) = real64 y := by
  have ly := y.isLt
  have fy := small_code h
  clear h
  have en : (BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32).toNat = y.toNat % 2^63 / 2^52 := by
    rw [BitVec.toNat_and, show (0x7ff#32).toNat = 2^11-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have fn : (y &&& 0xfffffffffffff#64).toNat = y.toNat % 2^63 % 2^52 := by
    rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have on : ((y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      2^52 + y.toNat % 2^63 % 2^52 := by
    rw [BitVec.or_comm, BitVec.toNat_or, fn, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one]
  have sn : sgn (BitVec.setWidth 32 (y >>> 63)) = if 2^63 ≤ y.toNat then -1 else 1 := by
    have t : (BitVec.setWidth 32 (y >>> 63)).toNat = y.toNat / 2^63 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    unfold sgn
    by_cases h : 2^63 ≤ y.toNat
    · rw [ite_eq_left h, ite_eq_right]
      intro z
      rw [z] at t
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at t
      omega
    · rw [ite_eq_right h, ite_eq_left]
      apply BitVec.eq_of_toNat_eq
      rw [t]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      omega
  generalize BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32 = e at *
  generalize (y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m1 at *
  generalize y &&& 0xfffffffffffff#64 = m0 at *
  generalize BitVec.setWidth 32 (y >>> 63) = g at *
  obtain ⟨i, hi⟩ : ∃ i, i = y.toNat % 2^63 := ⟨_, rfl⟩
  rw [← hi] at en fn on fy
  -- The magnitude.
  have key :
      ((cond (e == 0#32) m0 m1).toNat : ℝ) / 2^(cond (e == 0#32) 0x432#32 (0x433#32 - e)).toNat =
      (value (2^52) i : ℝ) / 2^1074 := by
    obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 1074 := ⟨_, rfl⟩
    rw [show (2:ℝ)^1074 = 2^D by rw [hD]]
    unfold value spacing
    by_cases z : i/2^52 = 0
    · have : e = 0#32 := BitVec.eq_of_toNat_eq (by rw [en, z]; rfl)
      rw [this]
      simp only [beq_self_eq_true, Bool.cond_true]
      rw [fn, ite_eq_left z, z, show (0x432#32).toNat = D from hD.symm]
      simp
    · have : (e == 0#32) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact z en.symm
      rw [this, Bool.cond_false, Bool.cond_false, on, ite_eq_right z]
      have s : (0x433#32 - e).toNat = D - (i/2^52 - 1) := by
        rw [BitVec.toNat_sub, en, show (0x433#32).toNat = 1075 from rfl]
        omega
      rw [s, div_eq_div_iff (by positivity) (by positivity), Nat.cast_mul, mul_assoc]
      congr 1
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      congr 1
      omega
  unfold dyadic
  rw [key, sn]
  obtain ⟨p, n⟩ := real64_split y
  by_cases h : 2^63 ≤ y.toNat
  · rw [ite_eq_left h, n h, ← hi]; push_cast; ring
  · rw [ite_eq_right h, p (not_le.mp h), ← hi]; push_cast; ring

/-- The midpoint after `c` as an argument of `asif_m64_ln_side`. -/
theorem midpoint {c : W64} (hc : c.toNat < 0x7ff0000000000000) :
    Mantissa ((asif_m64_mid c).m >>> 6) ∧
      scaled ((asif_m64_mid c).m >>> 6) ((asif_m64_mid c).e + 63#32) = cut .binary64 c.toNat := by
  obtain ⟨z, hz, lo, -, val⟩ := mid_spec hc
  obtain ⟨-, e1, e2, eq⟩ := mid_real hc
  have lt := (asif_m64_mid c).m.isLt
  -- The midpoint has at most 54 bits, so the shift drops zeros.
  have six : (asif_m64_mid c).m.toNat % 2^6 = 0 := by
    have odd : ∃ M, M < 2^54 ∧ value (2^52) c.toNat + value (2^52) (c.toNat+1) =
        M * 2^(c.toNat/2^52 - 1) := by
      refine ⟨2 * mant (2^52) c.toNat + 1, ?_, ?_⟩
      · unfold mant; split <;> omega
      · rw [step (by decide), fields]
        unfold spacing shift
        ring
    obtain ⟨M, hM, h⟩ := odd
    rw [h, Nat.mul_right_comm] at val
    have val := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) val
    have : 6 ≤ z := by
      by_contra n
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show z ≤ 5 by omega)
      have := Nat.mul_le_mul (Nat.le_of_lt hM) this
      omega
    rw [← val, show z = 6 + (z-6) by omega, pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
    exact Nat.mul_mod_left _ _
  have sh : ((asif_m64_mid c).m >>> 6).toNat = (asif_m64_mid c).m.toNat / 2^6 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨⟨by rw [sh]; omega, by rw [sh]; omega⟩, ?_⟩
  have ex : ((asif_m64_mid c).e + 63#32).toInt = (asif_m64_mid c).e.toInt + 63 := by
    rw [BitVec.toInt_add, show (63#32).toInt = 63 from rfl]
    simp only [Int.bmod_def]
    omega
  rw [← eq]
  unfold scaled fixed
  rw [ex, sh]
  obtain ⟨q, hq⟩ : ∃ q, (asif_m64_mid c).m.toNat = 2^6 * q := ⟨_, (Nat.mul_div_cancel'
    (Nat.dvd_of_mod_eq_zero six)).symm⟩
  rw [hq, Nat.mul_div_cancel_left _ (by decide), zpow_add₀ (by norm_num)]
  push_cast
  norm_num
  ring

/-- The number `b^y`. -/
noncomputable def power (y mb : W64) (eb : W) : ℝ := exp (real64 y * lnBase mb eb)

/-- **The exact step.** If `b^y` is between the numbers with the codes `c` and `c+1` and not their
midpoint, the function returns the rounding. -/
theorem near_spec {c y mb : W64} {eb : W} (hc : c.toNat < 0x7ff0000000000000)
    (small : |real64 y| < 2^53) (hb : mb = 0#64 ∨ Mantissa mb)
    (ne : power y mb eb ≠ cut .binary64 c.toNat)
    (up : cut .binary64 c.toNat < power y mb eb → Nearest64 (power y mb eb) (c + 1#64))
    (down : power y mb eb < cut .binary64 c.toNat → Nearest64 (power y mb eb) c) :
    ∃ n r, Nearest64 (power y mb eb) r ∧ ∀ fuel ≥ n,
      asif_m64_power_near fuel c y mb eb = some r := by
  obtain ⟨hz, val⟩ := midpoint hc
  have arg := argument y small
  have pos := scaled_pos hz ((asif_m64_mid c).e + 63#32)
  have form (fuel : ℕ) : asif_m64_power_near fuel c y mb eb =
      match asif_m64_ln_side fuel (BitVec.setWidth 32 (y >>> 63))
        (cond ((BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32) == 0#32) (y &&& 0xfffffffffffff#64)
          ((y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64))
        (cond ((BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32) == 0#32) 0x432#32
          (0x433#32 - (BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32))) mb eb
        ((asif_m64_mid c).m >>> 6) ((asif_m64_mid c).e + 63#32) with
      | none => none
      | some side => some (c + BitVec.setWidth 64 side) := rfl
  simp only [form]
  generalize BitVec.setWidth 32 (y >>> 63) = g at *
  generalize (cond ((BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32) == 0#32) (y &&& 0xfffffffffffff#64)
          ((y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)) = m at *
  generalize (cond ((BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32) == 0#32) 0x432#32
          (0x433#32 - (BitVec.setWidth 32 (y >>> 52) &&& 0x7ff#32))) = s at *
  generalize (asif_m64_mid c).m >>> 6 = mz at *
  generalize (asif_m64_mid c).e + 63#32 = ez at *
  obtain ⟨n, r, h⟩ := ln_side_total (minus := g) (y := m) (s := s) (eb := eb) (ez := ez) hz hb (by
    rw [arg]
    intro e
    apply ne
    rw [power, e, exp_log pos, val])
  rcases ln_side_sound hz hb (h n le_rfl) with ⟨rfl, l⟩ | ⟨rfl, l⟩ <;> rw [arg] at l
  · refine ⟨n, c + 1#64, up ?_, fun fuel hf => by rw [h fuel hf]; rfl⟩
    rw [← val]
    exact (log_lt_iff_lt_exp pos).mp l
  · refine ⟨n, c, down ?_, fun fuel hf => by rw [h fuel hf]; simp⟩
    rw [← val]
    exact (lt_log_iff_exp_lt pos).mp l

end AsIfReal.Math64.PowerRound
