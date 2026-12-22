import AsIfReal.Cospi
import AsIf.MathCore.CauchyAll

/-!
**The C function `as_if_cauchy_pdff_cr` rounds `1/(π*(1+x^2))` correctly for every binary32 input.**
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Cauchy Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 400

theorem div_lt_next (n : ℕ) {d : ℕ} (hd : 0 < d) : (n:ℝ)/d < ((n/d : ℕ) : ℝ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hd)]
  have := Nat.lt_mul_div_succ n hd
  have : (n:ℝ) < d*(((n/d : ℕ) : ℝ) + 1) := by exact_mod_cast this
  linarith

theorem invPi_bounds : (0:ℝ) < invPi ∧ |2^200/π - (invPi : ℝ)| ≤ 2^102 := by
  have p := abs_le.mp pi_near
  have pq : (AsIf.Sincos.pi100.toNat : ℝ) = (piQ : ℝ)*2^100 := by
    unfold piQ
    have : (AsIf.Sincos.pi100.toNat : ℤ) = AsIf.Sincos.pi100 := by decide +kernel
    have : (AsIf.Sincos.pi100.toNat : ℝ) = (AsIf.Sincos.pi100 : ℝ) := by exact_mod_cast this
    rw [this]; push_cast; field_simp
  have q3 : (3:ℝ) ≤ piQ := by
    have : (3:ℚ) ≤ piQ := by decide +kernel
    exact_mod_cast this
  have n0 : 0 < AsIf.Sincos.pi100.toNat := by decide +kernel
  have k : (invPi : ℝ) = ((2^300/AsIf.Sincos.pi100.toNat : ℕ) : ℝ) := rfl
  have lo : (invPi : ℝ) ≤ 2^200/piQ := by
    rw [k]
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    rw [pq]; push_cast; field_simp; norm_num
  have hi : 2^200/(piQ:ℝ) < invPi + 1 := by
    rw [k]
    refine lt_of_eq_of_lt ?_ (div_lt_next (2^300) n0)
    rw [pq]; push_cast; field_simp; norm_num
  have pi3 := Real.pi_gt_three
  have gap : |2^200/π - 2^200/(piQ:ℝ)| ≤ 2^101 := by
    have e : 2^200/π - 2^200/(piQ:ℝ) = 2^200*(piQ - π)/(π*piQ) := by field_simp
    have a : |(piQ:ℝ) - π| ≤ 1/2^100 := by rw [abs_sub_comm]; exact pi_near
    have b : (9:ℝ) ≤ π*piQ := by nlinarith
    rw [e, abs_div, abs_mul, abs_of_pos (show (0:ℝ) < π*piQ by positivity),
      abs_of_pos (show (0:ℝ) < 2^200 by positivity), div_le_iff₀ (by positivity)]
    calc 2^200 * |(piQ:ℝ) - π| ≤ 2^200*(1/2^100) := by gcongr
      _ ≤ 2^101*9 := by norm_num
      _ ≤ 2^101*(π*piQ) := by gcongr
  have pos : (0:ℝ) < invPi := by
    have : 0 < invPi := by decide +kernel
    exact_mod_cast this
  have g := abs_le.mp gap
  have t1 : (2:ℝ)^102 = 2^101+2^101 := by norm_num
  have t2 : (1:ℝ) ≤ 2^101 := by norm_num
  exact ⟨pos, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem real_square {x : BitVec 32} (h : 2^23 ≤ x.toNat % 2^31) :
    real x^2 = (sigOf x : ℝ)*sigOf x*4^(expOf x)/4^150 := by
  have c := (val_code x).1
  rw [value_fields h, show x.toNat % 2^31 % 2^23 = x.toNat % 2^23 by omega] at c
  change (val x).natAbs = sigOf x*2^(expOf x - 1) at c
  have e : (val x : ℝ)^2 = ((val x).natAbs : ℝ)^2 := by
    rw [Nat.cast_natAbs]; push_cast; rw [sq_abs]
  have s : (2:ℝ)^(expOf x) = 2^(expOf x - 1)*2 := by
    rw [← pow_succ]; congr 1; unfold expOf; omega
  unfold real
  rw [div_pow, e, c, show (4:ℝ)^(expOf x) = (2^(expOf x))^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, s]
  push_cast
  ring_nf

/-- The integer that the proofs compare with midpoints is the real density. -/
theorem exact_near (b m : ℕ) (hm : 2^23 ≤ m) :
    |1/(π*(1 + (m:ℝ)*m*4^b/4^150))*2^(2*(b-127))*2^200 - exact b m| ≤ 2^120 := by
  obtain ⟨K0, K1⟩ := invPi_bounds
  have s := scale_le (b := b) hm
  have pos : 0 < 4^150 + m*m*4^b := by positivity
  have posR : (0:ℝ) < 4^150 + m*m*4^b := by positivity
  have sR : (4:ℝ)^150*2^(2*(b-127)) ≤ 4^150 + m*m*4^b := by exact_mod_cast s
  -- The quotient of the powers is at most one.
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 4^150*2^(2*(b-127))/(4^150 + m*m*4^b) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr]; exact (div_le_one posR).mpr sR
  have e1 : 1/(π*(1 + (m:ℝ)*m*4^b/4^150))*2^(2*(b-127))*2^200 = 2^200/π*r := by
    rw [hr, show 1 + (m:ℝ)*m*4^b/4^150 = (4^150 + m*m*4^b)/4^150 by field_simp]
    generalize (4:ℝ)^150 + m*m*4^b = S at *
    generalize (2:ℝ)^(2*(b-127)) = Q
    generalize (4:ℝ)^150 = Z at *
    have := Real.pi_pos
    by_cases z : Z = 0
    · simp [z]
    · field_simp
  have lo : (exact b m : ℝ) ≤ invPi*r := by
    unfold Cauchy.exact
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    rw [hr]; push_cast; ring
  have hi : invPi*r < exact b m + 1 := by
    refine lt_of_eq_of_lt ?_ (div_lt_next (invPi*(4^150*2^(2*(b-127)))) pos)
    rw [hr]; push_cast; ring
  have near : |2^200/π*r - invPi*r| ≤ 2^102 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg r0]
    calc |2^200/π - (invPi:ℝ)| * r ≤ 2^102*1 := by gcongr
      _ = 2^102 := mul_one _
  rw [e1]
  have n := abs_le.mp near
  rw [abs_le]
  constructor <;> linarith [show (2:ℝ)^102 + 1 ≤ 2^120 by norm_num]

/-- Values below the midpoint after zero. -/
theorem nearest_below {v : ℝ} (h : v < 1/2^150) : Nearest v 0#32 := by
  refine ⟨by decide, fun i _ => ⟨fun n => absurd n (Nat.not_lt_zero _), fun n => ?_⟩⟩
  have m : 1 ≤ mid i := (show 1 ≤ mid 0 by decide +kernel).trans (mid_mono (Nat.zero_le i))
  have m : (1:ℝ) ≤ mid i := by exact_mod_cast m
  have c : (1:ℝ)/2^150 ≤ cut i := by unfold cut; gcongr
  rcases n with n | n <;> linarith [n]

/-- **Every finite input.** -/
theorem cauchy_pdff_correct {x : BitVec 32} (fx : finite x) :
    Nearest (1/(π*(1 + real x^2))) (as_if_cauchy_pdff_cr x) := by
  have fx' : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have sq0 : 0 ≤ real x^2 := sq_nonneg _
  have sq : real x^2 = ((value F.n (x.toNat % 2^31) : ℝ)/2^149)^2 := by
    unfold real
    rw [div_pow, div_pow, ← (val_code x).1, Nat.cast_natAbs]; push_cast; rw [sq_abs]
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with small | s
  · rw [eq_small small]
    have a : real x^2 ≤ 1/2^26 := by
      have v := value_le.mpr (show x.toNat % 2^31 ≤ 0x39000000 by omega)
      rw [show value F.n 0x39000000 = 2^136 by decide +kernel] at v
      have v : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^136 := by exact_mod_cast v
      rw [sq]
      calc ((value F.n (x.toNat % 2^31) : ℝ)/2^149)^2 ≤ (2^136/2^149)^2 := by gcongr
        _ = 1/2^26 := by norm_num
    have pp : π ≤ π*(1 + real x^2) := le_mul_of_one_le_right Real.pi_pos.le (by linarith)
    have up : π*(1 + real x^2) ≤ π*(1 + 1/2^26) := by gcongr
    refine nearest_of_cuts (by decide) (by decide) ?_ ?_
    · rw [show cut ((0x3ea2f983#32 : BitVec 32).toNat - 1) = 21361413/2^26 by
        unfold cut; rw [show mid ((0x3ea2f983#32 : BitVec 32).toNat - 1) = 21361413*2^124 by decide +kernel]
        push_cast; norm_num, lt_one_div (by norm_num) (by positivity)]
      refine up.trans_lt ?_
      nlinarith
    · rw [show cut (0x3ea2f983#32 : BitVec 32).toNat = 21361415/2^26 by
        unfold cut; rw [show mid (0x3ea2f983#32 : BitVec 32).toNat = 21361415*2^124 by decide +kernel]
        push_cast; norm_num, one_div_lt (by positivity) (by norm_num)]
      refine lt_of_lt_of_le ?_ pp
      nlinarith
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x65000000 with t | large
  · rw [real_square (by omega)]
    refine nearest_of_right (ordinary s t) ?_
    have := exact_near (expOf x) (sigOf x) (Nat.le_add_right _ _)
    simpa using this
  · rw [eq_large large fx'.le]
    have v := value_le.mpr large
    rw [show value F.n 0x65000000 = 2^224 by decide +kernel] at v
    have v : (2:ℝ)^224 ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast v
    have a : (2:ℝ)^150 ≤ real x^2 := by
      rw [sq]
      calc (2:ℝ)^150 = (2^224/2^149)^2 := by norm_num
        _ ≤ _ := by gcongr
    apply nearest_below
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith

/-- Both infinities give zero. -/
theorem cauchy_pdff_infinity : as_if_cauchy_pdff_cr 0x7f800000#32 = 0#32 ∧
    as_if_cauchy_pdff_cr 0xff800000#32 = 0#32 := by decide +kernel

/-- A NaN gives the default NaN. -/
theorem cauchy_pdff_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) :
    as_if_cauchy_pdff_cr x = 0x7fc00000#32 := by
  rw [eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

end AsIfReal
