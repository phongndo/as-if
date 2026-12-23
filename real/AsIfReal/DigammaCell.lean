import AsIfReal.DigammaModel

/-! Numbers away from the rounding midpoints, and the bounds of the error of `as_if_digammaf_cr`. -/

namespace AsIfReal.Digamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling

set_option maxRecDepth 10000

/-- `|y|` is more than `δ` away from all odd numbers of 25 bits, scaled by powers of two. -/
def Away (δ y : ℝ) : Prop := ∀ (z : ℕ) (j : ℤ), 2^24 < z → z < 2^25 → z % 2 = 1 → δ < |(|y| - z*2^j)|

theorem Away.neg {δ y : ℝ} (h : Away δ y) : Away δ (-y) := by unfold Away; rw [abs_neg]; exact h

theorem Away.mono {δ δ' y : ℝ} (h : Away δ y) (le : δ' ≤ δ) : Away δ' y :=
  fun z j a b c => le.trans_lt (h z j a b c)

theorem Away.scale {δ y : ℝ} (h : Away δ y) (s : ℤ) : Away (δ*2^s) (y*2^s) := by
  intro z j a b c
  have p : (0:ℝ) < 2^s := by positivity
  have := h z (j-s) a b c
  rw [abs_mul, abs_of_pos p, show |y| * 2^s - z*2^j = (|y| - z*2^(j-s))*2^s by rw [zpow_sub₀ two_ne_zero]; field_simp,
    abs_mul, abs_of_pos p]
  exact mul_lt_mul_of_pos_right this p

theorem below {Y D : ℝ} {h : ℕ} (hD : D*2^25 < 2^h) (lo : 2^h ≤ Y) {z : ℕ} {j : ℤ} (hz : z < 2^25)
    (hj : j ≤ h - 25) : D < |Y - z*2^j| := by
  have H : (0:ℝ) < 2^h := by positivity
  have z1 : (z:ℝ) ≤ 2^25 - 1 := by
    have : z + 1 ≤ 2^25 := hz
    have : ((z + 1 : ℕ) : ℝ) ≤ (2^25 : ℕ) := by exact_mod_cast this
    push_cast at this; linarith
  have m : (z:ℝ)*2^j ≤ (2^25 - 1)*(2^h/2^25) := by
    have : (2:ℝ)^j ≤ 2^h/2^25 := by
      refine (zpow_le_zpow_right₀ one_le_two hj).trans (le_of_eq ?_)
      rw [zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num
    exact mul_le_mul z1 this (by positivity) (by norm_num)
  have e : (2^25 - 1)*((2:ℝ)^h/2^25) = 2^h - 2^h/2^25 := by ring
  have f : D < 2^h/2^25 := by rwa [lt_div_iff₀ (by positivity)]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith

theorem beyond {Y D : ℝ} {h : ℕ} (hD : D*2^25 < 2^h) (up : Y < 2^(h+1)) {z : ℕ} {j : ℤ} (hz : 2^24 < z)
    (hj : (h:ℤ) - 23 ≤ j) : D < |Y - z*2^j| := by
  have H : (0:ℝ) < 2^h := by positivity
  have z1 : (2:ℝ)^24 + 1 ≤ z := by
    have : ((2^24 + 1 : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    push_cast at this; linarith
  have m : ((2:ℝ)^24 + 1)*(2^(h+1)/2^24) ≤ z*2^j := by
    have : (2:ℝ)^(h+1)/2^24 ≤ 2^j := by
      refine (le_of_eq ?_).trans (zpow_le_zpow_right₀ one_le_two hj)
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, pow_succ]; norm_num; ring
    gcongr
  have e : ((2:ℝ)^24 + 1)*(2^(h+1)/2^24) = 2^(h+1) + 4*(2^h/2^25) := by rw [pow_succ]; ring
  have f : D < 2^h/2^25 := by rwa [lt_div_iff₀ (by positivity)]
  rw [abs_sub_comm]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have : 0 < (2:ℝ)^h/2^25 := by positivity
  linarith

/-! ### The inputs and the error -/

/-- The magnitude of the input `i` of a binade. -/
noncomputable def mag (b i : ℕ) : ℝ := (((2^23+i)*unitS b : ℕ):ℝ)/unitN b

theorem unitN_pos (b : ℕ) : 0 < unitN b := Nat.pow_pos (by decide)
theorem unitS_pos (b : ℕ) : 0 < unitS b := Nat.pow_pos (by decide)

theorem mag_pos (b i : ℕ) : 0 < mag b i := by
  have := unitN_pos b; have := unitS_pos b; unfold mag; positivity

/-- The error of the part `π*cot (π*r)` of size `c`, in units of `2^-48`. -/
noncomputable def cost (c : ℝ) : ℝ := if c ≤ 20 then 104*c + min (114*c) 11 else 220*c

theorem weigh_le {P : ℕ} {c : ℝ} {n : ℕ} (c0 : 0 ≤ c) (h : c*2^P ≤ n) : cost c*2^P ≤ weigh P n := by
  have p : (0:ℝ) < 2^P := by positivity
  have m1 := min_le_left (114*c) 11
  have m2 := min_le_right (114*c) 11
  have cp : 0 ≤ c*2^P := by positivity
  have t : cost c*2^P ≤ 220*(c*2^P) := by
    unfold cost; split
    · have : (104*c + min (114*c) 11)*2^P ≤ (218*c)*2^P := by gcongr; linarith
      linarith
    · linarith
  unfold weigh
  simp only [cond_eq_ite, Nat.ble_eq]
  split
  · rename_i k
    have k : (n:ℝ) ≤ 20*2^P := by exact_mod_cast k
    have c1 : c ≤ 20 := le_of_mul_le_mul_right (h.trans k) p
    unfold cost; rw [ite_eq_left c1]
    split
    · have : (104*c + min (114*c) 11)*2^P ≤ (218*c)*2^P := by gcongr; linarith
      push_cast; linarith
    · have : (104*c + min (114*c) 11)*2^P ≤ (104*c + 11)*2^P := by gcongr
      push_cast; linarith
  · push_cast; linarith

end AsIfReal.Digamma
