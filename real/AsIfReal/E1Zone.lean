import AsIfReal.E1Le

/-!
The error of `asif_e1_le_df` relative to the value of `E_1`, for ranges of values. Above a value of 17 it is 13.6 units
of `2^-48`, and near the end 5/4 it is 730 units, because the logarithm and the series cancel there.
-/

namespace AsIfReal.E1
open Real Set

set_option maxRecDepth 10000

theorem E1_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : E1 y ≤ E1 x := by
  rcases eq_or_lt_of_le h with e | l
  · rw [e]
  · exact (anti (show x ∈ Ioi (0:ℝ) from hx) (show y ∈ Ioi (0:ℝ) from hx.trans l) l).le

theorem c0_bounds : -0.577217 ≤ c0 ∧ c0 ≤ -0.577215 := by
  have c := abs_le.mp const_near
  constructor <;> norm_num at c ⊢ <;> linarith

/-- `E_1` at a power of 2. -/
theorem at_power (k : ℕ) : E1 (1/2^k) ≤ -0.577215 + k*0.6931471809 + pt 17 (1/2^k) + 1/2^40 := by
  have p : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have le : (1:ℝ)/2^k ≤ 5/4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have s := abs_le.mp (series_near (x := 1/2^k) (by positivity) le)
  have l : log (1/2^k) = -(k*log 2) := by rw [one_div, log_inv, log_pow]
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have b : k*log 2 ≤ k*0.6931471809 := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) k0
  have n : (1.1:ℝ)/2^50 ≤ 1/2^40 := by norm_num
  have c := c0_bounds
  rw [l] at s
  linarith [s.2, c.2]

/-- A value above the one at `2^-k` belongs to an input below `2^-k`. -/
theorem below_power {x a : ℝ} (k : ℕ) (h : a*(1-1/2^20) ≤ E1 x)
    (n : -0.577215 + k*0.6931471809 + pt 17 (1/2^k) + 1/2^40 < a*(1-1/2^20)) : x ≤ 1/2^k := by
  by_contra c
  have := E1_mono (by positivity) (not_le.mp c).le
  linarith [at_power k]

/-- The logarithm is bounded by the value. -/
theorem log_value {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : |log x| ≤ E1 x + 0.57722 := by
  have s := abs_le.mp (series_near hx (h.trans (by norm_num)))
  have c := c0_bounds
  have p := (pt_range hx.le (h.trans (by norm_num)) 17).1.1
  rw [abs_of_nonpos (log_nonpos hx.le h)]
  have n : (1.1:ℝ)/2^50 ≤ 0.000001 := by norm_num
  linarith [s.1, c.1]

/-- The ranges of values with their tolerances in units of `2^-52`. -/
def zones : List (ℚ × ℕ) := [(9/64, 11680), (1/4, 6360), (9/16, 1512), (17/16, 660), (2, 386), (4, 273), (8, 242),
  (16, 229), (32, 222), (64, 219)]

theorem one_zone {x e a T s : ℝ} {k : ℕ} (hx : 0 < x) (k1 : 1 ≤ k) (lo : a*(1-1/2^20) ≤ E1 x)
    (n : -0.577215 + k*0.6931471809 + pt 17 (1/2^k) + 1/2^40 < a*(1-1/2^20))
    (h : x ≤ 1/2 → e ≤ (13.4*|log x| + 5.3 + 65*x)/2^48) (hs : 13.04 + 65*(1/2^k) ≤ s*(a*(1-1/2^20))) (s0 : 0 ≤ s)
    (hT : (13.4 + s)*16 ≤ T) : e ≤ T/2^52*E1 x := by
  have small := below_power k lo n
  have half : x ≤ 1/2 := small.trans (by
    have : (2:ℝ)^1 ≤ 2^k := pow_le_pow_right₀ (by norm_num) k1
    rw [pow_one] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have l := log_value hx (by linarith)
  have p : 0 < E1 x := pos hx
  have b := mul_le_mul_of_nonneg_left lo s0
  have c := mul_le_mul_of_nonneg_right hT p.le
  refine (h half).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have m : (13.4*|log x| + 5.3 + 65*x)*16 ≤ T*E1 x := by linarith
  calc _ = (13.4*|log x| + 5.3 + 65*x)*16*2^48 := by ring
    _ ≤ _ := by gcongr

theorem log_quarter : |log (5/4 : ℝ)| ≤ 1/4 := by
  rw [abs_of_nonneg (log_nonneg (by norm_num))]
  have := log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)
  linarith

/-- **The error of the branch below 5/4 for each range of values.** -/
theorem le_zone {x e : ℝ} (hx : 0 < x) (x1 : x ≤ 5/4) (h1 : e ≤ (22.5*|log x| + 15.6 + 65*x)/2^48)
    (h2 : x ≤ 1/2 → e ≤ (13.4*|log x| + 5.3 + 65*x)/2^48) {z : ℚ × ℕ} (hz : z ∈ zones)
    (lo : (z.1:ℝ)*(1-1/2^20) ≤ E1 x) : e ≤ z.2/2^52*E1 x := by
  have p : 0 < E1 x := pos hx
  -- The two ranges that contain inputs above 1/2.
  have wide {T : ℝ} (h : 22.5*|log x| + 15.6 + 65*x ≤ T/16*E1 x) : e ≤ T/2^52*E1 x := by
    refine h1.trans ?_
    calc _ ≤ T/16*E1 x/2^48 := by gcongr
      _ = _ := by ring
  simp only [zones, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at lo ⊢
  · apply wide
    rcases le_total x 1 with c | c
    · have l := log_value hx c
      have m := E1_mono hx c
      have one : 0.219 ≤ E1 1 := by
        have s := abs_le.mp (series_near (x := 1) (by norm_num) (by norm_num))
        have c := c0_bounds
        have q : pt 17 1 = 31243998155992054970143/39221709606134415360000 := by simp only [pt, tm]; norm_num
        rw [log_one, q] at s
        norm_num at s c ⊢; linarith [s.1, c.1]
      linarith
    · have l : |log x| ≤ 1/4 := by
        rw [abs_of_nonneg (log_nonneg c)]
        have := log_le_sub_one_of_pos hx
        linarith
      norm_num at lo ⊢; linarith
  · apply wide
    have c : x ≤ 1 := by
      have := below_power (x := x) (a := 1/4) 0 (by linarith) (by simp only [pt, tm]; norm_num)
      simpa using this
    have l := log_value hx c
    norm_num at lo ⊢; linarith
  · exact one_zone (s := 81.1) (k := 1) (a := 9/16) hx le_rfl lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  · exact one_zone (s := 27.7) (k := 2) (a := 17/16) hx (by norm_num) lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  · exact one_zone (s := 10.7) (k := 3) (a := 2) hx (by norm_num) lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  · exact one_zone (s := 3.6) (k := 6) (a := 4) hx (by norm_num) lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  · exact one_zone (s := 1.7) (k := 10) (a := 8) hx (by norm_num) lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  · exact one_zone (s := 0.9) (k := 10) (a := 16) hx (by norm_num) lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  · exact one_zone (s := 0.45) (k := 10) (a := 32) hx (by norm_num) lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)
  · exact one_zone (s := 0.25) (k := 10) (a := 64) hx (by norm_num) lo (by simp only [pt, tm]; norm_num) h2 (by norm_num) (by norm_num) (by norm_num)

end AsIfReal.E1
