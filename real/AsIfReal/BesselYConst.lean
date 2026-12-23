import AsIfReal.Stirling
import AsIfReal.TrigPi
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! `ln 2`, Euler's constant and `2/π` to more than 128 bits. -/

namespace AsIfReal.BesselY
open Real Filter Topology Set

set_option maxRecDepth 100000
set_option exponentiation.threshold 6000

/-- `ln 2` in units of `2^-140`. -/
def ln2N : ℕ := 966106166171702452789019208761976768099343
/-- Euler's constant in units of `2^-140`. -/
def eulerN : ℕ := 804521216723095004591472353849402918791709
/-- `2/π` in units of `2^-140`. -/
def ratioN : ℕ := 887318458244749869440223047438835285495222

theorem ln2_fine : |log 2 - (ln2N:ℝ)/2^140| ≤ 1/2^140 := by
  have h := abs_log_sub_add_sum_range_le (show |(1/2:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 150
  have half : log (1 - 1/2) = -log 2 := by
    rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, log_inv]
  have sum : |(∑ i ∈ Finset.range 150, (1/2:ℚ)^(i+1)/(i+1)) - (ln2N : ℚ)/2^140| ≤ 1/2/2^140 := by decide +kernel
  have sum : |(∑ i ∈ Finset.range 150, (1/2:ℝ)^(i+1)/(i+1)) - (ln2N:ℝ)/2^140| ≤ 1/2/2^140 := by
    have := (Rat.cast_le (K := ℝ)).mpr sum
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at this
    exact this
  rw [half, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)] at h
  have e : ((1:ℝ)/2)^(150+1)/(1-1/2) ≤ 1/2/2^140 := by norm_num
  generalize ∑ i ∈ Finset.range 150, (1/2:ℝ)^(i+1)/(i+1) = s at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, sum.1, sum.2]

theorem ratio_fine : |2/π - (ratioN:ℝ)/2^140| ≤ 1/2^138 := by
  have a := Trig.pi_near
  have h1 : |(2:ℝ)*2^140 - (ratioN:ℝ)*(Trig.piT:ℝ)| ≤ 4 := by
    have : |(2:ℚ)*2^140 - (ratioN:ℚ)*Trig.piT| ≤ 4 := by decide +kernel
    exact_mod_cast this
  have T1 : (ratioN:ℝ) ≤ 2^140 := by exact_mod_cast (show ratioN ≤ 2^140 by decide +kernel)
  have T0 : (0:ℝ) ≤ ratioN := Nat.cast_nonneg _
  generalize (ratioN:ℝ) = T at *
  have h2 : |T*((Trig.piT:ℝ) - π)| ≤ 2^140*(1/2^320) := by
    rw [abs_mul, abs_of_nonneg T0, abs_sub_comm]; gcongr
  have t := abs_add_le ((2:ℝ)*2^140 - T*(Trig.piT:ℝ)) (T*((Trig.piT:ℝ) - π))
  rw [show (2:ℝ)*2^140 - T*(Trig.piT:ℝ) + T*((Trig.piT:ℝ) - π) = 2*2^140 - T*π by ring] at t
  have p3 := Real.pi_gt_three
  rw [show 2/π - T/2^140 = (2*2^140 - T*π)/(π*2^140) by field_simp, abs_div, abs_of_pos (by positivity : 0 < π*2^140),
    div_le_iff₀ (by positivity)]
  calc _ ≤ (4:ℝ) + 1 := by norm_num at *; linarith
    _ ≤ 1/2^138*(3*2^140) := by norm_num
    _ ≤ _ := by gcongr

/-! ### The Stirling series of the digamma function -/

/-- The Stirling series without the logarithm, in `w = 1/x`. -/
noncomputable def low (w : ℝ) : ℝ := w/2 + w^2/12 - w^4/120 + w^6/252 - w^8/240 + w^10/132 - 691*w^12/32760 + w^14/12

noncomputable def gap (x : ℝ) : ℝ := digamma x - (log x - low (1/x))

theorem gap_deriv {x : ℝ} (h : 0 < x) : HasDerivAt gap (trigamma x - Stirling.tail (1/x)) x := by
  have d1 := Stirling.digamma_deriv h
  rw [← Stirling.trigamma_sum h] at d1
  have di : HasDerivAt (fun x : ℝ => 1/x) (-1/x^2) x := by
    have := hasDerivAt_inv h.ne'
    simp only [one_div]; exact this.congr_deriv (by ring)
  have p (n : ℕ) := di.pow n
  have d2 : HasDerivAt (fun x : ℝ => low (1/x)) ((-1/x^2)/2 + ((2:ℕ)*(1/x)^(2-1)*(-1/x^2))/12 - ((4:ℕ)*(1/x)^(4-1)*(-1/x^2))/120 +
      ((6:ℕ)*(1/x)^(6-1)*(-1/x^2))/252 - ((8:ℕ)*(1/x)^(8-1)*(-1/x^2))/240 + ((10:ℕ)*(1/x)^(10-1)*(-1/x^2))/132 -
      (691*((12:ℕ)*(1/x)^(12-1)*(-1/x^2)))/32760 + ((14:ℕ)*(1/x)^(14-1)*(-1/x^2))/12) x :=
    (((((((di.div_const 2).add ((p 2).div_const 12)).sub ((p 4).div_const 120)).add ((p 6).div_const 252)).sub
      ((p 8).div_const 240)).add ((p 10).div_const 132)).sub (((p 12).const_mul 691).div_const 32760)).add ((p 14).div_const 12)
  refine (d1.sub ((hasDerivAt_log h.ne').sub d2)).congr_deriv ?_
  unfold Stirling.tail
  push_cast
  field_simp
  ring

theorem gap_lim : Tendsto gap atTop (𝓝 0) := by
  have small : Tendsto (fun x : ℝ => 4*(1/x)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by simpa only [one_div] using tendsto_inv_atTop_zero
    simpa using this.const_mul 4
  refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun x hx => ?_) small
  have x0 : 0 < x := by linarith
  obtain ⟨a, b⟩ := Stirling.digamma_bounds x0
  have w0 : 0 ≤ 1/x := by positivity
  have w1 : 1/x ≤ 1 := by rw [div_le_one x0]; exact hx
  unfold gap low
  generalize 1/x = w at *
  have p (n : ℕ) (hn : n ≠ 0) : w^n ≤ w := pow_le_of_le_one w0 w1 hn
  have q (n : ℕ) : 0 ≤ w^n := pow_nonneg w0 n
  have p2 := p 2 (by norm_num)
  have p4 := p 4 (by norm_num)
  have p6 := p 6 (by norm_num)
  have p8 := p 8 (by norm_num)
  have p10 := p 10 (by norm_num)
  have p12 := p 12 (by norm_num)
  have p14 := p 14 (by norm_num)
  have q2 := q 2
  have q4 := q 4
  have q6 := q 6
  have q8 := q 8
  have q10 := q 10
  have q12 := q 12
  have q14 := q 14
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem gap_near {x : ℝ} (hx : 1 ≤ x) : |gap x| ≤ 1/2*(1/x)^16 := by
  have x0 : 0 < x := by linarith
  have pw {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y : ℝ => 1/2*(1/y)^16) (-8*(1/y)^17) y := by
    have di : HasDerivAt (fun y : ℝ => 1/y) (-1/y^2) y := by
      have := hasDerivAt_inv hy.ne'
      simp only [one_div]; exact this.congr_deriv (by ring)
    refine ((di.pow 16).const_mul (1/2)).congr_deriv ?_
    push_cast; field_simp; norm_num
  have near {y : ℝ} (hy : 0 < y) : |trigamma y - Stirling.tail (1/y)| ≤ 8*(1/y)^17 := by
    refine (Stirling.trigamma_near hy).trans ?_
    gcongr; norm_num
  have lim0 : Tendsto (fun y : ℝ => 1/2*(1/y)^16) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by simpa only [one_div] using tendsto_inv_atTop_zero
    have t := (this.pow 16).const_mul (1/2)
    rwa [zero_pow (by norm_num), mul_zero] at t
  have up : MonotoneOn (fun y => gap y - 1/2*(1/y)^16) (Ici 1) := by
    have d {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y => gap y - 1/2*(1/y)^16) (trigamma y - Stirling.tail (1/y) - -8*(1/y)^17) y :=
      (gap_deriv hy).sub (pw hy)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun y hy => (d (lt_of_lt_of_le one_pos hy)).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Ici] at hy <;> have y0 : 0 < y := lt_trans one_pos hy
    · exact (d y0).differentiableAt.differentiableWithinAt
    · rw [(d y0).deriv]
      have := (abs_le.mp (near y0)).1
      linarith
  have down : AntitoneOn (fun y => gap y + 1/2*(1/y)^16) (Ici 1) := by
    have d {y : ℝ} (hy : 0 < y) : HasDerivAt (fun y => gap y + 1/2*(1/y)^16) (trigamma y - Stirling.tail (1/y) + -8*(1/y)^17) y :=
      (gap_deriv hy).add (pw hy)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun y hy => (d (lt_of_lt_of_le one_pos hy)).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_) <;> rw [interior_Ici] at hy <;> have y0 : 0 < y := lt_trans one_pos hy
    · exact (d y0).differentiableAt.differentiableWithinAt
    · rw [(d y0).deriv]
      have := (abs_le.mp (near y0)).2
      linarith
  have a : gap x - 1/2*(1/x)^16 ≤ 0 := by
    have l := gap_lim.sub lim0
    rw [_root_.sub_zero] at l
    refine ge_of_tendsto l ((eventually_ge_atTop x).mono fun y hy => ?_)
    exact up (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy
  have b : 0 ≤ gap x + 1/2*(1/x)^16 := by
    have l := gap_lim.add lim0
    rw [_root_.add_zero] at l
    refine le_of_tendsto l ((eventually_ge_atTop x).mono fun y hy => ?_)
    exact down (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy
  rw [abs_le]; constructor <;> linarith

/-! ### Euler's constant -/

theorem euler_digamma : eulerMascheroniConstant = -digamma 1 := by
  rw [eulerMascheroniConstant_eq_neg_deriv]
  unfold digamma
  rw [logDeriv_apply, Gamma_one, div_one]

/-- The harmonic sum and the Stirling series at 512. -/
theorem euler_sum : |(∑ k ∈ Finset.range 511, 1/(1+(k:ℚ))) - 9*((ln2N:ℚ)/2^140) + ((1/512)/2 + (1/512)^2/12 - (1/512)^4/120 +
    (1/512)^6/252 - (1/512)^8/240 + (1/512)^10/132 - 691*(1/512)^12/32760 + (1/512)^14/12) - (eulerN:ℚ)/2^140| ≤ 3/2^140 := by
  decide +kernel

theorem euler_near : |eulerMascheroniConstant - (eulerN:ℝ)/2^140| ≤ 1/2^136 := by
  have s := Stirling.digamma_add_nat (x := 1) one_pos 511
  have g := gap_near (x := 512) (by norm_num)
  have c := (Rat.cast_le (K := ℝ)).mpr euler_sum
  push_cast at c
  have l : log 512 = 9*log 2 := by rw [show (512:ℝ) = 2^9 by norm_num, log_pow]; norm_num
  have l2 := ln2_fine
  rw [euler_digamma]
  rw [show (1:ℝ) + (511:ℕ) = 512 by norm_num] at s
  unfold gap low at g
  rw [s, l] at g
  generalize ∑ k ∈ Finset.range 511, 1/(1+(k:ℝ)) = S at *
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith

end AsIfReal.BesselY
