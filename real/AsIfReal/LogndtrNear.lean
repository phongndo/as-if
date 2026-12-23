import AsIfReal.Logerfc
import AsIfReal.Gelu1
import AsIf.MathCore.LogndtrJob
import AsIf.MathCore.LogndtrRuns

/-! The pieces of `as_if_logndtrf_cr` below 2.2 and the correction of `erf` and `erfcx` for the low word of `a/√2`. -/

set_option autoImplicit false

namespace AsIfReal.Logndtr
open AsIf AsIf.Logndtr AsIf.MathCore AsIf.EFT.Lane Real Softsign AsIfReal.Erf
open AsIf.Grid hiding root
open AsIf.Ncdf (arg)
open AsIf.Erfcx (negPair)
open AsIf.Logerfc (erfPair ratioPair onePair word ln2Pair Job fallAt lossAt farAt backOf)
open AsIfReal.Normcdf (root root_near root_pos root_two tail_half tail_pos tail_anti normcdf_side side two_pos' two_sq two_low two_high arg_near inv2_near)
open AsIfReal.Erf (tailAt)
open AsIfReal.Logerfc (erfcx_between factor_sharp rel_of log_floor low_code high_low log_low_real valid_of erf_in erfIn withSign with_sign real_sign
  code_low code_high nearest_beside no_mid fused_code ln2_rel rel_abs log1p_small slopeGap)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### More about `erfcx` -/

section Curve
open Filter Topology Set

/-- A sharper upper bound of `erfcx`. -/
theorem erfcx_cap {x : ℝ} (hx : 0 < x) : erfcx x ≤ 2/√π*((x^2+1)/(2*x^3+3*x)) := by
  have s : 0 < √π := sqrt_pos.mpr pi_pos
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => erfc t - 2/√π*(exp (-t^2)*((t^2+1)/(2*t^3+3*t))))
      (2/√π*exp (-t^2)*(3/(2*t^3+3*t)^2)) t := by
    have D : 2*t^3+3*t ≠ 0 := by positivity
    have n : HasDerivAt (fun t : ℝ => t^2+1) (2*t) t := by
      refine ((hasDerivAt_pow 2 t).add_const 1).congr_deriv ?_
      rw [show 2-1 = 1 from rfl, pow_one]; push_cast; ring
    have p : HasDerivAt (fun t : ℝ => 2*t^3+3*t) (6*t^2+3) t := by
      refine (((hasDerivAt_pow 3 t).const_mul 2).add ((hasDerivAt_id t).const_mul 3)).congr_deriv ?_
      rw [show 3-1 = 2 from rfl]; push_cast; ring
    have q : HasDerivAt (fun t : ℝ => (t^2+1)/(2*t^3+3*t)) ((2*t*(2*t^3+3*t) - (t^2+1)*(6*t^2+3))/(2*t^3+3*t)^2) t := n.div p D
    refine ((hasDerivAt_erfc t).sub (((hasDerivAt_gauss t).mul q).const_mul (2/√π))).congr_deriv ?_
    field_simp
    ring
  have up : MonotoneOn (fun t => erfc t - 2/√π*(exp (-t^2)*((t^2+1)/(2*t^3+3*t)))) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x)
      (fun t ht => (d t (lt_of_lt_of_le hx ht)).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (d t (hx.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(d t (hx.trans ht)).deriv]; positivity
  have lim : Tendsto (fun t => erfc t - 2/√π*(exp (-t^2)*((t^2+1)/(2*t^3+3*t)))) atTop (𝓝 0) := by
    have g : Tendsto (fun t : ℝ => exp (-t^2)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have i : Tendsto (fun t : ℝ => exp (-t^2)*((t^2+1)/(2*t^3+3*t))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ g
      filter_upwards [eventually_ge_atTop 1] with t t1
      have t0 : 0 < t := by linarith
      have b : (t^2+1)/(2*t^3+3*t) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [pow_pos t0 3, mul_nonneg t0.le (sub_nonneg.mpr t1), pow_two_nonneg (t-1)]
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (exp_pos _).le b
    simpa using erfc_tendsto.sub (i.const_mul (2/√π))
  have low : erfc x - 2/√π*(exp (-x^2)*((x^2+1)/(2*x^3+3*x))) ≤ 0 := ge_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop x] with t ht
    exact up (mem_Ici.mpr le_rfl) ht ht)
  have m := mul_le_mul_of_nonneg_left (sub_nonpos.mp low) (exp_pos (x^2)).le
  have one : exp (x^2)*exp (-x^2) = 1 := by rw [← exp_add]; simp
  calc erfcx x = exp (x^2)*erfc x := rfl
    _ ≤ _ := m
    _ = 2/√π*((x^2+1)/(2*x^3+3*x)) := by linear_combination (2/√π*((x^2+1)/(2*x^3+3*x)))*one

/-- The derivative of `erfcx`. -/
noncomputable def slope (x : ℝ) : ℝ := 2*x*erfcx x - 2/√π

theorem slope_deriv (x : ℝ) : HasDerivAt slope (2*erfcx x + 2*x*slope x) x := by
  refine ((((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_erfcx x)).sub_const (2/√π)).congr_deriv ?_
  simp only [id, slope]; ring

/-- The derivative is small against `erfcx`. -/
theorem slope_size {x : ℝ} (hx : 0 < x) : slope x ≤ 0 ∧ -(2/√π/(2*x^2+1)) ≤ slope x := by
  have h := AsIfReal.Erf.erfcx_le_inv hx
  have l := AsIfReal.Erf.erfcx_ge hx
  have s : 0 < √π := sqrt_pos.mpr pi_pos
  unfold slope
  constructor
  · have : 2*x*erfcx x ≤ 2*x*(1/(√π*x)) := by gcongr
    have e : 2*x*(1/(√π*x)) = 2/√π := by field_simp
    linarith
  · have : 2*x*(2/√π*(x/(2*x^2+1))) ≤ 2*x*erfcx x := by gcongr
    have e : 2*x*(2/√π*(x/(2*x^2+1))) = 2/√π - 2/√π/(2*x^2+1) := by field_simp; ring
    linarith

theorem bend {x : ℝ} (hx : 0 < x) : |2*erfcx x + 2*x*slope x| ≤ 2*(2/√π)/(2*x^3+3*x) := by
  have h := erfcx_cap hx
  have l := AsIfReal.Erf.erfcx_ge hx
  have f := factor_pos
  unfold slope
  rw [show 2*erfcx x + 2*x*(2*x*erfcx x - 2/√π) = (2+4*x^2)*erfcx x - 2*x*(2/√π) by ring, abs_le]
  constructor
  · have m : (2+4*x^2)*(2/√π*(x/(2*x^2+1))) ≤ (2+4*x^2)*erfcx x := by gcongr
    have e : (2+4*x^2)*(2/√π*(x/(2*x^2+1))) = 2*x*(2/√π) := by field_simp; ring
    have : 0 ≤ 2*(2/√π)/(2*x^3+3*x) := by positivity
    linarith
  · have m : (2+4*x^2)*erfcx x ≤ (2+4*x^2)*(2/√π*((x^2+1)/(2*x^3+3*x))) := by gcongr
    have e : (2+4*x^2)*(2/√π*((x^2+1)/(2*x^3+3*x))) = 2*x*(2/√π) + 2*(2/√π)/(2*x^3+3*x) := by field_simp; ring
    linarith

/-- `erfcx` near `h`, to first order. -/
theorem step_near {h l : ℝ} (h0 : 0 < h) (hl : |l| ≤ 1/2^24*h) :
    |erfcx (h+l) - (erfcx h + slope h*l)| ≤ 2.003/2^48*erfcx h := by
  have f := factor_pos
  obtain ⟨B, hB⟩ : ∃ B, B = 1.0001*(2*(2/√π)/(2*h^3+3*h)) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have low {x : ℝ} (hx : x ∈ Icc (h-|l|) (h+|l|)) : (1-1/2^24)*h ≤ x := by linarith [hx.1]
  have near {x : ℝ} (hx : x ∈ Icc (h-|l|) (h+|l|)) : |x - h| ≤ |l| := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have mh : h ∈ Icc (h-|l|) (h+|l|) := by constructor <;> linarith [abs_nonneg l]
  have ml : h+l ∈ Icc (h-|l|) (h+|l|) := by constructor <;> linarith [neg_abs_le l, le_abs_self l]
  have second {x : ℝ} (hx : x ∈ Icc (h-|l|) (h+|l|)) : ‖2*erfcx x + 2*x*slope x‖ ≤ B := by
    have x1 := low hx
    have k : 0 < (1-1/2^24)*h := by positivity
    have x0 : 0 < x := lt_of_lt_of_le k x1
    rw [Real.norm_eq_abs]
    refine (bend x0).trans ?_
    have c : (2*h^3+3*h)/1.0001 ≤ 2*x^3+3*x := by
      have c3 : ((1-1/2^24)*h)^3 ≤ x^3 := pow_le_pow_left₀ k.le x1 3
      have e : ((1-1/2^24)*h)^3 = (1-1/2^24)^3*h^3 := by ring
      rw [e] at c3
      have h3 : 0 < h^3 := by positivity
      rw [div_le_iff₀ (by norm_num)]
      norm_num at c3 x1 ⊢; linarith
    rw [hB]
    calc 2*(2/√π)/(2*x^3+3*x) ≤ 2*(2/√π)/((2*h^3+3*h)/1.0001) := by gcongr
      _ = _ := by field_simp
  have first {x : ℝ} (hx : x ∈ Icc (h-|l|) (h+|l|)) : ‖slope x - slope h‖ ≤ B*|l| := by
    have m := (convex_Icc (h-|l|) (h+|l|)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := slope)
      (fun x _ => (slope_deriv x).hasDerivWithinAt) (fun x hx => second hx) mh hx
    refine m.trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (near hx) B0
  have m := (convex_Icc (h-|l|) (h+|l|)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => erfcx x - slope h*x)
    (f' := fun x => slope x - slope h) (fun x _ => (((hasDerivAt_erfcx x).sub ((hasDerivAt_id x).const_mul (slope h))).congr_deriv (by
      simp only [slope]; ring)).hasDerivWithinAt) (fun x hx => first hx) mh ml
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show erfcx (h+l) - slope h*(h+l) - (erfcx h - slope h*h) =
    erfcx (h+l) - (erfcx h + slope h*l) by ring, show h+l-h = l by ring] at m
  refine m.trans ?_
  have w := AsIfReal.Erf.erfcx_ge h0
  have l2 : |l| * |l| ≤ (1/2^24*h)*(1/2^24*h) := mul_le_mul hl hl (abs_nonneg _) (by positivity)
  calc B*|l| * |l| = B*(|l| * |l|) := by ring
    _ ≤ B*((1/2^24*h)*(1/2^24*h)) := by gcongr
    _ = 1/2^48*(2.0002*(2/√π)*(h^2/(2*h^3+3*h))) := by rw [hB]; field_simp; norm_num
    _ ≤ 1/2^48*(2.003*(2/√π*(h/(2*h^2+1)))) := by
        have : 2.0002*(h^2/(2*h^3+3*h)) ≤ 2.003*(h/(2*h^2+1)) := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : 0 < h^2 := by positivity
          have h4 : 0 < h^4 := by positivity
          have e1 : 2.0002*h^2*(2*h^2+1) = 4.0004*h^4 + 2.0002*h^2 := by ring
          have e2 : 2.003*h*(2*h^3+3*h) = 4.006*h^4 + 6.009*h^2 := by ring
          rw [e1, e2]; linarith
        have := mul_le_mul_of_nonneg_left this f.le
        have e1 : 2.0002*(2/√π)*(h^2/(2*h^3+3*h)) = 2/√π*(2.0002*(h^2/(2*h^3+3*h))) := by ring
        have e2 : 2.003*(2/√π*(h/(2*h^2+1))) = 2/√π*(2.003*(h/(2*h^2+1))) := by ring
        rw [e1, e2]; gcongr
    _ ≤ 1/2^48*(2.003*erfcx h) := by gcongr
    _ = _ := by ring

end Curve

/-! ### Words -/

section Words
variable {a w : W}

theorem twice_left (fa : finite a) (small : a.toNat % 2^31 < 0x7e800000) :
    finite (fmul 0x40000000#32 a) ∧ real (fmul 0x40000000#32 a) = 2*real a := by
  have c := (val_code a).1
  have two : finite 0x40000000#32 := by unfold finite; decide
  obtain ⟨f, v⟩ : finite (fmul 0x40000000#32 a) ∧ val (fmul 0x40000000#32 a) = 2*val a := by
    generalize a.toNat % 2^31 = n at *
    have go {m e : ℕ} (h : value F.n n = m*2^e) (hm : m ≤ 2^24) (he : e + 1 ≤ 252) :
        finite (fmul 0x40000000#32 a) ∧ val (fmul 0x40000000#32 a) = 2*val a :=
      mul_exact two fa (y := 2*val a) (by rw [show val 0x40000000#32 = 2^150 by decide +kernel]; ring)
        (fits_of m (e+1) (by rw [Int.natAbs_mul, c, h, Nat.pow_succ 2 e, ← Nat.mul_assoc m]; exact Nat.mul_comm 2 _) hm he)
    by_cases h : n < 2^23
    · exact go (m := n) (e := 0) (by rw [value_low (by omega), Nat.pow_zero, Nat.mul_one]) (by omega) (by omega)
    · exact go (value_fields (by omega)) (by omega) (by omega)
  refine ⟨f, ?_⟩
  unfold real; rw [v]; push_cast; ring

theorem code_top {n : ℕ} {C : ℕ} (hC : value F.n C = 2^n) (h : |real a| < 2^n/2^149) : a.toNat % 2^31 < C := by
  by_contra c
  have le : (value F.n C : ℝ) ≤ value F.n (a.toNat % 2^31) := by exact_mod_cast value_le.mpr (not_lt.mp c)
  rw [← (val_code a).1, hC] at le
  unfold real at h
  rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_lt_div_iff_of_pos_right (by positivity)] at h
  push_cast at le; linarith

theorem slope_word : finite 0x3f906eba#32 ∧ |real 0x3f906eba#32 - 2/√π| ≤ 1.017/2^24 := by
  have v : real 0x3f906eba#32 = 9465530/2^23 := by
    unfold real; rw [show val 0x3f906eba#32 = 9465530*2^126 by decide +kernel]; push_cast; norm_num
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  have s0 := sqrt_pos.mpr pi_pos
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  have h1 : √π ≤ 2/(9465530/2^23 + 1.0162/2^24) := by
    refine sqrt_le_iff.mpr ⟨by positivity, p2.le.trans ?_⟩; norm_num
  have h2 : 2/(9465530/2^23 + 1.017/2^24) ≤ √π := by
    refine le_sqrt_of_sq_le (le_trans ?_ p1.le); norm_num
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  have a1 : 9465530/2^23 + 1.0162/2^24 ≤ 2/√π := by rw [le_div_iff₀ s0]; linarith
  have a2 : 2/√π ≤ 9465530/2^23 + 1.017/2^24 := by rw [div_le_iff₀ s0]; linarith
  rw [v, abs_le]; constructor <;> norm_num at a1 a2 ⊢ <;> linarith

theorem half_word : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 := by
  refine ⟨by unfold finite; decide +kernel, ?_⟩
  unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; push_cast; norm_num

/-- The square, without the condition on its size: the error of a product fits below the last place. -/
theorem product_small {a b : W} (ha : finite a) (hb : finite b) (hp : finite (fmul a b)) :
    2^24*(val (asif_df_2prod a b).lo).natAbs ≤ (val (asif_df_2prod a b).hi).natAbs := by
  have r := product_result ha hb hp
  have bd := r.product.bound
  have mg := r.product.mag
  have me := r.residual.mag
  have fi := r.product.fin
  change Grid.round F (EFT.Product.scale F) (val a * val b).natAbs < 0x7f800000 at fi
  change 2^24*(val (prodError a b)).natAbs ≤ (val (fmul a b)).natAbs
  change value F.n (Grid.round F (EFT.Product.scale F) (val a * val b).natAbs) = (val (fmul a b)).natAbs at mg
  generalize Grid.round F (EFT.Product.scale F) (val a * val b).natAbs = i at bd mg fi
  change 2 * (val a * val b - ((2^149 : ℕ) : ℤ) * val (fmul a b)).natAbs ≤ 2^149 * spacing F.n i at bd
  change value F.n (Grid.round F (2^149) (val a * val b - ((2^149 : ℕ) : ℤ) * val (fmul a b)).natAbs) = (val (prodError a b)).natAbs at me
  generalize (val a * val b - ((2^149 : ℕ) : ℤ) * val (fmul a b)).natAbs = R at bd me
  rw [← me, ← mg]
  have half {i' : ℕ} (hi : i' < F.inf) (h : R ≤ 2^149*value F.n i') : value F.n (Grid.round F (2^149) R) ≤ value F.n i' := by
    have m := round_mono F (d := 2^149) (e := 2^149) (a := R) (b := 2^149*value F.n i') (by positivity) (by positivity)
      (Nat.mul_le_mul_left _ h)
    rw [round_exact F (by positivity) (le_of_lt hi)] at m
    exact value_le.mpr m
  rcases Real32.spacing_le i with h | h
  · rw [h, Nat.mul_one] at bd
    have m := round_mono F (d := 2^149) (e := 2^149) (a := R) (b := 2^148) (by positivity) (by positivity)
      (Nat.mul_le_mul_left _ (by omega))
    rw [show Grid.round F (2^149) (2^148) = 0 by decide +kernel, Nat.le_zero] at m
    rw [m, show value F.n 0 = 0 by decide +kernel]; omega
  · by_cases one : spacing F.n i = 1
    · rw [one, Nat.mul_one] at bd
      have m := round_mono F (d := 2^149) (e := 2^149) (a := R) (b := 2^148) (by positivity) (by positivity)
        (Nat.mul_le_mul_left _ (by omega))
      rw [show Grid.round F (2^149) (2^148) = 0 by decide +kernel, Nat.le_zero] at m
      rw [m, show value F.n 0 = 0 by decide +kernel]; omega
    · obtain ⟨j, hj, top⟩ : ∃ j, spacing F.n i = 2*2^j ∧ j ≤ 252 := by
        have e : spacing F.n i = 2^(i/2^23-1) := rfl
        have z : i/2^23-1 ≠ 0 := fun z => one (by rw [e, z]; rfl)
        exact ⟨i/2^23-2, by rw [e, show i/2^23-1 = i/2^23-2+1 by omega, Nat.pow_succ 2 (i/2^23-2), Nat.mul_comm], by omega⟩
      obtain ⟨i', hi, vi⟩ := fits_of (x := (2^j : ℤ)) 1 j (by simp [Int.natAbs_pow]) (by norm_num) top
      have t := half hi (by
        rw [vi, show ((2^j : ℤ)).natAbs = 2^j by simp [Int.natAbs_pow]]
        rw [hj] at bd
        have : 2*R ≤ 2*(2^149*2^j) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^149), Nat.mul_assoc]; exact bd
        omega)
      rw [vi, show ((2^j : ℤ)).natAbs = 2^j by simp [Int.natAbs_pow]] at t
      rw [hj] at h
      omega

/-- The error of a rounded number away from the ends of the format. -/
theorem nearest_error {v : ℝ} {y : W} (N : Nearest v y) (lo : 1/2^100 ≤ v) (hi : v ≤ 2^100) :
    finite y ∧ |real y - v| ≤ 1/2^22*v := by
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) lo
  have c1 : 2^23 < y.toNat := by
    refine (N.2 (2^23) (by norm_num)).mpr (.inl (lt_of_lt_of_le ?_ lo))
    unfold cut
    rw [show mid (2^23) = 2^24 + 1 by decide +kernel, div_lt_iff₀ (by positivity)]
    norm_num
  have c2 : y.toNat < 0x7f800000 := by
    by_contra n
    have c : (2:ℝ)^100 < cut 0x7f000000 := by
      unfold cut
      rw [show mid 0x7f000000 = 2^277+2^253 by decide +kernel, lt_div_iff₀ (by positivity)]
      norm_num
    rcases (N.2 0x7f000000 (by norm_num)).mp (by omega) with h | h
    · linarith
    · linarith [h.1]
  obtain ⟨c, hc⟩ : ∃ c, c = y.toNat := ⟨_, rfl⟩
  have ry : real y = (value F.n c : ℝ)/2^149 := by
    rw [hc, ← real_word (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have fy : finite y := by
    unfold finite; rw [F_sign, F_inf]; omega
  have below : cut (c-1) ≤ v := by
    rcases (N.2 (c-1) (by omega)).mp (by omega) with h | h
    exacts [h.le, h.1.le]
  have above : v ≤ cut c := by
    by_contra n
    exact absurd ((N.2 c (by omega)).mpr (.inl (not_le.mp n))) (by omega)
  -- The words around `c` in units of the last place.
  have words (i : ℕ) (h : 2^23 ≤ i) : ∃ m k : ℕ, 2^23 ≤ m ∧ value F.n i = m*2^k ∧ value F.n (i+1) = (m+1)*2^k := by
    refine ⟨i % 2^23 + 2^23, i/2^23 - 1, by omega, by rw [value_fields h, Nat.add_comm (2^23)], ?_⟩
    by_cases l : i % 2^23 = 2^23 - 1
    · rw [value_fields (by omega), show (i+1)/2^23 - 1 = i/2^23 - 1 + 1 by omega, show (i+1) % 2^23 = 0 by omega, l, pow_succ]; ring
    · rw [value_fields (by omega), show (i+1)/2^23 - 1 = i/2^23 - 1 by omega, show (i+1) % 2^23 = i % 2^23 + 1 by omega]; ring
  have half (i : ℕ) : cut i = ((value F.n i : ℝ)/2^149 + (value F.n (i+1) : ℝ)/2^149)/2 := by
    unfold cut mid; push_cast; ring
  have grow (i : ℕ) (h : 2^23 ≤ i) : (value F.n (i+1) : ℝ)/2^149 ≤ (1 + 1/2^23)*((value F.n i : ℝ)/2^149) ∧
      (value F.n i : ℝ)/2^149 ≤ (value F.n (i+1) : ℝ)/2^149 := by
    obtain ⟨m, k, m1, e1, e2⟩ := words i h
    have m1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
    rw [e1, e2]; push_cast
    constructor
    · rw [← mul_div_assoc, ← mul_assoc]
      gcongr
      linarith
    · gcongr; linarith
  obtain ⟨g1, g2⟩ := grow (c-1) (by omega)
  obtain ⟨g3, -⟩ := grow c (by omega)
  rw [half, show c-1+1 = c by omega] at below
  rw [show c-1+1 = c by omega] at g1 g2
  rw [half] at above
  refine ⟨fy, ?_⟩
  rw [ry, abs_le]
  generalize (value F.n c : ℝ)/2^149 = V at *
  generalize (value F.n (c-1) : ℝ)/2^149 = U at *
  constructor <;> linarith


end Words

/-! ### `erfcx` of `a/√2` -/

section Ratio
open Softplus (Rel)
variable {a : W}

/-- The two words of the argument. -/
theorem arg_parts (fa : finite a) (lo : 1/2^27 ≤ real a) (hi : real a ≤ 2^24) :
    finite (arg a).hi ∧ finite (arg a).lo ∧ |real (arg a).lo| ≤ 1/2^24*real (arg a).hi ∧
    |real (arg a).hi + real (arg a).lo - real a/√2| ≤ 217/100/2^48*(real a/√2) ∧
    (1-1.001/2^24)*(real a/√2) ≤ real (arg a).hi ∧ real (arg a).hi ≤ (1+1.001/2^24)*(real a/√2) := by
  obtain ⟨o, near⟩ := arg_near fa lo hi
  have s2 := two_pos'
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have Y0 : 0 < real a/√2 := by positivity
  generalize real a/√2 = Y at *
  have d : dv (arg a) = real (arg a).hi + real (arg a).lo := rfl
  have os := o.small
  have n := abs_le.mp near
  have h0 : 0 < real (arg a).hi := by
    by_contra c
    have c := not_lt.mp c
    have l := (abs_le.mp os).2
    rw [abs_of_nonpos c] at l
    norm_num at *; linarith [n.1]
  rw [abs_of_pos h0] at os
  have l := abs_le.mp os
  rw [d] at near n
  refine ⟨o.hi, o.lo, os, near, ?_, ?_⟩ <;> norm_num at * <;> linarith [n.1, n.2, l.1, l.2]

/-- The coefficient `t` of the low word `l` and its product `s`, over the reals. -/
theorem slip_math {h W r c q σ D t l s : ℝ} (h0 : 3/2 ≤ h) (W0 : 0 < W) (q1 : 1.128379 ≤ q) (q2 : q ≤ 1.12838) (hσ : σ = 2*h*W - q)
    (s1 : σ ≤ 0) (s2 : -D ≤ σ) (hD : D = q/(2*h^2+1)) (g : q*(h/(2*h^2+1)) ≤ W) (hr : |r - W| ≤ 1.001/2^24*W) (hc : |c - q| ≤ 1.017/2^24)
    (e2 : |t - (2*h*r + -c)| ≤ 8388609/2^47*|2*h*r + -c| + 1/2^149) (e3 : |s - t*l| ≤ 8388609/2^47*|t*l| + 1/2^149) (hl : |l| ≤ 1/2^24*h) :
    |s - σ*l| ≤ (1.903*(2*h^2+1) + 2.001)/2^48*W := by
  have hp : 0 < h := by linarith
  have N : 0 < 2*h^2+1 := by positivity
  have D0 : 0 < D := by rw [hD]; positivity
  have D1 : D ≤ 1 := by rw [hD, div_le_one N]; nlinarith
  have A1 : |(2*h*r + -c) - σ| ≤ 2.14651/2^24 := by
    have b1 : |2*h*(r-W)| ≤ 1.001/2^24*q := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*h)]
      calc 2*h*|r-W| ≤ 2*h*(1.001/2^24*W) := by gcongr
        _ = 1.001/2^24*(2*h*W) := by ring
        _ ≤ _ := by gcongr; linarith
    have t := abs_add_le (2*h*(r-W)) (-(c-q))
    rw [abs_neg, show 2*h*(r-W) + -(c-q) = (2*h*r + -c) - σ by rw [hσ]; ring] at t
    norm_num [-abs_mul, -abs_nonneg] at b1 hc t q2 ⊢; linarith
  have A2 : |σ| ≤ D := by rw [abs_of_nonpos s1]; linarith
  have A3 := abs_near A1
  have T1 : |t - σ| ≤ (2.1466 + 1.0001*D)/2^24 := by
    have k := abs_add_le (t - (2*h*r + -c)) ((2*h*r + -c) - σ)
    rw [sub_add_sub_cancel] at k
    generalize |2*h*r + -c| = B at *
    norm_num [-abs_nonneg] at A1 A2 A3 e2 k D1 ⊢; linarith
  have T2 : |t| ≤ 1.0001*D + 2.1467/2^24 := by
    have k := abs_near T1
    norm_num [-abs_nonneg] at k A2 D1 ⊢; linarith
  have L0 := abs_nonneg l
  have P1 : |t*l| ≤ (1.0001*D + 2.1467/2^24)*|l| := by rw [abs_mul]; gcongr
  have P2 : |(t-σ)*l| ≤ (2.1466 + 1.0001*D)/2^24*|l| := by rw [abs_mul]; gcongr
  have tot : |s - σ*l| ≤ (2.1467 + 2.0004*D)/2^24*|l| + 1/2^149 := by
    have k := abs_add_le (s - t*l) ((t-σ)*l)
    rw [show s - t*l + (t-σ)*l = s - σ*l by ring] at k
    have x1 : (1.0001*D + 2.1467/2^24)*|l| = 1.0001*(D*|l|) + 2.1467/2^24*|l| := by ring
    have x2 : (2.1466 + 1.0001*D)/2^24*|l| = 2.1466/2^24*|l| + 1.0001/2^24*(D*|l|) := by ring
    have x3 : (2.1467 + 2.0004*D)/2^24*|l| = 2.1467/2^24*|l| + 2.0004/2^24*(D*|l|) := by ring
    have x0 : 0 ≤ D*|l| := by positivity
    rw [x1] at P1; rw [x2] at P2; rw [x3]
    generalize D*|l| = k1 at *
    generalize |t*l| = k2 at *
    generalize |(t-σ)*l| = k3 at *
    clear x1 x2 x3 T1 T2 A1 A2 A3 e2 hr hc hl
    norm_num [-abs_nonneg] at *; linarith
  have Dh : D*h ≤ W := by rw [hD]; refine le_trans (le_of_eq ?_) g; ring
  have qh : 1.128379*h ≤ W*(2*h^2+1) := by
    have : q*h ≤ W*(2*h^2+1) := by
      have k := mul_le_mul_of_nonneg_right g N.le
      calc q*h = q*(h/(2*h^2+1))*(2*h^2+1) := by field_simp
        _ ≤ _ := k
    exact le_trans (by gcongr) this
  calc |s - σ*l| ≤ (2.1467 + 2.0004*D)/2^24*|l| + 1/2^149 := tot
    _ ≤ (2.1467 + 2.0004*D)/2^24*(1/2^24*h) + 1/2^149 := by gcongr
    _ = 2.1467/2^48*h + 2.0004/2^48*(D*h) + 1/2^149 := by ring
    _ ≤ (1.903*(W*(2*h^2+1)) + 2.001*W)/2^48 := by
        generalize W*(2*h^2+1) = u at *
        generalize D*h = v at *
        clear tot P1 P2 T1 T2 A1 A2 A3 e2 e3 hr hc hl g hσ hD
        norm_num at *; linarith
    _ = _ := by ring

theorem slip_near {δ : ℝ} (h0 : 3/2 ≤ real (arg a).hi) (h1 : real (arg a).hi ≤ 2^24) (fh : finite (arg a).hi) (fl : finite (arg a).lo)
    (R : Rel (ratioPair (arg a).hi) (erfcx (real (arg a).hi)) δ) (δ1 : δ ≤ 1000) (hl : |real (arg a).lo| ≤ 1/2^24*real (arg a).hi) :
    finite (slip a) ∧ |real (slip a) - slope (real (arg a).hi)*real (arg a).lo| ≤
      (1.903*(2*real (arg a).hi^2+1) + 2.001)/2^48*erfcx (real (arg a).hi) := by
  have hp : 0 < real (arg a).hi := by linarith
  have near := R.high_near (erfcx_pos _) δ1
  have fr := R.ok.hi
  obtain ⟨f2, e2⟩ := twice_left fh (lt_trans (code_top (n := 200) (C := 0x59000000) (by decide +kernel) (by
    rw [abs_of_pos hp]; exact lt_of_le_of_lt h1 (by norm_num))) (by norm_num))
  obtain ⟨fc, ec⟩ := slope_word
  obtain ⟨s1, s2⟩ := slope_size hp
  have g := AsIfReal.Erf.erfcx_ge hp
  have q1 := factor_sharp.1
  have q2 := factor_sharp.2
  have Wp := erfcx_pos (real (arg a).hi)
  have W1 := (erfcx_between h0).2.2
  unfold slip
  generalize fmul 0x40000000#32 (arg a).hi = t at *
  generalize (ratioPair (arg a).hi).hi = r at *
  generalize (arg a).lo = L at *
  generalize real (arg a).hi = h at *
  have rb : |real r| ≤ 1/2 := by have := abs_near near; rw [abs_of_pos Wp] at this; norm_num [-abs_nonneg] at *; linarith
  have cb : |real 0x3f906eba#32| ≤ 2 := by have := abs_near ec; rw [abs_of_pos factor_pos] at this; norm_num [-abs_nonneg] at *; linarith
  have pb : |2*h*real r| ≤ 2^25 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*h)]
    calc 2*h*|real r| ≤ 2*2^24*(1/2) := by gcongr
      _ ≤ _ := by norm_num
  have sb := abs_add_le (2*h*real r) (-real 0x3f906eba#32)
  rw [abs_neg] at sb
  obtain ⟨f3, e3⟩ := fma_real f2 fr (show finite (fneg 0x3f906eba#32) from finite_neg fc) (by rw [e2, real_neg]; norm_num [-abs_mul, -abs_nonneg] at *; linarith)
  rw [e2, real_neg] at e3
  generalize fmaf t r (fneg 0x3f906eba#32) = u at *
  have ub : |real u| ≤ 2^26 := by have := abs_near e3; norm_num [-abs_mul, -abs_nonneg] at *; linarith
  have lb : |real L| ≤ 1 := hl.trans (by norm_num at h1 ⊢; linarith)
  obtain ⟨f4, e4⟩ := mul_real f3 fl (by rw [abs_mul]; calc |real u| * |real L| ≤ 2^26*1 := by gcongr
                                                      _ ≤ _ := by norm_num)
  exact ⟨f4, slip_math h0 Wp q1 q2 rfl s1 s2 rfl g near ec e3 e4 hl⟩

/-- `erfcx` of the argument, with the correction for its low word. The error grows with the square of `a`. -/
theorem sum_rel (fa : finite a) (x0 : 2.2 ≤ real a) (x1 : real a ≤ 2^23) :
    Ok (ratioSum a) ∧ |dv (ratioSum a) - erfcx (real a/√2)| ≤ (38 + 1.92*real a^2)/2^48*erfcx (real a/√2) := by
  have s2 := two_pos'
  have ap : 0 < real a := by linarith
  obtain ⟨fh, fl, hl, near, y1, y2⟩ := arg_parts fa (le_trans (by norm_num) x0) (x1.trans (by norm_num))
  obtain ⟨Y, hY⟩ : ∃ Y, Y = real a/√2 := ⟨_, rfl⟩
  have Y2 : 2*Y^2 = real a^2 := by rw [hY, div_pow, two_sq]; ring
  have Y0 : 1.555 ≤ Y := by rw [hY, le_div_iff₀ s2]; have := two_high; norm_num at this x0 ⊢; linarith
  have Y1 : Y ≤ 2^23 := by rw [hY, div_le_iff₀ s2]; have := two_low; norm_num at this x1 ⊢; linarith
  rw [← hY] at near y1 y2 ⊢
  rw [← Y2]
  have h0 : 3/2 ≤ real (arg a).hi := by norm_num at y1 Y0 ⊢; linarith
  have h1 : real (arg a).hi ≤ 2^24 := by norm_num at y2 Y1 ⊢; linarith
  have R : Rel (ratioPair (arg a).hi) (erfcx (real (arg a).hi)) 26.5 := by
    by_cases c : real (arg a).hi < 10
    · exact AsIfReal.Logerfc.ratio_rel fh h0 c
    · exact (AsIfReal.Logerfc.ratio_far fh (not_lt.mp c) (by norm_num at h1 ⊢; linarith)).mono (by norm_num)
  obtain ⟨fs, es⟩ := slip_near h0 h1 fh fl R (by norm_num) hl
  have st := step_near (by linarith) hl
  have shift := AsIfReal.Normcdf.ratio_shift (by linarith) near
  obtain ⟨g1, g2⟩ := slope_size (show 0 < real (arg a).hi by linarith)
  have g := AsIfReal.Erf.erfcx_ge (show 0 < real (arg a).hi by linarith)
  unfold ratioSum
  generalize real (arg a).hi = h at *
  generalize real (arg a).lo = l at *
  generalize ratioPair (arg a).hi = r at *
  generalize slip a = w at *
  obtain ⟨V, hV⟩ : ∃ V, V = erfcx h := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = erfcx Y := ⟨_, rfl⟩
  have V0 : 0 < V := hV ▸ erfcx_pos _
  have U0 : 0 < U := hU ▸ erfcx_pos _
  rw [← hV] at R es st g
  rw [← hU] at shift ⊢
  have hp : 0 < h := by linarith
  -- The correction is at most half of the value.
  have sl : |slope h*l| ≤ 1/2^24*V := by
    rw [abs_mul, abs_of_nonpos g1]
    calc -slope h*|l| ≤ 2/√π/(2*h^2+1)*(1/2^24*h) := by gcongr; linarith
      _ = 1/2^24*(2/√π*(h/(2*h^2+1))) := by ring
      _ ≤ _ := by gcongr
  have h2 : 2*h^2 ≤ (1+2.1/2^24)*(2*Y^2) := by
    have : h^2 ≤ ((1+1.001/2^24)*Y)^2 := by gcongr
    calc 2*h^2 ≤ 2*((1+1.001/2^24)*Y)^2 := by linarith
      _ = (1+1.001/2^24)^2*(2*Y^2) := by ring
      _ ≤ _ := by gcongr; norm_num
  have YY : 2*Y^2 ≤ 2^46 := by rw [Y2]; calc real a^2 ≤ (2^23)^2 := by gcongr
                                       _ = _ := by norm_num
  obtain ⟨K, hK⟩ : ∃ K, K = 2*Y^2 := ⟨_, rfl⟩
  rw [← hK] at h2 YY ⊢
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have es : |real w - slope h*l| ≤ (1.904*K + 3.905)/2^48*V := by
    refine es.trans ?_
    gcongr ?_/2^48*V
    norm_num at h2 YY ⊢; linarith
  have c1 : (1.904*K + 3.905)/2^48 ≤ 0.48 := by rw [div_le_iff₀ (by positivity)]; norm_num at YY ⊢; linarith
  have wb : |real w| ≤ 0.481*V := by
    have t := abs_near es
    have : (1.904*K + 3.905)/2^48*V ≤ 0.48*V := by gcongr
    norm_num [-abs_nonneg, -abs_mul] at t sl this ⊢; linarith
  have wb' := abs_le.mp wb
  have aV : |V| = V := abs_of_pos V0
  have aS : |V + real w| = V + real w := abs_of_pos (by norm_num at wb' ⊢; linarith [wb'.1])
  have S0 : 0 < V + real w := by norm_num at wb' ⊢; linarith [wb'.1]
  have V1 : V ≤ 1 := by have := (erfcx_between h0).2.2; rw [← hV] at this; norm_num at this ⊢; linarith
  have A := R.addf (q := w) (τ := (26.5*V + 1.01*(V + real w + V))/(V + real w)) fs (by norm_num) (by rw [aV, aS]; norm_num at wb' ⊢; linarith [wb'.1])
    (by rw [aV]; norm_num [-abs_nonneg] at wb V1 ⊢; linarith) (by rw [aV, aS, div_mul_cancel₀ _ S0.ne'])
  refine ⟨A.ok, ?_⟩
  have e1 := A.err
  rw [aS, div_mul_eq_mul_div, div_mul_cancel₀ _ S0.ne'] at e1
  generalize dv (asif_df_add_f r w) = d at *
  generalize slope h*l = z at *
  generalize erfcx (h+l) = X at *
  -- `V` against `U`.
  have VU : V ≤ (1+1/2^22)*U := by
    have a1 := (abs_le.mp st).1
    have a2 := (abs_le.mp shift).2
    have a3 := (abs_le.mp sl).1
    norm_num at a1 a2 a3 ⊢; linarith
  have t1 := abs_add_le (d - (V + real w)) (real w - z)
  have t2 := abs_add_le (d - (V + real w) + (real w - z)) (-(X - (V + z)))
  have t3 := abs_add_le (d - (V + real w) + (real w - z) + -(X - (V + z))) (X - U)
  rw [abs_neg] at t2
  rw [show d - (V + real w) + (real w - z) + -(X - (V + z)) + (X - U) = d - U by ring] at t3
  have b1 : (26.5*V + 1.01*(V + real w + V))/2^48 ≤ 29.01/2^48*V := by
    rw [div_mul_eq_mul_div]; gcongr; norm_num at wb' ⊢; linarith [wb'.2]
  have b2 : |d - U| ≤ (1.904*K + 34.92)/2^48*V + 2.2/2^48*U := by
    have : (1.904*K + 34.92)/2^48*V = 29.01/2^48*V + (1.904*K + 3.905)/2^48*V + 2.005/2^48*V := by ring
    rw [this]
    generalize (1.904*K + 3.905)/2^48*V = k1 at *
    clear wb sl b1 c1 aS aV
    norm_num [-abs_nonneg] at *; linarith
  calc |d - U| ≤ (1.904*K + 34.92)/2^48*V + 2.2/2^48*U := b2
    _ ≤ (1.904*K + 34.92)/2^48*((1+1/2^22)*U) + 2.2/2^48*U := by gcongr
    _ = ((1.904*K + 34.92)*(1+1/2^22) + 2.2)/2^48*U := by ring
    _ ≤ _ := by gcongr ?_/2^48*U; norm_num at YY ⊢; linarith

end Ratio

/-! ### `erf` of `a/√2` -/

section Bell
open Softplus (Rel)
variable {a : W}

/-- `erf x` is at least the first two terms of its series with positive terms. -/
theorem erf_grow {x : ℝ} (x0 : 0 ≤ x) : 2/√π*exp (-x^2)*(x + 2/3*x^3) ≤ erf x := by
  have d (t : ℝ) : HasDerivAt (fun t => erf t - 2/√π*(exp (-t^2)*(t + 2/3*t^3))) (2/√π*exp (-t^2)*(4/3*(t^2)^2)) t := by
    have p : HasDerivAt (fun t : ℝ => t + 2/3*t^3) (1 + 2*t^2) t := by
      refine ((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).const_mul (2/3))).congr_deriv ?_
      rw [show 3-1 = 2 from rfl]; push_cast; ring
    refine ((hasDerivAt_erf t).sub (((hasDerivAt_gauss t).mul p).const_mul (2/√π))).congr_deriv ?_
    ring
  have up : Monotone fun t => erf t - 2/√π*(exp (-t^2)*(t + 2/3*t^3)) :=
    monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => by rw [(d t).deriv]; positivity
  have h := up x0
  simp only [erf_zero] at h
  norm_num at h
  linarith

/-- The Gaussian at two neighbouring points. -/
theorem bell_shift {h x : ℝ} (h0 : 0 < h) (h1 : h ≤ 1.6) (near : |x - h| ≤ 1.0012/2^24*h) :
    |exp (-x^2) - exp (-h^2)| ≤ 2.003/2^24*h^2*exp (-h^2) := by
  obtain ⟨d, hd⟩ : ∃ d, d = h^2 - x^2 := ⟨_, rfl⟩
  have e : exp (-x^2) = exp (-h^2)*exp d := by rw [← exp_add, hd]; congr 1; ring
  have s : |x + h| ≤ 2.0001*h := by
    have t := abs_add_le (x-h) (2*h)
    rw [show x - h + 2*h = x + h by ring, abs_of_pos (by linarith : 0 < 2*h)] at t
    norm_num [-abs_nonneg] at near t ⊢; linarith
  have d1 : |d| ≤ 2.0026/2^24*h^2 := by
    rw [hd, show h^2 - x^2 = -((x-h)*(x+h)) by ring, abs_neg, abs_mul]
    calc |x-h| * |x+h| ≤ (1.0012/2^24*h)*(2.0001*h) := mul_le_mul near s (abs_nonneg _) (by positivity)
      _ = 1.0012*2.0001/2^24*h^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h2 : h^2 ≤ 2.56 := by calc h^2 ≤ 1.6^2 := by gcongr
                               _ = _ := by norm_num
  have d2 : |d| ≤ 1/2^21 := d1.trans (by norm_num at h2 ⊢; linarith)
  have k := abs_exp_sub_one_sub_id_le (x := d) (d2.trans (by norm_num))
  have k2 : d^2 ≤ 1/2^21*|d| := by rw [← sq_abs, pow_two]; gcongr
  have k1 := abs_add_le (exp d - 1 - d) d
  rw [sub_add_cancel] at k1
  have k3 : |exp d - 1| ≤ 2.003/2^24*h^2 := by
    have : (1 + 1/2^21)*|d| ≤ (1+1/2^21)*(2.0026/2^24*h^2) := by gcongr
    have h20 : 0 ≤ h^2 := by positivity
    norm_num [-abs_nonneg] at *; linarith
  rw [e, show exp (-h^2)*exp d - exp (-h^2) = exp (-h^2)*(exp d - 1) by ring, abs_mul, abs_of_pos (exp_pos _), mul_comm]
  gcongr

/-- `erf` near `h`, to first order. -/
theorem erf_step {h l : ℝ} (h0 : 0 < h) (h1 : h ≤ 1.6) (hl : |l| ≤ 1/2^24*h) :
    |erf (h+l) - (erf h + 2/√π*exp (-h^2)*l)| ≤ 2.003/2^24*h^2*(2/√π*exp (-h^2))*|l| := by
  have f := factor_pos
  have near {x : ℝ} (hx : x ∈ Set.Icc (h-|l|) (h+|l|)) : |x - h| ≤ 1.0012/2^24*h := by
    refine le_trans (b := |l|) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (hl.trans ?_)
    gcongr; norm_num
  have mh : h ∈ Set.Icc (h-|l|) (h+|l|) := by constructor <;> linarith [abs_nonneg l]
  have ml : h+l ∈ Set.Icc (h-|l|) (h+|l|) := by constructor <;> linarith [neg_abs_le l, le_abs_self l]
  have m := (convex_Icc (h-|l|) (h+|l|)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => erf x - 2/√π*exp (-h^2)*x)
    (f' := fun x => 2/√π*exp (-x^2) - 2/√π*exp (-h^2)) (C := 2.003/2^24*h^2*(2/√π*exp (-h^2)))
    (fun x _ => (((hasDerivAt_erf x).sub ((hasDerivAt_id x).const_mul (2/√π*exp (-h^2)))).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos f]
      calc 2/√π*|exp (-x^2) - exp (-h^2)| ≤ 2/√π*(2.003/2^24*h^2*exp (-h^2)) := by gcongr; exact bell_shift h0 h1 (near hx)
        _ = _ := by ring) mh ml
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show erf (h+l) - 2/√π*exp (-h^2)*(h+l) - (erf h - 2/√π*exp (-h^2)*h) =
    erf (h+l) - (erf h + 2/√π*exp (-h^2)*l) by ring, show h+l-h = l by ring] at m
  exact m

/-- `-a^2/2` is exact. -/
theorem square_half (fa : finite a) (a0 : 1/2^27 ≤ real a) (a1 : real a ≤ 2^24) :
    Ok (sqProd a) ∧ dv (sqProd a) = -(real a^2/2) := by
  have ap : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have va : (2^24:ℤ) ≤ val a := by
    have := a0
    unfold real at this
    rw [le_div_iff₀ (by positivity)] at this
    have : ((2^24:ℤ):ℝ) ≤ val a := by push_cast; exact le_trans (by norm_num) this
    exact_mod_cast this
  obtain ⟨fh, eh⟩ := AsIfReal.Normcdf.half_exact true fa (AsIfReal.Normcdf.even_big fa (by omega))
  change finite (fmul (fneg 0x3f000000#32) a) at fh
  change real (fmul (fneg 0x3f000000#32) a) = AsIfReal.Normcdf.half true*real a at eh
  have eh : real (fmul (fneg 0x3f000000#32) a) = -(real a/2) := by
    rw [eh]; simp only [AsIfReal.Normcdf.half, Bool.cond_true]; ring
  obtain ⟨f1, f2, -, -, -⟩ := prod_real fh fa (by
    rw [eh, neg_mul, abs_neg, abs_of_pos (by positivity)]
    calc real a/2*real a ≤ 2^24/2*2^24 := by gcongr
      _ ≤ _ := by norm_num)
  unfold sqProd
  generalize fmul (fneg 0x3f000000#32) a = b at *
  have small := product_small fh fa f1
  obtain ⟨x, hx⟩ := Asin.dvd_big (le_trans (by norm_num) a0)
  have hb : val b = -(2^85*x) := by
    have t : (val b : ℝ) = -(val a : ℝ)/2 := by
      unfold real at eh
      rw [div_eq_iff (by positivity)] at eh
      rw [eh]; field_simp
    rw [hx] at t; push_cast at t
    have t : (val b : ℝ) = ((-(2^85*x) : ℤ) : ℝ) := by push_cast; rw [t]; ring
    exact_mod_cast t
  have r := product_result fh fa f1
  have eq := r.exact.mpr ⟨-(2^22*x*x), by rw [hb, hx]; change _ = (2^149 : Int)*_; ring⟩
  change val b * val a = (2^149 : ℤ) * (val (fmul b a) + val (prodError b a)) at eq
  refine ⟨⟨f1, f2, by unfold real; exact natAbs_real small⟩, ?_⟩
  have eqR : (val b : ℝ) * val a = 2^149 * (val (fmul b a) + val (prodError b a)) := by exact_mod_cast eq
  change real (fmul b a) + real (prodError b a) = _
  have e : real b*real a = real (fmul b a) + real (prodError b a) := by
    unfold real; rw [div_mul_div_comm, eqR, ← add_div]; field_simp
  rw [← e, eh]; ring

/-- The exponential of `-a^2/2`: the scaled pair, its exponent, and the rounded value. -/
theorem half_exp {e : ℕ} (fa : finite a) (a0 : 1/2^27 ≤ real a) (a1 : real a ≤ 2^24) (he : e ≤ 7) (h : real a^2/2 ≤ 2^e*(1-1/2^24)) :
    Exp.Pair (asif_exp_df_scaled (sqProd a)).1.hi (asif_exp_df_scaled (sqProd a)).1.lo ∧ (asif_exp_df_scaled (sqProd a)).2.toInt.natAbs ≤ 512 ∧
    |dv (asif_exp_df_scaled (sqProd a)).1 - exp (-(real a^2/2))*(2:ℝ)^(-(asif_exp_df_scaled (sqProd a)).2.toInt)| ≤
      (17+5*2^e)/2^48*(exp (-(real a^2/2))*(2:ℝ)^(-(asif_exp_df_scaled (sqProd a)).2.toInt)) ∧
    0.98 ≤ exp (-(real a^2/2))*(2:ℝ)^(-(asif_exp_df_scaled (sqProd a)).2.toInt) ∧
    exp (-(real a^2/2))*(2:ℝ)^(-(asif_exp_df_scaled (sqProd a)).2.toInt) ≤ 2.02 := by
  obtain ⟨oq, dq⟩ := square_half fa a0 a1
  have va := valid_of (e := e) oq he (by rw [dq, abs_neg, abs_of_nonneg (by positivity)]; exact h)
  have core := exp_parts va rfl
  rw [dq] at core
  exact core

theorem bell_word (fa : finite a) (a0 : 1/2^27 ≤ real a) (a1 : real a ≤ 2.21) :
    finite (asif_mc_scale_df_pow2 (asif_exp_df_scaled (sqProd a)).1 (asif_exp_df_scaled (sqProd a)).2) ∧
    |real (asif_mc_scale_df_pow2 (asif_exp_df_scaled (sqProd a)).1 (asif_exp_df_scaled (sqProd a)).2) - exp (-(real a^2/2))| ≤
      1.0001/2^22*exp (-(real a^2/2)) := by
  have ap : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have a2 : real a^2 ≤ 2.21^2 := by gcongr
  obtain ⟨p, k1, near, g0, g1⟩ := half_exp (e := 2) fa a0 (a1.trans (by norm_num)) (by norm_num) (by norm_num at a2 ⊢; linarith)
  have X0 := exp_pos (-(real a^2/2))
  have X1 : exp (-(real a^2/2)) ≤ 1 := exp_le_one_iff.mpr (by have : 0 ≤ real a^2 := by positivity
                                                              linarith)
  have X2 : 1/2^10 ≤ exp (-(real a^2/2)) := by
    have s := one_sub_le_exp_neg (real a^2/2/4)
    have e : exp (-(real a^2/2)) = exp (-(real a^2/2/4))^4 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    rw [e]
    have b : (0.38:ℝ) ≤ exp (-(real a^2/2/4)) := by norm_num at a2 s ⊢; linarith
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) b 4)
  generalize exp (-(real a^2/2)) = X at *
  generalize asif_exp_df_scaled (sqProd a) = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  have n := abs_le.mp near
  have v1 : 1/2 ≤ dv v := by
    have : (17+5*(2:ℝ)^2)/2^48*(X*(2:ℝ)^(-k.toInt)) ≤ 1/2^40*2.02 := mul_le_mul (by norm_num) g1 (by positivity) (by norm_num)
    norm_num at n g0 this ⊢; linarith [n.1]
  have v2 : dv v ≤ 4 := by
    have : (17+5*(2:ℝ)^2)/2^48*(X*(2:ℝ)^(-k.toInt)) ≤ 1/2^40*2.02 := mul_le_mul (by norm_num) g1 (by positivity) (by norm_num)
    norm_num at n g1 this ⊢; linarith [n.2]
  have N := AsIfReal.Erf.scaled_nearest (k := k) p (le_trans (by norm_num) v1) v2 (by omega) (by omega)
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  have near : |dv v*(2:ℝ)^k.toInt - X| ≤ 37/2^48*X := by
    have e : dv v*(2:ℝ)^k.toInt - X = (dv v - X*(2:ℝ)^(-k.toInt))*2^k.toInt := by
      rw [sub_mul, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
    rw [e, abs_mul, abs_of_pos K0]
    calc _ ≤ (17+5*2^2)/2^48*(X*(2:ℝ)^(-k.toInt))*2^k.toInt := mul_le_mul_of_nonneg_right near K0.le
      _ = 37/2^48*(X*((2:ℝ)^(-k.toInt)*2^k.toInt)) := by norm_num; ring
      _ = _ := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  generalize dv v*(2:ℝ)^k.toInt = D at *
  have nb := abs_le.mp near
  obtain ⟨fy, ey⟩ := nearest_error N (by norm_num at X2 nb ⊢; linarith [nb.1]) (by norm_num at X1 nb ⊢; linarith [nb.2])
  refine ⟨fy, ?_⟩
  have t := abs_add_le (real (asif_mc_scale_df_pow2 v k) - D) (D - X)
  rw [sub_add_sub_cancel] at t
  norm_num [-abs_nonneg] at nb ey t near ⊢; linarith [nb.2]

/-- The correction, over the reals. `B` is the Gaussian at `h`. -/
theorem corr_math {h l q c E B X t s : ℝ} (h0 : 0 < h) (h1 : h^2 ≤ 2.56) (B0 : 0 < B) (B1 : B ≤ 1) (q1 : 1.128379 ≤ q) (q2 : q ≤ 1.12838)
    (hc : |c - q| ≤ 1.017/2^24) (hE : |E - X| ≤ 1.0001/2^22*X) (hX : |X - B| ≤ 2.003/2^24*h^2*B)
    (e2 : |t - c*E| ≤ 8388609/2^47*|c*E| + 1/2^149) (e3 : |s - t*l| ≤ 8388609/2^47*|t*l| + 1/2^149) (hl : |l| ≤ 1/2^24*h) :
    |s - q*B*l| ≤ (6.904+2.0032*h^2)/2^48*(h*(q*B)) + 1/2^148 := by
  obtain ⟨u, hu⟩ : ∃ u, u = h^2*B := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u1 : u ≤ 2.56*B := by rw [hu]; gcongr
  have hX' : |X - B| ≤ 2.003/2^24*u := by rw [hu, ← mul_assoc]; exact hX
  have xb := abs_le.mp hX'
  have eb : |E - B| ≤ (4.0005*B + 2.0031*u)/2^24 := by
    have k := abs_add_le (E - X) (X - B)
    rw [sub_add_sub_cancel] at k
    norm_num [-abs_nonneg] at *; linarith [xb.2]
  have eb' := abs_le.mp eb
  have E0 : 0 ≤ E := by norm_num at eb' u1 ⊢; linarith [eb'.1]
  have E1 : E ≤ 1.0001*B := by norm_num at eb' u1 ⊢; linarith [eb'.2]
  have Z0 : 0 < q*B := by positivity
  have k1 : |c*E - q*B| ≤ (4.9027*(q*B) + 2.0031*(q*u))/2^24 := by
    have a1 : |(c-q)*E| ≤ 1.017/2^24*(1.0001*B) := by rw [abs_mul, abs_of_nonneg E0]; gcongr
    have a2 : |q*(E-B)| ≤ q*((4.0005*B + 2.0031*u)/2^24) := by rw [abs_mul, abs_of_pos (by linarith : 0 < q)]; gcongr
    have k := abs_add_le ((c-q)*E) (q*(E-B))
    rw [show (c-q)*E + q*(E-B) = c*E - q*B by ring] at k
    have a3 : 1.128379*B ≤ q*B := by gcongr
    have a4 : q*((4.0005*B + 2.0031*u)/2^24) = (4.0005*(q*B) + 2.0031*(q*u))/2^24 := by ring
    rw [a4] at a2
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have u2 : q*u ≤ 2.56*(q*B) := by
    calc q*u ≤ q*(2.56*B) := by gcongr
      _ = _ := by ring
  have qu0 : 0 ≤ q*u := by positivity
  have k2 : |c*E| ≤ 1.0001*(q*B) := by
    have k := abs_near k1
    rw [abs_of_pos Z0] at k
    generalize q*B = Z at *
    generalize q*u = w at *
    norm_num [-abs_nonneg, -abs_mul] at k u2 ⊢; linarith
  have ZB : q*B ≤ 1.13 := by calc q*B ≤ 1.12838*1 := by gcongr
                               _ ≤ _ := by norm_num
  have k3 : |t - q*B| ≤ (5.9029*(q*B) + 2.0031*(q*u))/2^24 + 1/2^149 := by
    have k := abs_add_le (t - c*E) (c*E - q*B)
    rw [sub_add_sub_cancel] at k
    generalize q*B = Z at *
    generalize q*u = w at *
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have k4 : |t| ≤ 1.0001*(q*B) + 1/2^149 := by
    have k := abs_near k3
    rw [abs_of_pos Z0] at k
    generalize q*B = Z at *
    generalize q*u = w at *
    norm_num [-abs_nonneg, -abs_mul] at k u2 ⊢; linarith
  have L0 := abs_nonneg l
  have L1 : |l| ≤ 1/2^23 := by
    have : h ≤ 1.6 := by nlinarith
    norm_num [-abs_nonneg] at *; linarith
  have m1 : |t*l| ≤ (1.0001*(q*B) + 1/2^149)*|l| := by rw [abs_mul]; gcongr
  have m2 : |(t - q*B)*l| ≤ ((5.9029*(q*B) + 2.0031*(q*u))/2^24 + 1/2^149)*|l| := by rw [abs_mul]; gcongr
  have tot : |s - q*B*l| ≤ (6.904*(q*B) + 2.0032*(q*u))/2^24*|l| + 1/2^148 := by
    have k := abs_add_le (s - t*l) ((t - q*B)*l)
    rw [show s - t*l + (t - q*B)*l = s - q*B*l by ring] at k
    have x1 : (1.0001*(q*B) + 1/2^149)*|l| = 1.0001*(q*B*|l|) + 1/2^149*|l| := by ring
    have x2 : ((5.9029*(q*B) + 2.0031*(q*u))/2^24 + 1/2^149)*|l| = 5.9029/2^24*(q*B*|l|) + 2.0031/2^24*(q*u*|l|) + 1/2^149*|l| := by ring
    have x3 : (6.904*(q*B) + 2.0032*(q*u))/2^24*|l| = 6.904/2^24*(q*B*|l|) + 2.0032/2^24*(q*u*|l|) := by ring
    have p1 : 0 ≤ q*B*|l| := by positivity
    have p2 : 0 ≤ q*u*|l| := by positivity
    rw [x1] at m1; rw [x2] at m2; rw [x3]
    generalize q*B*|l| = w1 at *
    generalize q*u*|l| = w2 at *
    generalize |t*l| = w3 at *
    generalize |(t - q*B)*l| = w4 at *
    clear x1 x2 x3 k1 k2 k3 k4 eb eb' xb hX hX' hE e2 hc u1 u2 E0 E1
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  refine tot.trans ?_
  gcongr ?_ + _
  calc (6.904*(q*B) + 2.0032*(q*u))/2^24*|l| ≤ (6.904*(q*B) + 2.0032*(q*u))/2^24*(1/2^24*h) := by gcongr
    _ = _ := by rw [hu]; ring

/-- `erf` of the argument, with the correction for its low word. -/
theorem erf_rel (fa : finite a) (a0 : 1/2^25 ≤ real a) (a1 : real a ≤ 2.21) : Rel (erfSum a) (erf (real a/√2)) 25 := by
  have s2 := two_pos'
  have ap : 0 < real a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨fh, fl, hl, near, y1, y2⟩ := arg_parts fa (le_trans (by norm_num) a0) (a1.trans (by norm_num))
  obtain ⟨fE, hE⟩ := bell_word fa (le_trans (by norm_num) a0) a1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = real a/√2 := ⟨_, rfl⟩
  have Y2 : real a^2/2 = Y^2 := by rw [hY, div_pow, two_sq]
  have Y0 : 1/2^25*0.707 ≤ Y := by rw [hY, le_div_iff₀ s2]; have := two_high; norm_num at this a0 ⊢; linarith
  have Y1 : Y ≤ 1.563 := by rw [hY, div_le_iff₀ s2]; have := two_low; norm_num at this a1 ⊢; linarith
  rw [Y2] at hE
  rw [← hY] at near y1 y2 ⊢
  have hp : 0 < real (arg a).hi := by norm_num at y1 Y0 ⊢; linarith
  have h0 : 1/2^26 ≤ real (arg a).hi := by norm_num at y1 Y0 ⊢; linarith
  have h1 : real (arg a).hi ≤ 1.564 := by norm_num at y2 Y1 ⊢; linarith
  have R : Rel (erfPair (arg a).hi) (erf (real (arg a).hi)) 9.8 := (AsIfReal.Logerfc.erf_pair fh h0 (by norm_num at h1 ⊢; linarith)).mono (by
    cases decide (1/2 ≤ real (arg a).hi ∧ real (arg a).hi < 1) <;> norm_num)
  obtain ⟨fc, ec⟩ := slope_word
  unfold erfSum corr
  generalize asif_mc_scale_df_pow2 (asif_exp_df_scaled (sqProd a)).1 (asif_exp_df_scaled (sqProd a)).2 = E at *
  generalize erfPair (arg a).hi = r at *
  generalize (arg a).lo = L at *
  generalize real (arg a).hi = h at *
  have hsq : h^2 ≤ 2.56 := by calc h^2 ≤ 1.564^2 := by gcongr
                                _ ≤ _ := by norm_num
  have nh : |Y - h| ≤ 1.0012/2^24*h := by
    have t := abs_add_le (-(h + real L - Y)) (real L)
    rw [abs_neg, show -(h + real L - Y) + real L = Y - h by ring] at t
    norm_num [-abs_nonneg] at t hl near y1 ⊢; linarith
  have hB := bell_shift hp (h1.trans (by norm_num)) nh
  have q1 := factor_sharp.1
  have q2 := factor_sharp.2
  have B0 := exp_pos (-h^2)
  have B1 : exp (-h^2) ≤ 1 := exp_le_one_iff.mpr (by have : 0 ≤ h^2 := by positivity
                                                     linarith)
  have X1 : exp (-Y^2) ≤ 1 := exp_le_one_iff.mpr (by have : 0 ≤ Y^2 := by positivity
                                                     linarith)
  have Eb : |real E| ≤ 2 := by
    have := abs_near hE
    rw [abs_of_pos (exp_pos _)] at this
    norm_num [-abs_nonneg] at this ⊢; linarith
  have cb : |real 0x3f906eba#32| ≤ 2 := by have := abs_near ec; rw [abs_of_pos factor_pos] at this; norm_num [-abs_nonneg] at *; linarith
  obtain ⟨ft, et⟩ := mul_real fc fE (by rw [abs_mul]; exact le_trans (b := (2:ℝ)*2) (by gcongr) (by norm_num))
  have tb : |real (fmul 0x3f906eba#32 E)| ≤ 5 := by
    have := abs_near et
    have p : |real 0x3f906eba#32 * real E| ≤ 4 := by rw [abs_mul]; exact le_trans (b := (2:ℝ)*2) (by gcongr) (by norm_num)
    norm_num [-abs_nonneg, -abs_mul] at this p ⊢; linarith
  generalize fmul 0x3f906eba#32 E = t at *
  have lb : |real L| ≤ 1 := hl.trans (by norm_num at h1 ⊢; linarith)
  obtain ⟨fs, es⟩ := mul_real ft fl (by rw [abs_mul]; exact le_trans (b := (5:ℝ)*1) (by gcongr) (by norm_num))
  generalize fmul t L = s at *
  have C := corr_math hp hsq B0 B1 q1 q2 ec hE hB et es hl
  have st := erf_step hp (h1.trans (by norm_num)) hl
  have G := erf_grow hp.le
  -- The distance of the argument.
  have shift : |erf (h + real L) - erf Y| ≤ 2.22/2^48*erf Y := by
    have Yp : 0 < Y := lt_of_lt_of_le (by norm_num) Y0
    have nb := abs_le.mp near
    have m0 : 0 ≤ (1-1/2^40)*Y := by positivity
    have k := AsIfReal.Normcdf.erf_lip (x := h + real L) (y := Y) (m := (1-1/2^40)*Y) m0 (by norm_num at nb ⊢; linarith [nb.1]) (by norm_num; linarith)
    have b := bell_shift (h := Y) (x := (1-1/2^40)*Y) Yp (Y1.trans (by norm_num)) (by
      rw [show (1-1/2^40)*Y - Y = -(1/2^40*Y) by ring, abs_neg, abs_of_pos (by positivity)]; gcongr <;> norm_num)
    have g := erf_grow Yp.le
    have Xp := exp_pos (-Y^2)
    have YY : Y^2 ≤ 2.56 := by calc Y^2 ≤ 1.563^2 := by gcongr
                                 _ ≤ _ := by norm_num
    have b2 : exp (-((1-1/2^40)*Y)^2) ≤ 1.0001*exp (-Y^2) := by
      have b := (abs_le.mp b).2
      have : 2.003/2^24*Y^2*exp (-Y^2) ≤ 2.003/2^24*2.56*exp (-Y^2) := by gcongr
      norm_num at b this ⊢; linarith
    have low : 1.128379*(exp (-Y^2)*Y) ≤ erf Y := by
      refine le_trans ?_ g
      calc 1.128379*(exp (-Y^2)*Y) ≤ 2/√π*(exp (-Y^2)*Y) := by gcongr
        _ ≤ 2/√π*(exp (-Y^2)*(Y + 2/3*Y^3)) := by gcongr; linarith [pow_pos Yp 3]
        _ = _ := by ring
    calc _ ≤ 1.15*exp (-((1-1/2^40)*Y)^2)*|h + real L - Y| := k
      _ ≤ 1.15*(1.0001*exp (-Y^2))*(217/100/2^48*Y) := by gcongr
      _ = 1.15*1.0001*(217/100)/2^48*(exp (-Y^2)*Y) := by ring
      _ ≤ 1.15*1.0001*(217/100)/2^48*(erf Y/1.128379) := by gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
      _ = 1.15*1.0001*(217/100)/1.128379/2^48*erf Y := by ring
      _ ≤ _ := by
        gcongr
        · exact (erf_pos Yp).le
        · norm_num
  have V0 := erf_pos hp
  have U0 : 0 < erf Y := erf_pos (lt_of_lt_of_le (by norm_num) Y0)
  have V1 := erf_lt_one h
  generalize erf (h + real L) = X at *
  generalize erf Y = U at *
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = h*(2/√π*exp (-h^2)) := ⟨_, rfl⟩
  have Zp : 0 < Z := by rw [hZ]; positivity
  have G : Z + 2/3*(h^2*Z) ≤ erf h := by rw [hZ]; refine le_trans (le_of_eq ?_) G; ring
  have tiny : 1/2^148 ≤ 1/2^60*Z := by
    have : 1/2^26*(1.128379*(1/2^6)) ≤ Z := by
      rw [hZ]; gcongr
      have k := one_sub_le_exp_neg (h^2/4)
      have e : exp (-h^2) = exp (-(h^2/4))^4 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
      rw [e]
      have b : (0.36:ℝ) ≤ exp (-(h^2/4)) := by norm_num at hsq k ⊢; linarith
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) b 4)
    norm_num at this ⊢; linarith
  -- The correction.
  have near2 : |real s - (X - erf h)| ≤ 6.92/2^48*erf h := by
    have k := abs_add_le (real s - 2/√π*exp (-h^2)*real L) (-(X - (erf h + 2/√π*exp (-h^2)*real L)))
    rw [abs_neg, show real s - 2/√π*exp (-h^2)*real L + -(X - (erf h + 2/√π*exp (-h^2)*real L)) = real s - (X - erf h) by ring] at k
    have st : |X - (erf h + 2/√π*exp (-h^2)*real L)| ≤ 2.003/2^48*(h^2*Z) := by
      refine st.trans ?_
      calc 2.003/2^24*h^2*(2/√π*exp (-h^2))*|real L| ≤ 2.003/2^24*h^2*(2/√π*exp (-h^2))*(1/2^24*h) := by gcongr
        _ = _ := by rw [hZ]; ring
    have C : |real s - 2/√π*exp (-h^2)*real L| ≤ 6.904/2^48*Z + 2.0032/2^48*(h^2*Z) + 1/2^148 := by
      refine C.trans (le_of_eq ?_); rw [hZ]; ring
    have p : 0 ≤ h^2*Z := by positivity
    generalize h^2*Z = w at *
    clear hE hB et es near hl nh y1 y2 ec shift
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  generalize erf h = V at *
  have sh := abs_le.mp shift
  have sm : |X - V| ≤ 1/2^20*V := by
    have k := abs_add_le (X - (V + 2/√π*exp (-h^2)*real L)) (2/√π*exp (-h^2)*real L)
    rw [show X - (V + 2/√π*exp (-h^2)*real L) + 2/√π*exp (-h^2)*real L = X - V by ring] at k
    have a1 : |2/√π*exp (-h^2)*real L| ≤ 1/2^24*Z := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2/√π*exp (-h^2))]
      calc 2/√π*exp (-h^2)*|real L| ≤ 2/√π*exp (-h^2)*(1/2^24*h) := by gcongr
        _ = _ := by rw [hZ]; ring
    have a2 : 2.003/2^24*h^2*(2/√π*exp (-h^2))*|real L| ≤ 2.003/2^24*(h^2*Z) := by
      calc 2.003/2^24*h^2*(2/√π*exp (-h^2))*|real L| ≤ 2.003/2^24*h^2*(2/√π*exp (-h^2))*(1*h) := by
            gcongr; exact hl.trans (by gcongr; norm_num)
        _ = _ := by rw [hZ]; ring
    have k := k.trans (add_le_add (st.trans a2) a1)
    have p : 0 ≤ h^2*Z := by positivity
    generalize h^2*Z = w at *
    refine k.trans ?_
    norm_num at G ⊢; linarith
  have sm := abs_le.mp sm
  have n2 := abs_le.mp near2
  have aV : |V| = V := abs_of_pos V0
  have aS : |V + real s| = V + real s := abs_of_pos (by norm_num at n2 sm ⊢; linarith [n2.1, sm.1])
  have A := R.addf (q := s) (τ := 11.9) fs (by norm_num) (by rw [aV, aS]; norm_num at n2 sm ⊢; linarith [n2.1, sm.1])
    (by rw [aV]; have := abs_near near2; have := abs_le.mpr sm; norm_num [-abs_nonneg] at *; linarith)
    (by rw [aV, aS]; norm_num at n2 sm ⊢; linarith [n2.1, sm.1])
  refine ⟨A.ok, ?_⟩
  have e1 := A.err
  rw [aS] at e1
  rw [abs_of_pos U0]
  generalize dv (asif_df_add_f r s) = d at *
  have t1 := abs_add_le (d - (V + real s)) (real s - (X - V))
  have t2 := abs_add_le (d - (V + real s) + (real s - (X - V))) (X - U)
  rw [show d - (V + real s) + (real s - (X - V)) + (X - U) = d - U by ring] at t2
  clear hE hB et es near hl nh y1 y2 ec C st G hZ tiny
  obtain ⟨m1, m2⟩ := sm
  obtain ⟨m3, m4⟩ := n2
  obtain ⟨m5, m6⟩ := sh
  norm_num [-abs_nonneg] at *; linarith

end Bell

/-! ### The logarithm of a pair below 1 -/

section Logs
open Softplus (Rel)
open AsIfReal.Logerfc (signedBy word_near one_pair)

theorem log_wide {y : DF} {S ε : ℝ} {N : ℕ} (o : Ok y) (near : |dv y - S| ≤ ε*S) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1/2) (N26 : N ≤ 26)
    (S0 : 1.0009/2^N ≤ (1-ε)*S) (S1 : (1+ε)*S ≤ 0.9871) :
    Ok (asif_log_df y 0#32) ∧ |dv (asif_log_df y 0#32) - log S| ≤ (15*(N+1)+11.4)/2^49 + ε/(1-ε) := by
  have P : (0:ℝ) < 1.0009/2^N := by positivity
  have k0 : 0 < 1-ε := by linarith
  have Sp : 0 < S := by
    by_contra c
    have : (1-ε)*S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k0.le (not_lt.mp c)
    linarith
  have small := o.small
  have b := abs_le.mp near
  have d1 : (1-ε)*S ≤ dv y := by linarith [b.1]
  have d2 : dv y ≤ (1+ε)*S := by linarith [b.2]
  have D0 : 0 < dv y := by linarith
  have pos : 0 < real y.hi := by
    by_contra n
    have n := not_lt.mp n
    have c := (abs_le.mp small).2
    rw [abs_of_nonpos n] at c
    unfold dv at D0
    norm_num at c; linarith
  rw [abs_of_pos pos] at small
  have sm := abs_le.mp small
  have H1 : (1-1/2^22)*dv y ≤ real y.hi := by unfold dv; norm_num at sm ⊢; linarith [sm.2]
  have H2 : real y.hi ≤ (1+1/2^22)*dv y := by unfold dv; norm_num at sm ⊢; linarith [sm.1]
  have lo : 1/2^N ≤ real y.hi := by
    refine le_trans ?_ H1
    calc (1:ℝ)/2^N ≤ (1 - 1/2^22)*(1.0009/2^N) := by rw [← mul_div_assoc]; gcongr; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  obtain ⟨n, m, n1, n2, m23, code⟩ := low_code N26 lo (by norm_num at H2 ⊢; linarith)
  obtain ⟨near, good⟩ := log_low_real o n1 (by omega) code m23 (fun e => by
    by_contra c
    have h := high_low (h := y.hi) (n := n) (by omega) code m23
    have : (8192000:ℝ) ≤ m := by exact_mod_cast not_lt.mp c
    rw [h, e] at H2
    norm_num at H2; linarith)
  refine ⟨good ?_, ?_⟩
  · refine le_trans ?_ (neg_le_abs _)
    have b := log_le_sub_one_of_pos D0
    norm_num at b ⊢; linarith
  have cl : |log (dv y) - log S| ≤ ε/(1-ε) := by
    rw [← log_div D0.ne' Sp.ne']
    have u1 : 1-ε ≤ dv y/S := by rw [le_div_iff₀ Sp]; exact d1
    have u2 : dv y/S ≤ 1+ε := by rw [div_le_iff₀ Sp]; exact d2
    have u0 : 0 < dv y/S := by positivity
    have up := log_le_sub_one_of_pos u0
    have dn := one_sub_inv_le_log_of_pos u0
    have i : (dv y/S)⁻¹ ≤ (1-ε)⁻¹ := inv_anti₀ k0 u1
    have e : ε/(1-ε) = (1-ε)⁻¹ - 1 := by field_simp; ring
    have q : ε ≤ ε/(1-ε) := by rw [le_div_iff₀ k0]; nlinarith
    rw [abs_le]; constructor <;> linarith
  have a := abs_add_le (dv (asif_log_df y 0#32) - log (dv y)) (log (dv y) - log S)
  rw [sub_add_sub_cancel] at a
  have nN : (15*((n:ℝ)+1)+11.4)/2^49 ≤ (15*(N+1)+11.4)/2^49 := by
    have : (n:ℝ) ≤ N := by exact_mod_cast n2
    gcongr
  linarith

/-- `|log Φ(∓a)|`. -/
noncomputable def sizeF (neg : Bool) (x : ℝ) : ℝ := -log (side neg x)

theorem side_pos (neg : Bool) {x : ℝ} (x0 : 0 ≤ x) : 0 < side neg x ∧ side neg x < 1 := by
  have t0 := tail_pos x
  have t1 : tailAt 1 root x ≤ 1/2 := by
    rw [tail_half]
    have e : erfc (x/√2) ≤ 1 := by
      have : 0 ≤ erf (x/√2) := by rw [← erf_zero]; exact erf_strictMono.monotone (by have := two_pos'; positivity)
      unfold erfc; linarith
    linarith
  cases neg
  · simp only [side, Bool.cond_false]; constructor <;> linarith
  · simp only [side, Bool.cond_true]; constructor <;> linarith

theorem size_pos (neg : Bool) {x : ℝ} (x0 : 0 ≤ x) : 0 < sizeF neg x := by
  obtain ⟨h0, h1⟩ := side_pos neg x0
  exact neg_pos.mpr (log_neg h0 h1)

theorem size_signed (neg : Bool) (x : ℝ) : signedBy false (sizeF neg x) = log (side neg x) := by
  simp only [signedBy, sizeF, Bool.cond_false, neg_neg]

end Logs

/-! ### Below 2.2 -/

section Middle
open Softplus (Rel)
open AsIfReal.Logerfc (signedBy word_near one_pair)
variable {a : W}

/-- The error of the probability, where `q` is a bound of `erf`. -/
noncomputable def probErr (neg : Bool) (q : ℝ) : ℝ := cond neg ((2399/100*q + 303/100)/(1 - q) + 2002/1000) (3012/1000 + 2601/100*q/(1 + q))

theorem prob_rel (neg : Bool) {E q : ℝ} (R : Rel (erfSum a) E 25) (E0 : 0 < E) (hq : E ≤ q) (q1 : q ≤ 98/100) :
    Rel (probPair neg a) (1/2 + AsIfReal.Normcdf.half neg*E) (probErr neg q) := by
  obtain ⟨fh, rh⟩ := half_word
  have q0 : 0 < q := lt_of_lt_of_le E0 hq
  have E1 : E ≤ 98/100 := hq.trans q1
  unfold probPair
  cases neg with
  | true =>
    simp only [Bool.cond_true, probErr, AsIfReal.Normcdf.half]
    have t0 : 0 ≤ (2399/100*q + 303/100)/(1 - q) := div_nonneg (by linarith) (by linarith)
    have t1 : (2399/100*q + 303/100)/(1 - q) ≤ 2000 := by rw [div_le_iff₀ (by linarith)]; norm_num at q1 ⊢; linarith
    have a1 : |1 + -E| = 1 - E := by rw [abs_of_pos (by linarith)]; ring
    have a2 : |-E| = E := by rw [abs_neg, abs_of_pos E0]
    have A := one_pair.add R.neg (τ := (2399/100*q + 303/100)/(1 - q)) (by norm_num) (by norm_num)
      (by rw [a1, a2, abs_one]; norm_num at E1 ⊢; linarith) (by rw [a2, abs_one]; norm_num at E1 ⊢; linarith) (by
        rw [a1, a2, abs_one, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith)
    have M := A.mulf (q := 0x3f000000#32) (Q := 1/2) (ε := 0) (τ := (2399/100*q + 303/100)/(1 - q) + 2002/1000) fh (by rw [rh]; simp) (by norm_num)
      (t1.trans (by norm_num)) (by norm_num) (by rw [abs_mul, a1, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num at E1 ⊢; linarith)
      (by rw [abs_mul, a1, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num at E1 ⊢; linarith) (by norm_num)
    rw [show 1/2 + -(1/2)*E = (1 + -E)*(1/2) by ring]
    exact M
  | false =>
    simp only [Bool.cond_false, probErr, AsIfReal.Normcdf.half]
    have one : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 := by
      refine ⟨by unfold finite; decide +kernel, ?_⟩
      unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; push_cast; norm_num
    have t0 : 0 ≤ 2601/100*q/(1 + q) := by positivity
    have t1 : 2601/100*q/(1 + q) ≤ 2601/100 := by rw [div_le_iff₀ (by linarith)]; norm_num
    have a1 : |E + 1| = E + 1 := abs_of_pos (by linarith)
    have a2 : |E| = E := abs_of_pos E0
    have A := R.addf (q := 0x3f800000#32) (τ := 101/100 + 2601/100*q/(1 + q)) one.1 (by norm_num)
      (by rw [one.2, a1, a2]; norm_num; linarith) (by rw [one.2, a2, abs_one]; norm_num at E1 ⊢; linarith) (by
        rw [one.2, a1, a2]
        have : 2601/100*E ≤ 2601/100*q/(1 + q)*(E + 1) := by
          rw [show 2601/100*q/(1 + q)*(E + 1) = 2601/100*q*(E + 1)/(1 + q) by ring, le_div_iff₀ (by linarith)]; linarith
        norm_num at this ⊢; linarith)
    rw [one.2] at A
    have M := A.mulf (q := 0x3f000000#32) (Q := 1/2) (ε := 0) (τ := 3012/1000 + 2601/100*q/(1 + q)) fh (by rw [rh]; simp) (by norm_num)
      (by norm_num at t1 ⊢; linarith) (by norm_num) (by rw [abs_mul, a1, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num; linarith)
      (by rw [abs_mul, a1, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num at E1 ⊢; linarith) (by norm_num; linarith)
    rw [show 1/2 + 1/2*E = (E + 1)*(1/2) by ring]
    exact M

/-- The conditions of `mid_rel`: `p` and `q` are bounds of `erf`, `l` is a bound of the logarithm, and `2^-N` one of the probability. -/
def midOk (neg : Bool) (p q l rate : ℚ) (N : ℕ) : Bool :=
  decide (0 ≤ p) && (decide (q ≤ 98/100) && (Nat.ble N 26 && (decide (l ≤ 64) &&
    cond neg
      (decide ((2399/100*q + 303/100)/(1 - q) + 2002/1000 ≤ 1024) && (decide (1001/1000 ≤ (1-q)/2*2^N) && (decide ((1-p)/2 ≤ (1 - l/64)^64) &&
        decide ((15*(N+1) + 114/10)/2 + 10002/10000*((2399/100*q + 303/100)/(1 - q) + 2002/1000) ≤ rate*l))))
      (decide ((1+q)/2 ≤ 987/1000) && (decide (1001/1000 ≤ (1+p)/2*2^N) && (decide ((1+q)/2 ≤ (1 - l/64)^64) &&
        decide ((15*(N+1) + 114/10)/2 + 10002/10000*(3012/1000 + 2601/100*q/(1 + q)) ≤ rate*l)))))))

theorem mid_core {neg : Bool} {S τ l rate : ℝ} {N : ℕ} (R : Rel (probPair neg a) S τ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1024) (N26 : N ≤ 26)
    (S0 : 1001/1000 ≤ S*2^N) (S1 : S ≤ 987/1000) (l1 : l ≤ 64) (hl : S ≤ (1-l/64)^64) (r0 : 0 ≤ rate)
    (h : (15*(N+1) + 114/10)/2 + 10002/10000*τ ≤ rate*l) : Rel (midLog neg a) (log S) rate := by
  have P : (0:ℝ) < 2^N := by positivity
  have Sp : 0 < S := by
    by_contra c
    have : S*2^N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp c) P.le
    linarith
  have err := R.err
  rw [abs_of_pos Sp] at err
  have e1 : τ/2^48 ≤ 1/2^38 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at τ1 ⊢; linarith
  have e0 : 0 ≤ τ/2^48 := by positivity
  obtain ⟨o, k⟩ := log_wide (N := N) R.ok err e0 (e1.trans (by norm_num)) N26 (by
    rw [div_le_iff₀ P]
    calc (1.0009:ℝ) ≤ (1-1/2^38)*(1001/1000) := by norm_num
      _ ≤ (1-τ/2^48)*(S*2^N) := by gcongr; linarith
      _ = _ := by ring) (by
    calc (1+τ/2^48)*S ≤ (1+1/2^38)*(987/1000) := by gcongr
      _ ≤ _ := by norm_num)
  have M := log_floor Sp l1 hl
  have L0 : log S ≤ 0 := log_nonpos Sp.le (S1.trans (by norm_num))
  refine rel_abs (M := -log S) (err := (15*(N+1) + 114/10)/2 + 10002/10000*τ) o (k.trans ?_) (abs_of_nonpos L0) (h.trans (by gcongr))
  have : τ/2^48/(1-τ/2^48) ≤ 10002/10000*τ/2^48 := by
    rw [div_le_iff₀ (by linarith)]
    have : 10002/10000*τ/2^48*(1-1/2^38) ≤ 10002/10000*τ/2^48*(1-τ/2^48) := by gcongr
    refine le_trans ?_ this
    rw [div_le_iff₀ (by positivity)]
    norm_num; linarith
  have e : ((15*((N:ℝ)+1) + 114/10)/2 + 10002/10000*τ)/2^48 = (15*(N+1)+11.4)/2^49 + 10002/10000*τ/2^48 := by norm_num; ring
  rw [e]; linarith

theorem mid_rel {neg : Bool} {p q l rate : ℚ} {N : ℕ} (ok : midOk neg p q l rate N = true) (r0 : 0 ≤ rate) (fa : finite a) (a0 : 1/2^25 ≤ real a)
    (a1 : real a ≤ 2.21) (h1 : (p:ℝ) ≤ erf (real a/√2)) (h2 : erf (real a/√2) ≤ q) :
    Rel (midLog neg a) (signedBy false (sizeF neg (real a))) rate := by
  have R := erf_rel fa a0 a1
  have E0 : 0 < erf (real a/√2) := erf_pos (div_pos (lt_of_lt_of_le (by positivity) a0) two_pos')
  rw [size_signed, AsIfReal.Normcdf.side_erf]
  generalize erf (real a/√2) = E at *
  unfold midOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  obtain ⟨p0, q1, N26, l1, ok⟩ := ok
  have p0 := (Rat.cast_le (K := ℝ)).mpr p0
  have q1 := (Rat.cast_le (K := ℝ)).mpr q1
  have l1 := (Rat.cast_le (K := ℝ)).mpr l1
  have r0 := (Rat.cast_le (K := ℝ)).mpr r0
  push_cast at p0 q1 l1 r0
  have P := prob_rel neg R E0 h2 q1
  have q0 : (0:ℝ) < q := lt_of_lt_of_le E0 h2
  have T : (0:ℝ) < 2^N := by positivity
  cases neg with
  | true =>
    simp only [Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨t1, n1, hl, hr⟩ := ok
    have t1 := (Rat.cast_le (K := ℝ)).mpr t1
    have n1 := (Rat.cast_le (K := ℝ)).mpr n1
    have hl := (Rat.cast_le (K := ℝ)).mpr hl
    have hr := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at t1 n1 hl hr
    simp only [probErr, AsIfReal.Normcdf.half, Bool.cond_true] at P ⊢
    have t0 : 0 ≤ (2399/100*(q:ℝ) + 303/100)/(1 - q) := div_nonneg (by linarith) (by linarith)
    exact mid_core P (by linarith) t1 N26 (n1.trans (by gcongr; linarith)) (by linarith) l1 (le_trans (by linarith) hl) r0 hr
  | false =>
    simp only [Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨s1, n1, hl, hr⟩ := ok
    have s1 := (Rat.cast_le (K := ℝ)).mpr s1
    have n1 := (Rat.cast_le (K := ℝ)).mpr n1
    have hl := (Rat.cast_le (K := ℝ)).mpr hl
    have hr := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at s1 n1 hl hr
    simp only [probErr, AsIfReal.Normcdf.half, Bool.cond_false] at P ⊢
    have t0 : 0 ≤ 2601/100*(q:ℝ)/(1 + q) := by positivity
    have t1 : 2601/100*(q:ℝ)/(1 + q) ≤ 2601/100 := by rw [div_le_iff₀ (by linarith)]; norm_num
    exact mid_core P (by linarith) (by linarith) N26 (n1.trans (by gcongr; linarith)) (le_trans (by linarith) s1) l1 (le_trans (by linarith) hl) r0 hr

end Middle

end AsIfReal.Logndtr
