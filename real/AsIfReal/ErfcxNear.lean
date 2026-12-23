import AsIfReal.Erfcf
import AsIf.MathCore.ErfcxAll

/-!
`erfcxf`: the inputs from -9.4 to 10, and the first terms of the asymptotic series.
-/

set_option autoImplicit false

namespace AsIfReal.Erfcx
open AsIf AsIf.Erfcx AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Poly Real Softsign AsIfReal.Erf Filter Topology
open AsIfReal.Erff (code_real wordOf_eq sum_nearest segGap' seg_room)
open AsIfReal.Erfcf (sg sg_one sg_abs erfc_sign head_prod seg_pair seg_last lastErr)
open AsIf.Erf (Many Band Piece chain chain_spec total headT segT horner segSum segNo inside headNeed wordOf segErr segGap
  headGap head_ok seg_ok seg_length seg_spec kappa floorAll)
open AsIf.Erfc (tailRatio tailArg segPair headProd)
open AsIf.Arc (lineFrom)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The asymptotic series -/

/-- The terms of the asymptotic series of `mills 2`. -/
noncomputable def term (n : ℕ) (x : ℝ) : ℝ := (-1)^n*(oddFact n/2^(n+1)*x⁻¹^(2*n+1))
noncomputable def series (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, term n x

theorem series_succ (N : ℕ) (x : ℝ) : series (N+1) x = series N x + term N x := Finset.sum_range_succ _ _

theorem hasDerivAt_term (n : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (term n) (2*x*term (n+1) x) x := by
  have h := (((hasDerivAt_inv hx).pow (2*n+1)).const_mul ((oddFact n:ℝ)/2^(n+1))).const_mul ((-1:ℝ)^n)
  refine h.congr_deriv ?_
  have one : x*x⁻¹ = 1 := mul_inv_cancel₀ hx
  have o : ((oddFact (n+1) : ℕ) : ℝ) = oddFact n*(2*n+1) := by rw [oddFact]; push_cast; ring
  have p : x⁻¹^(2*(n+1)+1) = x⁻¹^(2*n)*x⁻¹^3 := by rw [show 2*(n+1)+1 = 2*n+3 by ring, pow_add]
  rw [term, o, p, Nat.add_sub_cancel, ← inv_pow, pow_succ (-1:ℝ) n, pow_succ (2:ℝ) (n+1)]
  push_cast
  generalize x⁻¹ = r at *
  generalize r^(2*n) = P
  generalize (2:ℝ)^(n+1) = T
  generalize (-1:ℝ)^n = c
  generalize (oddFact n:ℝ) = d
  linear_combination (c*(d/T)*(2*n+1)*P*r^2)*one

theorem hasDerivAt_series (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (series N) (2*x*series N x - 1 + 2*x*term N x) x := by
  induction N with
  | zero =>
    have e : series 0 = fun _ => (0:ℝ) := by funext y; simp [series]
    have t : 2*x*term 0 x = 1 := by
      simp only [term, oddFact, pow_zero, Nat.cast_one, zero_add, pow_one, mul_zero]
      linear_combination mul_inv_cancel₀ hx
    have z : series 0 x = 0 := by simp [series]
    rw [t, z, e]
    exact (hasDerivAt_const x (0:ℝ)).congr_deriv (by ring)
  | succ N ih =>
    have e : series (N+1) = fun y => series N y + term N y := funext fun y => series_succ N y
    rw [series_succ, e]
    exact (ih.add (hasDerivAt_term N hx)).congr_deriv (by ring)

theorem term_tendsto (n : ℕ) : Tendsto (term n) atTop (𝓝 0) := by
  have h := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (2*n+1)).const_mul ((oddFact n:ℝ)/2^(n+1))).const_mul ((-1:ℝ)^n)
  have z : (-1:ℝ)^n*((oddFact n:ℝ)/2^(n+1)*0^(2*n+1)) = 0 := by rw [zero_pow (by omega), mul_zero, mul_zero]
  rw [z] at h
  exact h

theorem series_tendsto (N : ℕ) : Tendsto (series N) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.range N) fun n _ => term_tendsto n
  rw [Finset.sum_const_zero] at h
  exact h

/-- The partial sums lie on alternating sides of the function. -/
theorem series_side (N : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ (-1)^N*(mills 2 x - series N x) := by
  have q0 := factor_pos
  have one : (-1:ℝ)^N*(-1)^N = 1 := by rw [← mul_pow]; norm_num
  have d {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t => (-1:ℝ)^N*(exp (-t^2)*(series N t - mills 2 t)))
      (exp (-t^2)*(2*t*(oddFact N/2^(N+1)*t⁻¹^(2*N+1)))) t := by
    have a := (hasDerivAt_gauss t).mul ((hasDerivAt_series N ht.ne').sub (hasDerivAt_mills (c := 2) (by norm_num) t))
    refine (a.const_mul ((-1:ℝ)^N)).congr_deriv ?_
    rw [Pi.sub_apply, term]
    push_cast
    generalize (oddFact N:ℝ)/2^(N+1)*t⁻¹^(2*N+1) = T
    generalize (-1:ℝ)^N = c at *
    generalize exp (-t^2) = G
    generalize series N t = S
    generalize mills 2 t = M
    linear_combination (G*(2*t*T))*one
  have mono : MonotoneOn (fun t => (-1:ℝ)^N*(exp (-t^2)*(series N t - mills 2 t))) (Set.Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x)
      (fun t ht => (d (hx.trans_le ht)).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_ <;>
      rw [interior_Ici] at ht <;> have t0 : 0 < t := hx.trans ht
    · exact (d t0).differentiableAt.differentiableWithinAt
    · rw [(d t0).deriv]
      have := exp_pos (-t^2)
      positivity
  have lim : Tendsto (fun t => (-1:ℝ)^N*(exp (-t^2)*(series N t - mills 2 t))) atTop (𝓝 0) := by
    have g : Tendsto (fun t : ℝ => exp (-t^2)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h := ((g.mul (series_tendsto N)).sub (erfc_tendsto.const_mul ((2/√π)⁻¹))).const_mul ((-1:ℝ)^N)
    rw [mul_zero, mul_zero, _root_.sub_zero, mul_zero] at h
    refine h.congr fun t => ?_
    have m : (2/√π)⁻¹*erfc t = exp (-t^2)*mills 2 t := by
      rw [erfc_mills, ← mul_assoc, inv_mul_cancel₀ q0.ne', one_mul, show -(2*t^2)/2 = -t^2 by ring]
    rw [m]; ring
  have low : (-1:ℝ)^N*(exp (-x^2)*(series N x - mills 2 x)) ≤ 0 := ge_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop x] with t ht
    exact mono Set.self_mem_Ici ht ht)
  have G := exp_pos (-x^2)
  by_contra c
  have c := not_le.mp c
  have : 0 < exp (-x^2)*(-((-1)^N*(mills 2 x - series N x))) := mul_pos G (by linarith)
  linarith [show exp (-x^2)*(-((-1)^N*(mills 2 x - series N x))) = (-1:ℝ)^N*(exp (-x^2)*(series N x - mills 2 x)) by ring]

/-- **The error of a partial sum is at most the next term.** -/
theorem series_near (N : ℕ) {x : ℝ} (hx : 0 < x) : |mills 2 x - series N x| ≤ oddFact N/2^(N+1)*x⁻¹^(2*N+1) := by
  have a := series_side N hx
  have b := series_side (N+1) hx
  rw [series_succ, term, pow_succ] at b
  have one : (-1:ℝ)^N*(-1)^N = 1 := by rw [← mul_pow]; norm_num
  have m : |(-1:ℝ)^N| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have T0 : 0 ≤ (oddFact N:ℝ)/2^(N+1)*x⁻¹^(2*N+1) := by positivity
  rw [← one_mul (|mills 2 x - series N x|), ← m, ← abs_mul, abs_of_nonneg a]
  generalize (oddFact N:ℝ)/2^(N+1)*x⁻¹^(2*N+1) = T at *
  generalize (-1:ℝ)^N = c at *
  have e : c*-1*(mills 2 x - (series N x + c*T)) = -(c*(mills 2 x - series N x)) + c*c*T := by ring
  rw [e, one] at b
  linarith

/-! ### The cells up to 10 -/

/-- `mills 2` at `±x`. -/
noncomputable def side (neg : Bool) (x : ℝ) : ℝ := mills 2 (cond neg (-x) x)
/-- `erfcx` at `±x`. -/
noncomputable def value (neg : Bool) (x : ℝ) : ℝ := erfcx (cond neg (-x) x)

theorem value_at {neg : Bool} {x y : ℝ} (h : x = cond neg (-y) y) : erfcx x = value neg y := by unfold value; rw [h]

theorem value_side (neg : Bool) (x : ℝ) : value neg x = 2/√π*side neg x := erfcx_mills _

theorem hasDerivAt_side (neg : Bool) (x : ℝ) : HasDerivAt (side neg) (2*x*side neg x + cond neg 1 (-1)) x := by
  cases neg
  · refine (hasDerivAt_mills (c := 2) (by norm_num) x).congr_deriv ?_
    simp only [side, Bool.cond_false]; push_cast; ring
  · refine ((hasDerivAt_mills (c := 2) (by norm_num) (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_
    simp only [side, Bool.cond_true]; push_cast; ring

theorem mills_neg (x : ℝ) : mills 2 (-x) = √π*exp (x^2) - mills 2 x := by
  have s : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h (y : ℝ) : mills 2 y = √π/2*erfcx y := by rw [erfcx_mills]; field_simp
  rw [h, h, erfcx, erfcx, erfc_neg, neg_sq]; ring

/-- The table of the Gaussian at a point. -/
theorem gauss_point {i : ℕ} (hi : i ≤ 320) :
    ∃ ρ : ℝ, |ρ - 1| ≤ 1/2^84 ∧ (gaussAt 2 i).1/2^(110+(gaussAt 2 i).2)*exp ((i/32:ℝ)^2) = ρ ∧
      (2:ℝ)^110 ≤ (gaussAt 2 i).1 ∧ ((gaussAt 2 i).1:ℝ) ≤ 2^111 := by
  have R := gaussAt_near (.inr rfl) i (show i ≤ topOf 2 from hi.trans (by decide))
  have i5 : (i:ℝ) ≤ 320 := by exact_mod_cast hi
  have small : (i:ℝ)/2^93 ≤ 1/2^84 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine ⟨_, R.trans small, ?_, ?_⟩
  · congr 2; push_cast; ring
  rcases Nat.eq_zero_or_pos i with rfl | i1
  · rw [gauss_start 2 (.inr rfl)]; push_cast; norm_num
  · have g := (ratio_near (.inr rfl) (show i-1 < topOf 2 by have : topOf 2 = 416 := rfl; omega)).1
    have g1 := g.a1
    have g0 := g.a0
    rw [Nat.sub_add_cancel i1] at g1 g0
    exact ⟨by exact_mod_cast g0, by exact_mod_cast g1⟩

/-- The exponential at a point, in units of the power of two of the table. -/
theorem exp_point {i : ℕ} (hi : i ≤ 320) :
    0.49*2^(gaussAt 2 i).2 ≤ exp ((i/32:ℝ)^2) ∧ exp ((i/32:ℝ)^2) ≤ 1.01*2^(gaussAt 2 i).2 := by
  obtain ⟨ρ, h, e, a0, a1⟩ := gauss_point hi
  have h := abs_le.mp h
  have X0 := exp_pos ((i/32:ℝ)^2)
  rw [pow_add] at e
  generalize exp ((i/32:ℝ)^2) = X at *
  generalize ((gaussAt 2 i).1:ℝ) = a at *
  have E0 : (0:ℝ) < 2^(gaussAt 2 i).2 := by positivity
  generalize (2:ℝ)^(gaussAt 2 i).2 = E at *
  have e : a*X = ρ*(2^110*E) := by rw [← e]; field_simp
  have b1 : 2^110*X ≤ a*X := by gcongr
  have b2 : a*X ≤ 2^111*X := by gcongr
  norm_num at h
  constructor
  · have : 0.99*(2^110*E) ≤ ρ*(2^110*E) := mul_le_mul_of_nonneg_right (by linarith [h.1]) (by positivity)
    norm_num at *; linarith
  · have : ρ*(2^110*E) ≤ 1.01*(2^110*E) := mul_le_mul_of_nonneg_right (by linarith [h.2]) (by positivity)
    norm_num at *; linarith

/-- The quotient of the table is near `√π*X`. -/
theorem left_real {N E K p X ρ s c : ℝ} (cs : c*s = 2) (c1 : 1.12 ≤ c) (c2 : c ≤ 1.15) (k : |c - K| ≤ 1/2^97)
    (h : |ρ - 1| ≤ 1/2^84) (e : p*X = ρ*E) (p1 : 1 ≤ p) (p2 : p ≤ 2) (E0 : 1 ≤ E) (s0 : 0 < s)
    (f1 : N/2^110*(K*p) ≤ 2*E) (f2 : 2*E ≤ N/2^110*(K*p) + K*p/2^110) : |N/2^110 - s*X| ≤ E/2^83 := by
  generalize N/2^110 = n at *
  have k' := abs_le.mp k
  have h' := abs_le.mp h
  have s2 : s ≤ 1.8 := by nlinarith
  have K1 : 1.11 ≤ K := by norm_num at *; linarith
  have K2 : K ≤ 1.2 := by norm_num at *; linarith
  have kp : 1.11 ≤ K*p := le_trans (by norm_num) (mul_le_mul K1 p1 (by norm_num) (by linarith))
  have kp2 : K*p ≤ 1.2*2 := mul_le_mul K2 p2 (by linarith) (by norm_num)
  have id : K*p*(n - s*X) = (n*(K*p) - 2*E) + 2*(1-ρ)*E + s*(c-K)*ρ*E := by
    linear_combination (-(s*K))*e - (ρ*E)*cs
  have b1 : |n*(K*p) - 2*E| ≤ 3/2^110 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have b2 : |2*(1-ρ)*E| ≤ 2*(1/2^84)*E := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < E), abs_mul, abs_of_pos (two_pos), abs_sub_comm]; gcongr
  have b3 : |s*(c-K)*ρ*E| ≤ 1.8*(1/2^97)*1.01*E := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < E)]
    refine mul_le_mul_of_nonneg_right (mul_le_abs (mul_le_abs (by rw [abs_of_pos s0]; exact s2) k) ?_) (by linarith)
    rw [abs_le]; constructor <;> norm_num at * <;> linarith [h'.1, h'.2]
  have t1 := abs_add_le (n*(K*p) - 2*E + 2*(1-ρ)*E) (s*(c-K)*ρ*E)
  have t2 := abs_add_le (n*(K*p) - 2*E) (2*(1-ρ)*E)
  rw [← id, abs_mul, abs_of_pos (by linarith : 0 < K*p)] at t1
  have low : 1.11 * |n - s*X| ≤ K*p * |n - s*X| := mul_le_mul_of_nonneg_right kp (abs_nonneg _)
  norm_num [-abs_nonneg] at *
  linarith

theorem point_near (neg : Bool) {i : ℕ} (hi : i ≤ 320) :
    |(pointAt neg i:ℝ)/2^110 - side neg (i/32)| ≤ 2^(shiftAt neg i)/2^83 := by
  have r := (ratio_near (.inr rfl) (show i < topOf 2 from lt_of_le_of_lt hi (by decide))).2 (hi.trans (by decide))
  cases neg
  · simp only [pointAt, side, shiftAt, Bool.cond_false, pow_zero]
    rw [abs_sub_comm, Int.cast_natCast]
    exact r.trans (by norm_num)
  simp only [pointAt, side, shiftAt, Bool.cond_true]
  obtain ⟨ρ, h, e, a0, a1⟩ := gauss_point hi
  have s0 := sqrt_pos.mpr pi_pos
  have q : 2/√π*√π = 2 := by field_simp
  have E1 : (1:ℝ) ≤ 2^(gaussAt 2 i).2 := one_le_pow₀ (by norm_num)
  have kp : 0 < kappa*(gaussAt 2 i).1 := by
    refine Nat.mul_pos (by decide) (Nat.pos_of_ne_zero fun z => ?_)
    rw [z] at a0; norm_num at a0
  have fl := Nat.div_mul_le_self (2^(319+(gaussAt 2 i).2)) (kappa*(gaussAt 2 i).1)
  have fl' := (Nat.lt_div_mul_add (a := 2^(319+(gaussAt 2 i).2)) kp).le
  have fl : (((2^(319+(gaussAt 2 i).2)/(kappa*(gaussAt 2 i).1) : ℕ)) : ℝ)*(kappa*(gaussAt 2 i).1) ≤ 2^319*2^(gaussAt 2 i).2 := by
    rw [← pow_add]; exact_mod_cast fl
  have fl' : (2:ℝ)^319*2^(gaussAt 2 i).2 ≤
      ((2^(319+(gaussAt 2 i).2)/(kappa*(gaussAt 2 i).1) : ℕ) : ℝ)*(kappa*(gaussAt 2 i).1) + kappa*(gaussAt 2 i).1 := by
    rw [← pow_add]; exact_mod_cast fl'
  rw [mills_neg, leftAt, show (2:ℝ)^((gaussAt 2 i).2+1) = 2^(gaussAt 2 i).2*2 from pow_succ _ _, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  generalize ((2^(319+(gaussAt 2 i).2)/(kappa*(gaussAt 2 i).1) : ℕ) : ℝ) = N at *
  have k : (kappa:ℝ)*(gaussAt 2 i).1 = kappa/2^98*((gaussAt 2 i).1/2^110)*2^208 := by
    rw [show (2:ℝ)^208 = 2^98*2^110 by norm_num]; field_simp
  rw [k] at fl fl'
  rw [pow_add] at e
  have p1 : 1 ≤ ((gaussAt 2 i).1:ℝ)/2^110 := by rw [le_div_iff₀ (by positivity)]; linarith
  have p2 : ((gaussAt 2 i).1:ℝ)/2^110 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; refine a1.trans (le_of_eq ?_); norm_num
  have e : (gaussAt 2 i).1/2^110*exp ((i/32:ℝ)^2) = ρ*2^(gaussAt 2 i).2 := by rw [← e]; field_simp
  generalize ((gaussAt 2 i).1:ℝ)/2^110 = p at *
  generalize (2:ℝ)^(gaussAt 2 i).2 = E at *
  have L := left_real (N := N) (E := E) q factor_ge factor_le kappa_near h e p1 p2 E1 s0
    (by norm_num at *; linarith) (by norm_num at *; linarith)
  have r' := abs_le.mp r
  have L' := abs_le.mp L
  rw [sub_div, abs_le]
  norm_num at *
  constructor <;> linarith [r'.1, r'.2, L'.1, L'.2]

theorem cell_side (neg : Bool) {i : ℕ} (hi : i ≤ 320) (ok : xOk neg i = true) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (xCell neg i) t/2^110 - side neg (i/32+t/32)| ≤ 3.01*2^(shiftAt neg i)/2^83 := by
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have i5 : (i:ℝ) ≤ 320 := by exact_mod_cast hi
  have h := cell_near (f := side neg) (b := cond neg 1 (-1)) (t := t) (u := 0) (E := 1) (K := 3) (xOk_spec ok) (by linarith [exp_one_lt_d9])
    (by cases neg <;> simp only [slopeOf, Bool.cond_true, Bool.cond_false] <;> push_cast <;> norm_num)
    (fun x => by have := hasDerivAt_side neg x; push_cast; exact this) ht (by simp) (fun w hw => by
      push_cast
      have h0 := abs_le.mp ht
      have sq : (t - w)*(2*i+w+t) ≤ 2*(i+1) := by
        rw [Set.mem_uIcc] at hw
        rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
      have e : (2:ℝ)*(((i:ℝ)/2^5+t/2^5)^2-(i/2^5+w/2^5)^2)/2 = ((t - w)*(2*i+w+t))/1024 := by ring
      rw [e]; linarith)
  have c0 : ev (xCell neg i) 0 = pointAt neg i := by
    rw [ev_head, xCell, show grow 2 i 5 5 24 0 0 (pointAt neg i) (slopeOf neg) = pointAt neg i :: _ from rfl]
    simp
  have P := point_near neg hi
  rw [c0] at h
  push_cast at h
  norm_num only [zero_div, add_zero, _root_.sub_zero] at h
  have X : exp (2*(((i:ℝ)/32+t/32)^2-(i/32)^2)/2) ≤ 3 := by
    refine (exp_le_exp.mpr (?_ : _ ≤ (1:ℝ))).trans (by linarith [exp_one_lt_d9])
    have h0 := abs_le.mp ht
    nlinarith
  have E0 : (0:ℝ) < 2^(shiftAt neg i) := by positivity
  rw [show ((2:ℝ)^(31+shiftAt neg i)) = 2^31*2^(shiftAt neg i) by rw [pow_add]] at h
  generalize (2:ℝ)^(shiftAt neg i) = E at *
  have m1 := mul_le_mul X P (abs_nonneg _) (by norm_num)
  have m2 : 3*(2^31*E)/2^125 * |t| ≤ 3*(2^31*E)/2^125*1 := mul_le_mul_of_nonneg_left ht (by positivity)
  norm_num [-abs_nonneg] at *
  linarith

/-- The function on a cell, in units of the power of two of the table. -/
theorem side_bounds (neg : Bool) {i : ℕ} (hi : i ≤ 320) {t : ℝ} (ht : |t| ≤ 1) (x0 : (0:ℝ) ≤ i/32+t/32) :
    1/25*2^(shiftAt neg i) ≤ side neg (i/32+t/32) ∧ side neg (i/32+t/32) ≤ 6*2^(shiftAt neg i) := by
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have i5 : (i:ℝ) ≤ 320 := by exact_mod_cast hi
  have h0 := abs_le.mp ht
  cases neg
  · simp only [side, shiftAt, Bool.cond_false, pow_zero, mul_one]
    refine ⟨?_, (mills_two (by norm_num) x0).trans (by norm_num)⟩
    rcases x0.eq_or_lt with z | z
    · rw [← z]
      have := (mills_anti (c := 2) (by norm_num)) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
      exact le_trans ((by norm_num : (1:ℝ)/25 ≤ 1/23).trans (mills_low one_pos (by norm_num))) this
    · exact le_trans (by norm_num) (mills_low z (by linarith))
  obtain ⟨a, b⟩ := exp_point hi
  simp only [side, shiftAt, Bool.cond_true]
  rw [mills_neg, pow_succ]
  have m0 := mills_pos (c := 2) (by norm_num) (i/32+t/32)
  have s1 : (1.7:ℝ) ≤ √π := le_sqrt_of_sq_le (by norm_num; linarith [pi_gt_three])
  have s2 : √π ≤ (1.8:ℝ) := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith [pi_lt_d2]
  have m1 : mills 2 (i/32+t/32) ≤ √π/2*exp ((i/32+t/32:ℝ)^2) := by
    have h : mills 2 (i/32+t/32) = √π/2*erfcx (i/32+t/32) := by
      have s : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      rw [erfcx_mills]; field_simp
    rw [h, erfcx]
    have c : erfc (i/32+t/32) ≤ 1 := by
      have := erf_strictMono.monotone x0
      rw [erf_zero] at this; unfold erfc; linarith
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos _).le c) (by positivity)
  have E : exp ((i/32+t/32:ℝ)^2) = exp ((i/32:ℝ)^2)*exp (t*(2*i+t)/1024) := by rw [← exp_add]; congr 1; ring
  have u : exp (t*(2*i+t)/1024) ≤ 3 := (exp_le_exp.mpr (by nlinarith : _ ≤ (1:ℝ))).trans (by linarith [exp_one_lt_d9])
  have l : 1/3 ≤ exp (t*(2*i+t)/1024) := by
    refine le_trans ?_ (exp_le_exp.mpr (by nlinarith : -1 ≤ t*(2*i+t)/1024))
    rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
  rw [E] at m1 ⊢
  have X0 := exp_pos ((i/32:ℝ)^2)
  generalize exp ((i/32:ℝ)^2) = X at *
  generalize exp (t*(2*i+t)/1024) = Y at *
  have E0 : (0:ℝ) < 2^(gaussAt 2 i).2 := by positivity
  generalize (2:ℝ)^(gaussAt 2 i).2 = E at *
  generalize √π = s at *
  generalize mills 2 (i/32+t/32) = M at *
  have p1 : 0.49*E*(1/3) ≤ X*Y := mul_le_mul a l (by norm_num) X0.le
  have p2 : X*Y ≤ 1.01*E*3 := mul_le_mul b u (by linarith) (by positivity)
  constructor
  · have : 1.7/2*(X*Y) ≤ s/2*(X*Y) := by gcongr
    linarith
  · have : s*(X*Y) ≤ 1.8*(X*Y) := by gcongr
    linarith

/-- The polynomial of a cell, in units of the power of two of the table. -/
theorem line_side (neg : Bool) {i g m : ℕ} (hi : i ≤ 320) (hg : 5 ≤ g) (ok : xOk neg i = true)
    (m1 : i*2^(g-5) ≤ m+2^(g-5)) (m2 : m ≤ (i+1)*2^(g-5)) :
    |ev (xLine neg i g) (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(xScale g+shiftAt neg i) -
      value neg ((m:ℝ)/2^g)/2^(shiftAt neg i)| ≤ 1/2^80 ∧ 1/25 ≤ value neg ((m:ℝ)/2^g)/2^(shiftAt neg i) := by
  have G : (0:ℝ) < 2^(g-5) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(g-5) := ⟨_, rfl⟩
  have t1 : |t| ≤ 1 := by
    have m1 : (i:ℝ)*2^(g-5) ≤ m+2^(g-5) := by exact_mod_cast m1
    have m2 : (m:ℝ) ≤ (i+1)*2^(g-5) := by exact_mod_cast m2
    rw [ht, abs_le, le_div_iff₀ G, div_le_iff₀ G]; push_cast
    constructor <;> linarith
  have x : (i:ℝ)/32 + t/32 = (m:ℝ)/2^g := by
    rw [ht, show (2:ℝ)^g = 2^(g-5)*32 by rw [show (32:ℝ) = 2^5 by norm_num, ← pow_add]; congr 1; omega]
    push_cast; field_simp; ring
  have C := cell_side neg hi ok t1
  obtain ⟨B1, B2⟩ := side_bounds neg hi t1 (by rw [x]; positivity)
  rw [x] at C B1 B2
  have len : (scaled ((kappa : ℕ) : ℤ) (xCell neg i)).length ≤ 24+1 := by
    rw [scaled_length, xCell, grow_length]
  have e : ev (xLine neg i g) (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(xScale g+shiftAt neg i) =
      kappa/2^98*(ev (xCell neg i) t/2^110)/2^(shiftAt neg i) := by
    rw [xLine, ev_line _ _ _ _ len, ev_scaled, ← ht, xScale, mul_comm 24, pow_add, pow_add, Int.cast_natCast]
    rw [show (2:ℝ)^208 = 2^98*2^110 by norm_num]; field_simp
  have E0 : (0:ℝ) < 2^(shiftAt neg i) := by positivity
  have K := kappa_near
  have q1 := factor_ge
  have q2 := factor_le
  rw [e, value_side]
  generalize (2:ℝ)^(shiftAt neg i) = E at *
  generalize ev (xCell neg i) t/2^110 = c at *
  generalize side neg ((m:ℝ)/2^g) = s at *
  generalize (kappa:ℝ)/2^98 = k at *
  generalize 2/√π = q at *
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) B1
  constructor
  · rw [← sub_div, abs_div, abs_of_pos E0, div_le_iff₀ E0, show k*c - q*s = k*(c-s) + -((q-k)*s) by ring]
    have k' := abs_le.mp K
    have a1 : |k*(c-s)| ≤ 1.2*(3.01*E/2^83) :=
      mul_le_abs (by rw [abs_le]; constructor <;> norm_num at * <;> linarith) C
    have a2 : |(q-k)*s| ≤ 1/2^97*(6*E) := mul_le_abs K (by rw [abs_of_pos s0]; exact B2)
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add a1 a2).trans ?_
    norm_num; linarith
  · rw [le_div_iff₀ E0]
    have : 1.12*s ≤ q*s := mul_le_mul_of_nonneg_right q1 s0.le
    linarith

/-! ### Patches -/

/-- The room that a piece leaves for a relative error, with a small part `d` of it for the polynomial. -/
theorem need_room {eps U g S : ℕ} {A : ℤ} {f e1 d : ℝ} (hw : 12+g ≤ U) (n0 : f ≤ A/2^U + e1)
    (h : e1 + eps/2^48*e1 ≤ d/2^48*f + S/2^(60+g)) :
    e1 + (eps-d)/2^48*f ≤ ((needOf eps U g A + S : ℕ) : ℝ)/2^(60+g) := by
  have A1 : (A:ℝ) ≤ A.toNat := by exact_mod_cast Int.self_le_toNat A
  have W : (2:ℝ)^U = 2^(U-12-g)*2^(12+g) := by rw [← pow_add]; congr 1; omega
  have fl := Nat.lt_div_mul_add (a := eps*A.toNat) (b := 2^(U-12-g)) (by positivity)
  have fl : (eps:ℝ)*A.toNat ≤ ((eps*A.toNat/2^(U-12-g) : ℕ) : ℝ)*2^(U-12-g) + 2^(U-12-g) := by exact_mod_cast fl.le
  unfold needOf
  push_cast at fl ⊢
  generalize ((eps*A.toNat/2^(U-12-g) : ℕ) : ℝ) = N0 at *
  have T : (0:ℝ) < 2^(U-12-g) := by positivity
  have T2 : (0:ℝ) < 2^(12+g) := by positivity
  have k : (eps:ℝ)*(A/2^U) ≤ (N0+1)/2^(12+g) := by
    rw [W, mul_div_assoc', div_le_div_iff₀ (by positivity) T2]
    have : (eps:ℝ)*A ≤ (N0+1)*2^(U-12-g) := by
      have : (eps:ℝ)*A ≤ eps*A.toNat := by gcongr
      linarith
    calc (eps:ℝ)*A*2^(12+g) ≤ (N0+1)*2^(U-12-g)*2^(12+g) := by gcongr
      _ = _ := by ring
  have s : (2:ℝ)^(60+g) = 2^48*2^(12+g) := by rw [← pow_add]; congr 1; omega
  rw [s] at h ⊢
  generalize (2:ℝ)^(12+g) = G at *
  have k2 : eps/2^48*f ≤ (N0+1)/(2^48*G) + eps/2^48*e1 := by
    calc eps/2^48*f ≤ eps/2^48*(A/2^U + e1) := by gcongr
      _ = (eps*(A/2^U))/2^48 + eps/2^48*e1 := by ring
      _ ≤ (N0+1)/G/2^48 + eps/2^48*e1 := by gcongr
      _ = _ := by rw [div_div, mul_comm G]
  calc e1 + (eps-d)/2^48*f = (e1 - d/2^48*f) + eps/2^48*f := by ring
    _ ≤ (S/(2^48*G) - eps/2^48*e1) + ((N0+1)/(2^48*G) + eps/2^48*e1) := add_le_add (by linarith) k2
    _ = (N0+1+S)/(2^48*G) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem erfcx_anti {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : erfcx y ≤ erfcx x := by
  rw [erfcx_mills, erfcx_mills]
  exact mul_le_mul_of_nonneg_left (mills_anti (c := 2) (by norm_num) (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (h0.trans h)) h) factor_pos.le

theorem erfcx_neg (x : ℝ) : erfcx (-x) = 2*exp (x^2) - erfcx x := by
  rw [erfcx, erfcx, erfc_neg, neg_sq]; ring

theorem value_neg_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : value true x ≤ value true y := by
  change erfcx (-x) ≤ erfcx (-y)
  rw [erfcx_neg, erfcx_neg]
  have := erfcx_anti h0 h
  have : exp (x^2) ≤ exp (y^2) := exp_le_exp.mpr (pow_le_pow_left₀ h0 h 2)
  linarith

theorem value_pos (neg : Bool) (x : ℝ) : 0 < value neg x := erfcx_pos _

/-- The errors that the sweeps admit. Near 0 they are relative to the argument. -/
def Admits (neg : Bool) (b g e : ℕ) (x V : ℝ) : Prop :=
  (b = 0 ∧ |V - value neg x| ≤ cond neg 2 1*(((sideErr neg g : ℕ) - 256)*x/2^60)) ∨
  (b ≠ 0 ∧ |V - value neg x| ≤ ((epsOf neg b e : ℕ) - 1/2^10)/2^48*value neg x)

theorem eps_top (neg : Bool) {b e : ℕ} (he : e ≤ 7) : epsOf neg b e ≤ 2^10 := by
  have : 2^e ≤ 2^7 := Nat.pow_le_pow_right (by decide) he
  unfold epsOf
  split <;> cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-- The exact value at a listed input. -/
theorem line_value (neg : Bool) {i g m : ℕ} (hi : i ≤ 320) (hg : 5 ≤ g) (ok : xOk neg i = true)
    (m1 : i*2^(g-5) ≤ m+2^(g-5)) (m2 : m ≤ (i+1)*2^(g-5)) :
    |value neg ((m:ℝ)/2^g) - (eval (xLine neg i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ)/2^(xScale g)| ≤
      (((2^(xScale g+shiftAt neg i-78) : ℕ) : ℤ) : ℝ)/2^(xScale g) := by
  have h := (line_side neg hi hg ok m1 m2).1
  rw [ev_int] at h
  generalize (eval (xLine neg i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ) = S at *
  have T : (2:ℝ)^(xScale g)*2^(shiftAt neg i) = 2^(xScale g+shiftAt neg i-78)*2^78 := by
    rw [← pow_add, ← pow_add]; congr 1; unfold xScale; omega
  have E : (0:ℝ) < 2^(shiftAt neg i) := by positivity
  have U : (0:ℝ) < 2^(xScale g) := by positivity
  rw [pow_add, abs_sub_comm, ← div_div, ← sub_div, abs_div, abs_of_pos E, div_le_iff₀ E, abs_sub_comm] at h
  rw [abs_sub_comm] at h
  refine h.trans ?_
  push_cast
  rw [le_div_iff₀ U]
  calc (1:ℝ)/2^80*2^(shiftAt neg i)*2^(xScale g) = 1/2^80*(2^(xScale g)*2^(shiftAt neg i)) := by ring
    _ = 1/2^2*2^(xScale g+shiftAt neg i-78) := by rw [T]; ring
    _ ≤ 1*2^(xScale g+shiftAt neg i-78) := by gcongr; norm_num
    _ = _ := one_mul _

/-- **The inputs of a patch.** -/
theorem near_patch {neg : Bool} {b g : ℕ} {p : Patch} (g1 : 20 ≤ g) (g2 : g ≤ 49) {tk : Many} (ts : tk.Sound)
    (C : xClear tk neg b g p = true) (hi : p.i ≤ 320)
    {hard : List W} {code : W → (W → Bool) → Bool} (R : xRuns neg g hard code p = true) {m : ℕ} (m0 : 2^23 ≤ m)
    (m1 : p.first ≤ m) (m2 : m < p.last) (soft : wordOf g m ∉ hard) {y : W}
    (sound : ∀ k : W → Bool, code (wordOf g m) k = true → k y = true) {V : ℝ} (N : Nearest V y)
    (hV : Admits neg b g p.e ((m:ℝ)/2^g) V) : Nearest (value neg ((m:ℝ)/2^g)) y := by
  obtain ⟨e7, -, i1, i2, cover, okc, ok⟩ := xClear_spec ts C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  by_cases skip : m ∈ u.band.skip
  · exact inside_nearest (sound _ (xRuns_spec R hu skip uh soft)) (line_value neg hi (by omega) okc (by omega) (by omega))
  have E : (0:ℝ) < 2^(shiftAt neg p.i) := by positivity
  have back (v : ℝ) : (2:ℝ)^((shiftAt neg p.i : ℕ) : ℤ)*(v/2^(shiftAt neg p.i)) = v := by
    rw [zpow_natCast]; field_simp
  have near (k : ℕ) (k1 : u.band.lo ≤ k) (k2 : k < u.band.lo+u.band.n) :=
    line_side neg (m := k) hi (by omega : 5 ≤ g) okc (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have order {i j : ℕ} (ij : i ≤ j) : (0:ℝ) ≤ (i:ℝ)/2^g ∧ (i:ℝ)/2^g ≤ (j:ℝ)/2^g := by
    have : (i:ℝ) ≤ j := by exact_mod_cast ij
    exact ⟨by positivity, by gcongr⟩
  have le_last : m ≤ u.band.last := by unfold Band.last; omega
  -- The values in a piece lie between the values at its ends.
  have mono : (value neg ((u.band.lo:ℝ)/2^g)/2^(shiftAt neg p.i) ≤ value neg ((m:ℝ)/2^g)/2^(shiftAt neg p.i) ∧
      value neg ((m:ℝ)/2^g)/2^(shiftAt neg p.i) ≤ value neg ((u.band.last:ℝ)/2^g)/2^(shiftAt neg p.i)) ∨
      (value neg ((u.band.last:ℝ)/2^g)/2^(shiftAt neg p.i) ≤ value neg ((m:ℝ)/2^g)/2^(shiftAt neg p.i) ∧
      value neg ((m:ℝ)/2^g)/2^(shiftAt neg p.i) ≤ value neg ((u.band.lo:ℝ)/2^g)/2^(shiftAt neg p.i)) := by
    have a := order ul
    have b := order le_last
    cases neg
    · exact .inr ⟨div_le_div_of_nonneg_right (erfcx_anti b.1 b.2) E.le, div_le_div_of_nonneg_right (erfcx_anti a.1 a.2) E.le⟩
    · exact .inl ⟨div_le_div_of_nonneg_right (value_neg_mono a.1 a.2) E.le, div_le_div_of_nonneg_right (value_neg_mono b.1 b.2) E.le⟩
  rw [← back V] at N
  rw [← back (value neg _)]
  rcases hV with ⟨rfl, hV⟩ | ⟨b0, hV⟩
  · -- Near 0.
    have need : needAt neg 0 g p.e (xScale g+shiftAt neg p.i) (xLine neg p.i g) ((p.i*2^(g-5) : ℕ) : ℤ) u.band =
        sideErr neg g*(u.band.lo+u.band.n) := rfl
    rw [need] at ok
    have s : (256:ℝ) ≤ (sideErr neg g : ℕ) := by
      have : 256 ≤ sideErr neg g := by
        unfold sideErr; cases neg <;> cases Nat.beq g 28 <;> simp only [Bool.cond_true, Bool.cond_false] <;> decide
      exact_mod_cast this
    have two : (cond neg 2 1 : ℝ) ≤ 2^(shiftAt neg p.i) := by
      cases neg
      · simp [shiftAt]
      · simp only [shiftAt, Bool.cond_true]
        calc (2:ℝ) = 2^1 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have mb : (m:ℝ) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ) := by exact_mod_cast uh.le
    have m0 : (2:ℝ)^23 ≤ ((u.band.lo+u.band.n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2^23 ≤ u.band.lo+u.band.n)
    refine fine_nearest ok (f := fun k => value neg ((k:ℝ)/2^g)/2^(shiftAt neg p.i)) (e1 := 1/2^80)
      (e2 := ((sideErr neg g : ℕ) - 256)*((u.band.lo+u.band.n : ℕ) : ℝ)/2^(60+g))
      (fun k k1 k2 => (near k k1 k2).1) ?_ ul uh skip mono ?_ N
    · rw [ug, Nat.cast_mul]
      generalize ((u.band.lo+u.band.n : ℕ) : ℝ) = B at *
      have : 1/2^80 ≤ 256*B/2^(60+g) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc 1*(2:ℝ)^(60+g) ≤ 1*2^(60+49) := by gcongr; norm_num
          _ ≤ 256*2^23*2^80 := by norm_num
          _ ≤ 256*B*2^80 := by gcongr
      calc 1/2^80 + ((sideErr neg g : ℕ) - 256)*B/2^(60+g) ≤ 256*B/2^(60+g) + ((sideErr neg g : ℕ) - 256)*B/2^(60+g) := by linarith
        _ = _ := by ring
    · rw [← sub_div, abs_div, abs_of_pos E, div_le_iff₀ E]
      refine hV.trans ?_
      have c0 : (0:ℝ) ≤ cond neg 2 1 := by cases neg <;> norm_num
      calc (cond neg 2 1 : ℝ)*(((sideErr neg g : ℕ) - 256)*((m:ℝ)/2^g)/2^60) ≤
          2^(shiftAt neg p.i)*(((sideErr neg g : ℕ) - 256)*(((u.band.lo+u.band.n : ℕ) : ℝ)/2^g)/2^60) := by
            have : (0:ℝ) ≤ (sideErr neg g : ℕ) - 256 := by linarith
            gcongr
        _ = _ := by rw [pow_add]; field_simp
  · obtain ⟨z, hz⟩ : ∃ z : ℕ, z = cond neg u.band.last u.band.lo := ⟨_, rfl⟩
    have need : needAt neg b g p.e (xScale g+shiftAt neg p.i) (xLine neg p.i g) ((p.i*2^(g-5) : ℕ) : ℤ) u.band =
        needOf (epsOf neg b p.e) (xScale g+shiftAt neg p.i) g (eval (xLine neg p.i g) ((z:ℤ)-((p.i*2^(g-5) : ℕ) : ℤ))) + 0 := by
      rw [needAt, show Nat.beq b 0 = false from by cases b; exacts [absurd rfl b0, rfl], Bool.cond_false, hz, Nat.add_zero]
    rw [need] at ok
    have z1 : u.band.lo ≤ z ∧ z < u.band.lo+u.band.n := by
      rw [hz]; cases neg <;> simp only [Bool.cond_true, Bool.cond_false, Band.last] <;> omega
    have big : value neg ((m:ℝ)/2^g)/2^(shiftAt neg p.i) ≤ value neg ((z:ℝ)/2^g)/2^(shiftAt neg p.i) := by
      rw [hz]
      have a := order ul
      have b := order le_last
      cases neg
      · exact div_le_div_of_nonneg_right (erfcx_anti a.1 a.2) E.le
      · exact div_le_div_of_nonneg_right (value_neg_mono b.1 b.2) E.le
    obtain ⟨n0, low⟩ := near z z1.1 z1.2
    rw [ev_int] at n0
    have top := eps_top neg (b := b) e7
    have top : ((epsOf neg b p.e : ℕ) : ℝ) ≤ 2^10 := by exact_mod_cast top
    have pos : 1 ≤ epsOf neg b p.e := by
      unfold epsOf; split <;> cases neg <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    have pos : (1:ℝ) ≤ (epsOf neg b p.e : ℕ) := by exact_mod_cast pos
    refine fine_nearest ok (f := fun k => value neg ((k:ℝ)/2^g)/2^(shiftAt neg p.i)) (e1 := 1/2^80)
      (e2 := ((epsOf neg b p.e : ℕ) - 1/2^10)/2^48*(value neg ((z:ℝ)/2^g)/2^(shiftAt neg p.i)))
      (fun k k1 k2 => (near k k1 k2).1) ?_ ul uh skip mono ?_ N
    · rw [ug]
      refine need_room (by unfold xScale; omega) (by linarith [(abs_le.mp n0).1]) ?_
      generalize value neg ((z:ℝ)/2^g)/2^(shiftAt neg p.i) = f at *
      have : ((epsOf neg b p.e : ℕ) : ℝ)/2^48*(1/2^80) ≤ 2^10/2^48*(1/2^80) := by gcongr
      have : (0:ℝ) ≤ ((0:ℕ) : ℝ)/2^(60+g) := by positivity
      norm_num at *; linarith
    · rw [← sub_div, abs_div, abs_of_pos E, div_le_iff₀ E]
      refine hV.trans ?_
      rw [div_le_div_iff_of_pos_right E] at big
      have : (0:ℝ) ≤ ((epsOf neg b p.e : ℕ) - 1/2^10)/2^48 := by
        exact div_nonneg (by linarith [(by norm_num : (1:ℝ)/2^10 ≤ 1)]) (by positivity)
      calc ((epsOf neg b p.e : ℕ) - 1/2^10)/2^48*value neg ((m:ℝ)/2^g) ≤
          ((epsOf neg b p.e : ℕ) - 1/2^10)/2^48*value neg ((z:ℝ)/2^g) := by gcongr
        _ = _ := by field_simp

/-! ### The exponential of the square -/

theorem sq_valid {a : W} {e : ℕ} (fa : finite a) (a0 : 1/2^30 ≤ real a) (he : e ≤ 7) (h : real a^2 ≤ 2^e*(1-1/2^24)) :
    Exp.Valid (asif_df_2prod a a) e ∧ dv (asif_df_2prod a a) = real a^2 := by
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have E0 : (0:ℝ) < 2^e := by positivity
  have a00 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨f2, -⟩ := mul_real fa fa (by
    rw [← pow_two, abs_of_nonneg (by positivity)]; norm_num at *; linarith)
  obtain ⟨o, ev⟩ := Asin.prod_ok fa fa f2 (le_trans (by norm_num) a0) (le_trans (by norm_num) a0)
  generalize asif_df_2prod a a = q at *
  have os := o.small
  have sq : 0 < real a^2 := by positivity
  have d : dv q = real q.hi + real q.lo := rfl
  rw [← pow_two] at ev
  have n (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
  refine ⟨⟨o.hi, o.lo, ?_, he, ?_⟩, ev⟩
  · have s := o.small
    rw [n, n, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at s
    rw [mul_comm]
    exact_mod_cast s
  · have : |real q.hi| ≤ 2^e := by
      have := abs_le.mp os
      have h0 : 0 < real q.hi := by
        by_contra c
        have c := not_lt.mp c
        rw [abs_of_nonpos c] at this
        norm_num at *; linarith
      rw [abs_of_pos h0] at this ⊢
      have k : real q.hi*(1-1/2^24) ≤ 2^e*(1-1/2^24) := by norm_num at *; linarith
      exact le_of_mul_le_mul_right k (by norm_num)
    rw [n, div_le_iff₀ (by positivity), ← pow_add, add_comm] at this
    exact_mod_cast this

theorem square_size {g m e : ℕ} (m2 : m < 2^24) (size : (m+1)^2 ≤ 2^(e+2*g)) : ((m:ℝ)/2^g)^2 ≤ 2^e*(1-1/2^24) := by
  have k : m^2*2^24 ≤ (m+1)^2*(2^24-1) := by
    have : m*m ≤ 2^24*m := Nat.mul_le_mul_right m m2.le
    ring_nf at this ⊢; omega
  have k : m^2*2^24 ≤ 2^(e+2*g)*(2^24-1) := k.trans (Nat.mul_le_mul_right _ size)
  have k : (m:ℝ)^2*2^24 ≤ 2^e*(2^g)^2*(2^24-1) := by
    have : ((m^2*2^24 : ℕ) : ℝ) ≤ ((2^(e+2*g)*(2^24-1) : ℕ) : ℝ) := by exact_mod_cast k
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by norm_num)] at this
    push_cast at this
    rw [pow_add, mul_comm 2 g, pow_mul] at this
    norm_num at this ⊢; linarith
  rw [div_pow, div_le_iff₀ (by positivity)]
  norm_num at *; linarith

/-- `p*exp (a^2)`, rounded. -/
theorem prod_core {p : DF} {a : W} {e : ℕ} {y η : ℝ} (fa : finite a) (a0 : 1/2^30 ≤ real a) (he : e ≤ 7)
    (h : real a^2 ≤ 2^e*(1-1/2^24)) (op : Ok p) (hp : |dv p - y| ≤ η/2^48*y) (η0 : 0 ≤ η) (η1 : η ≤ 2^10)
    (y0 : 1/2^10 ≤ y) (y1 : y ≤ 197/100) :
    ∃ V, Nearest V (prodOut p a) ∧ |V - exp (real a^2)*y| ≤ (η+(24+5*2^e))/2^48*(exp (real a^2)*y) := by
  obtain ⟨va, ve⟩ := sq_valid fa a0 he h
  obtain ⟨n, near, k1, -⟩ := tail_product va op hp η0 η1 y0 y1
  rw [ve, mul_comm y, add_assoc] at near
  exact ⟨_, n _ (by omega) (by omega), near⟩

/-! ### Below 3/2 -/

theorem erf_half' : erf (1/2) ≤ 521/1000 := by
  have e := (abs_le.mp (AsIfReal.Erff.exact_near (g := 1) (m := 1) (by norm_num))).2
  have k : 1000*(((1 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((1*1 : ℕ) : ℤ)) +
      1000*((1*2^(AsIf.Erf.exactT 1-1-96) : ℕ) : ℤ) ≤ 521*((2^(AsIf.Erf.exactT 1) : ℕ) : ℤ) := by decide +kernel
  have k := (Int.cast_le (R := ℝ)).mpr k
  generalize ((1 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((1*1 : ℕ) : ℤ) = S at *
  generalize ((1*2^(AsIf.Erf.exactT 1-1-96) : ℕ) : ℤ) = R at *
  have P : (0:ℝ) < 2^(AsIf.Erf.exactT 1) := by positivity
  push_cast at k e
  generalize (2:ℝ)^(AsIf.Erf.exactT 1) = T at *
  rw [pow_one] at e
  have : (S:ℝ)/T + R/T ≤ 521/1000 := by rw [← add_div, div_le_iff₀ P]; linarith
  linarith

theorem erf_one' : erf (2/2) ≤ 843/1000 := by
  have e := (abs_le.mp (AsIfReal.Erff.exact_near (g := 1) (m := 2) (by norm_num))).2
  have k : 1000*(((2 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((2*2 : ℕ) : ℤ)) +
      1000*((2*2^(AsIf.Erf.exactT 1-1-96) : ℕ) : ℤ) ≤ 843*((2^(AsIf.Erf.exactT 1) : ℕ) : ℤ) := by decide +kernel
  have k := (Int.cast_le (R := ℝ)).mpr k
  generalize ((2 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((2*2 : ℕ) : ℤ) = S at *
  generalize ((2*2^(AsIf.Erf.exactT 1-1-96) : ℕ) : ℤ) = R at *
  have P : (0:ℝ) < 2^(AsIf.Erf.exactT 1) := by positivity
  push_cast at k e
  generalize (2:ℝ)^(AsIf.Erf.exactT 1) = T at *
  rw [pow_one] at e
  have : (S:ℝ)/T + R/T ≤ 843/1000 := by rw [← add_div, div_le_iff₀ P]; linarith
  linarith

theorem erf_three' : erf (3/2) ≤ 9662/10000 := by
  have e := (abs_le.mp (AsIfReal.Erff.exact_near (g := 1) (m := 3) (by norm_num))).2
  have k : 10000*(((3 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((3*3 : ℕ) : ℤ)) +
      10000*((3*2^(AsIf.Erf.exactT 1-1-96) : ℕ) : ℤ) ≤ 9662*((2^(AsIf.Erf.exactT 1) : ℕ) : ℤ) := by decide +kernel
  have k := (Int.cast_le (R := ℝ)).mpr k
  generalize ((3 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((3*3 : ℕ) : ℤ) = S at *
  generalize ((3*2^(AsIf.Erf.exactT 1-1-96) : ℕ) : ℤ) = R at *
  have P : (0:ℝ) < 2^(AsIf.Erf.exactT 1) := by positivity
  push_cast at k e
  generalize (2:ℝ)^(AsIf.Erf.exactT 1) = T at *
  rw [pow_one] at e
  have : (S:ℝ)/T + R/T ≤ 9662/10000 := by rw [← add_div, div_le_iff₀ P]; linarith
  linarith

theorem fin_one : finite 0x3f800000#32 := by unfold finite; decide +kernel

/-- `±erf a` as a pair, for the factor `x = ±a`. -/
theorem head_near' {neg : Bool} {a x : W} (fa : finite a) (fx : finite x) (rx : real x = cond neg (-real a) (real a))
    (x0 : 1/2^26 ≤ real a) (x1 : real a ≤ 1/2*(1-1/2^24)) :
    Fit (125/100*real a) (headProd x a) ∧ |dv (headProd x a) + sg neg*erf (real a)| ≤ real a*(30635/2^60) ∧
      1.02*real a ≤ erf (real a) ∧ erf (real a) ≤ 1.15*real a := by
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have ax : |real x| = real a := by rw [rx]; cases neg <;> simp [abs_of_pos xp]
  have sx : real x = -(sg neg*real a) := by rw [rx]; cases neg <;> simp [sg]
  obtain ⟨F, h⟩ := head_prod fa fx ax x0 x1
  have H := head_near head_ok (x := real a) xp.le (x1.trans (by norm_num))
  have H : |real a*Erf.poly headT (real a^2) - erf (real a)| ≤ real a*(1189/2^60) := by
    refine H.trans (mul_le_mul_of_nonneg_left ?_ xp.le)
    unfold headGap; norm_num
  have L := abs_le.mp (erf_linear xp.le)
  have q1 := factor_ge
  have q2 := factor_le
  refine ⟨F, ?_, ?_, ?_⟩
  · have t := abs_add_le (dv (headProd x a) - real x*Erf.poly headT (real a^2))
      (-(sg neg*(real a*Erf.poly headT (real a^2) - erf (real a))))
    rw [show dv (headProd x a) - real x*Erf.poly headT (real a^2) + -(sg neg*(real a*Erf.poly headT (real a^2) - erf (real a))) =
      dv (headProd x a) + sg neg*erf (real a) by rw [sx]; ring, abs_neg, abs_mul, sg_one, one_mul] at t
    linarith [show real a*(30635/2^60) = real a*(29446/2^60) + real a*(1189/2^60) by ring]
  · have sq : real a^2 ≤ 1/4 := by nlinarith
    have s : real a^3/3 ≤ real a*(1/12) := by
      have := mul_le_mul_of_nonneg_left sq xp.le
      linarith [show real a^3 = real a*real a^2 by ring]
    have : 2/√π*(real a - real a^3/3) ≥ 1.12*(real a*(11/12)) :=
      mul_le_mul q1 (by linarith) (by positivity) (by linarith)
    have e : 2/√π*(real a - real a^3/3) = 2/√π*real a - 2/√π*(real a^3/3) := by ring
    linarith [L.1]
  · have k : erf (real a) ≤ 2/√π*real a := by
      have d (t : ℝ) : HasDerivAt (fun t => 2/√π*t - erf t) (2/√π*(1 - exp (-t^2))) t :=
        (((hasDerivAt_id t).const_mul (2/√π)).sub (hasDerivAt_erf t)).congr_deriv (by ring)
      have m : Monotone fun t => 2/√π*t - erf t := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => by
        rw [(d t).deriv]
        have : exp (-t^2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
        exact mul_nonneg factor_pos.le (by linarith)
      have := m xp.le
      simp only [mul_zero, erf_zero, _root_.sub_zero] at this
      linarith
    exact k.trans (mul_le_mul_of_nonneg_right q2 xp.le)

/-- `erfc x` between 1/16 and 1/2. -/
theorem head_pair {neg : Bool} {a x : W} (fa : finite a) (fx : finite x) (rx : real x = cond neg (-real a) (real a))
    (x0 : 1/16 ≤ real a) (x1 : real a ≤ 1/2*(1-1/2^24)) :
    Ok (headPair x a) ∧ |dv (headPair x a) - (1 + sg neg*erf (real a))| ≤ (cond neg 7 11 - 1/2^10)/2^48*(1 + sg neg*erf (real a)) := by
  obtain ⟨F, h, l1, l2⟩ := head_near' fa fx rx (le_trans (by norm_num) x0) x1
  have half := (erf_strictMono.monotone (show real a ≤ 1/2 by linarith [show (1:ℝ)/2*(1-1/2^24) ≤ 1/2 by norm_num])).trans erf_half'
  have r1 := real_one
  unfold headPair negPair
  generalize headProd x a = P at *
  have big := F.big
  have small := F.small
  have n1 : real (fneg P.hi) = -real P.hi := real_neg _
  have n2 : real (fneg P.lo) = -real P.lo := real_neg _
  have d : dv P = real P.hi + real P.lo := rfl
  have d' : dv (DF.mk (fneg P.hi) (fneg P.lo)) = -dv P := by
    change real (fneg _) + real (fneg _) = _; rw [n1, n2, d]; ring
  have h' := abs_le.mp h
  have s' := abs_le.mp small
  -- The first word is at least `a`.
  have hi : real a ≤ |real P.hi| := by
    have : |sg neg*erf (real a)| = erf (real a) := by rw [abs_mul, sg_one, one_mul, abs_of_pos (by linarith)]
    have t := abs_add_le (dv P + sg neg*erf (real a)) (-real P.lo - real P.hi)
    rw [show dv P + sg neg*erf (real a) + (-real P.lo - real P.hi) = sg neg*erf (real a) by rw [d]; ring, this] at t
    have t2 := abs_add_le (-real P.lo) (-real P.hi)
    rw [← sub_eq_add_neg, abs_neg, abs_neg] at t2
    norm_num [-abs_nonneg] at *; linarith
  have signs : (real P.hi = -(sg neg * |real P.hi|)) := by
    have hh := abs_nonneg (real P.hi)
    cases neg
    · simp only [sg, Bool.cond_false] at *
      rcases abs_cases (real P.hi) with ⟨c, -⟩ | ⟨c, c'⟩
      · rw [c]; ring
      · exfalso; norm_num at *; linarith
    · simp only [sg, Bool.cond_true] at *
      rcases abs_cases (real P.hi) with ⟨c, c'⟩ | ⟨c, -⟩
      · exfalso; norm_num at *; linarith
      · rw [c]; ring
  have H0 : 2/5 ≤ -real P.hi + 1 ∧ -real P.hi + 1 ≤ 1 + sg neg*erf (real a) + 1/2^20*real a := by
    constructor <;> cases neg <;> simp only [sg, Bool.cond_true, Bool.cond_false] at * <;> norm_num at * <;> linarith
  obtain ⟨ok, t, -, -, t3, e⟩ := addf_real (r := DF.mk (fneg P.hi) (fneg P.lo)) (q := 0x3f800000#32) (finite_neg F.hi)
    (finite_neg F.lo) (by dsimp only; rw [n1, n2, abs_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith) fin_one
    (by dsimp only; rw [n1, r1, abs_neg, abs_one]; norm_num [-abs_nonneg] at *; linarith)
    (by dsimp only; rw [n1, r1, abs_neg, abs_of_pos (show 0 < -real P.hi + 1 by linarith)]; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨ok, ?_⟩
  dsimp only at t3 e
  rw [n1, r1, abs_of_pos (show 0 < -real P.hi + 1 by linarith)] at t3
  rw [d', n2, abs_neg, r1] at e
  have t' := abs_add_le (dv (asif_df_add_f (DF.mk (fneg P.hi) (fneg P.lo)) 0x3f800000#32) - (-dv P + 1))
    (-(dv P + sg neg*erf (real a)))
  rw [show dv (asif_df_add_f (DF.mk (fneg P.hi) (fneg P.lo)) 0x3f800000#32) - (-dv P + 1) + -(dv P + sg neg*erf (real a)) =
    dv (asif_df_add_f (DF.mk (fneg P.hi) (fneg P.lo)) 0x3f800000#32) - (1 + sg neg*erf (real a)) by ring, abs_neg] at t'
  refine t'.trans ((add_le_add e h).trans ?_)
  clear t' e signs hi h h' s' big n1 n2 d d'
  cases neg <;> simp only [sg, Bool.cond_true, Bool.cond_false] at * <;> norm_num [-abs_nonneg] at * <;> linarith

/-- `erfc x` between 1/2 and 3/2. -/
theorem seg_core {neg : Bool} {a : W} {s : ℕ} (hs : s ≤ 1) (fa : finite a) (lo : ((s:ℤ)+1)*2^148 ≤ val a)
    (hi : val a < ((s:ℤ)+2)*2^148) : Ok (segPair neg a) ∧
      |dv (segPair neg a) - (1 + sg neg*erf (real a))| ≤ (cond neg 10 (cond (Nat.beq s 0) 53 170) - 1/2^10)/2^48*(1 + sg neg*erf (real a)) := by
  have s6 : s ≤ 6 := by omega
  obtain ⟨-, -, sum⟩ := AsIfReal.Erff.seg_sum s6 fa lo hi
  have fit := seg_ok s s6
  have len := seg_length s s6
  obtain ⟨w1, -, -⟩ := seg_room s s6
  have w1 : ((segGap.getD s 0 : ℕ) : ℝ) + 2^36 ≤ (segGap'.getD s 0 : ℕ)*2^68 := by exact_mod_cast w1
  have r (z : ℤ) : (z:ℝ)*2^148/2^149 = z/2 := by rw [show (2:ℝ)^149 = 2^148*2 by norm_num]; field_simp
  have a1 : ((s:ℝ)+1)/2 ≤ real a := by
    have h : ((((s:ℤ)+1)*2^148 : ℤ) : ℝ) ≤ val a := by exact_mod_cast lo
    have h := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 2^149 by positivity)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, r] at h
    push_cast at h; exact h
  have a2 : real a ≤ ((s:ℝ)+2)/2 := by
    have h : (val a : ℝ) ≤ (((s:ℤ)+2)*2^148 : ℤ) := by exact_mod_cast hi.le
    have h := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 2^149 by positivity)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, r] at h
    push_cast at h; exact h
  have near := seg_near fit s6 len (u := real a - (2*s+3)/4) (by rw [abs_le]; constructor <;> linarith)
  rw [show ((2*s+3)/4 + (real a - (2*s+3)/4) : ℝ) = real a by ring] at near
  have near : |Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a)| ≤ (segGap'.getD s 0 : ℕ)/2^60 := by
    refine near.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (((segGap.getD s 0 : ℕ) : ℝ) + 2^36)*2^60 ≤ ((segGap'.getD s 0 : ℕ)*2^68)*2^60 := by gcongr
      _ = _ := by ring
  have errs : segGap'.getD s 0 + segErr.getD s 0 ≤ cond (Nat.beq s 0) 20849 17017 := by interval_cases s <;> decide
  have errs : ((segGap'.getD s 0 : ℕ) : ℝ) + (segErr.getD s 0 : ℕ) ≤ (cond (Nat.beq s 0) 20849 17017 : ℕ) := by exact_mod_cast errs
  have G0 : (0:ℝ) ≤ (segGap'.getD s 0 : ℕ) := Nat.cast_nonneg _
  have E0 : (0:ℝ) ≤ (segErr.getD s 0 : ℕ) := Nat.cast_nonneg _
  have low : 52/100 ≤ erf (real a) := by
    refine AsIfReal.Erfcf.erf_half.trans (erf_strictMono.monotone ?_)
    have : (0:ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  have high : erf (real a) ≤ cond (Nat.beq s 0) (843/1000) (9662/10000) := by
    have h := erf_strictMono.monotone a2
    interval_cases s
    · refine (h.trans (le_of_eq ?_)).trans erf_one'; norm_num
    · refine (h.trans (le_of_eq ?_)).trans erf_three'; norm_num
  have t1 := abs_add_le (dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4))
    (Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a))
  rw [show dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4) +
    (Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a)) = dv (segSum (segNo a) a) - erf (real a) by ring] at t1
  have t1 : |dv (segSum (segNo a) a) - erf (real a)| ≤ (cond (Nat.beq s 0) 20849 17017 : ℕ)/2^60 := by
    refine t1.trans ((add_le_add sum near).trans ?_)
    rw [← add_div]; gcongr; linarith
  have n1 : ((cond (Nat.beq s 0) 20849 17017 : ℕ) : ℝ) ≤ 20849 := by interval_cases s <;> norm_num
  have near' := abs_le.mp near
  have t1' := abs_le.mp t1
  have k1 : ((segGap'.getD s 0 : ℕ) : ℝ)/2^60 ≤ 20849/2^60 := by gcongr; linarith
  have k2 : ((cond (Nat.beq s 0) 20849 17017 : ℕ) : ℝ)/2^60 ≤ 20849/2^60 := by gcongr
  have high' : erf (real a) ≤ 9662/10000 := high.trans (by interval_cases s <;> norm_num)
  obtain ⟨z, pz⟩ := seg_pair s6 fa lo hi (by refine le_trans ?_ (le_abs_self _); norm_num at *; linarith)
  have oS := (ok_of_pair pz).1
  obtain ⟨oV, eV⟩ := seg_last (neg := neg) oS (by norm_num at *; linarith) (by cases neg <;> norm_num at * <;> linarith)
  change Ok (segPair neg a) at oV
  change |dv (segPair neg a) - _| ≤ _ at eV
  refine ⟨oV, ?_⟩
  have t2 := abs_add_le (dv (segPair neg a) - (1 + sg neg*dv (segSum (segNo a) a)))
    ((1 + sg neg*dv (segSum (segNo a) a)) - (1 + sg neg*erf (real a)))
  rw [sg_abs, show dv (segPair neg a) - (1 + sg neg*dv (segSum (segNo a) a)) +
    ((1 + sg neg*dv (segSum (segNo a) a)) - (1 + sg neg*erf (real a))) = dv (segPair neg a) - (1 + sg neg*erf (real a)) by ring] at t2
  refine t2.trans ((add_le_add eV t1).trans ?_)
  clear t2 eV t1 t1' near near' sum k1 k2 errs w1 fit len oV oS pz
  interval_cases s <;> cases neg <;> simp only [sg, lastErr, Nat.beq, Bool.cond_true, Bool.cond_false] at * <;> norm_num at * <;> linarith

/-! ### Below 1/16 -/

theorem near_trans {x y z e f g : ℝ} (h : |x - y| ≤ e) (k : |y - z| ≤ f) (le : e + f ≤ g) : |x - z| ≤ g :=
  (abs_sub_le x y z).trans ((add_le_add h k).trans le)

theorem shrink {Z x y e : ℝ} (z0 : 0 ≤ Z) (z1 : Z ≤ 1/2^8) (h : |x - y| ≤ e) : |Z*x - Z*y| ≤ 1/2^8*e := by
  rw [← mul_sub, abs_mul, abs_of_nonneg z0]
  exact mul_le_mul z1 h (abs_nonneg _) (by positivity)


/-- Four terms of the exponential function. -/
theorem growth_near {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1/2^8) : |z*(1 + z*(1/2 + z*(1/6 + z/24))) - (exp z - 1)| ≤ z^5/119 := by
  have h := Real.exp_bound (x := z) (by rw [abs_of_nonneg z0]; norm_num at *; linarith) (n := 6) (by norm_num)
  rw [abs_of_nonneg z0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have p5 : 0 ≤ z^5 := by positivity
  have p6 : z^6 ≤ z^5/2^8 := by
    calc z^6 = z^5*z := by ring
      _ ≤ z^5*(1/2^8) := by gcongr
      _ = _ := by ring
  have h := abs_le.mp h
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith [h.1, h.2]

theorem word_consts : real 0x3d2aaaab#32 = 11184811/2^28 ∧ real 0x3e2aaaab#32 = 11184811/2^26 ∧ real 0xb1aaaaab#32 = -(11184811/2^51) ∧
    real 0x3f000000#32 = 1/2 ∧ real 0x00000000#32 = 0 := by
  unfold real
  rw [show val 0x3d2aaaab#32 = 11184811*2^121 by decide +kernel, show val 0x3e2aaaab#32 = 11184811*2^123 by decide +kernel,
    show val 0xb1aaaaab#32 = -(11184811*2^98) by decide +kernel, show val 0x3f000000#32 = 2^148 by decide +kernel,
    show val 0x00000000#32 = 0 by decide +kernel]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

set_option maxHeartbeats 1000000 in
/-- The sums of the small branch. -/
theorem growth_pair {a : W} (fa : finite a) (x0 : 1/2^26 ≤ real a) (x1 : real a ≤ 1/16) :
    Fit (1.01*real a^2) (growth a) ∧ |dv (growth a) - (exp (real a^2) - 1)| ≤ real a^2*(9/2^48) + (real a^2)^5/119 := by
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  obtain ⟨c1, c2, c3, c4, c5⟩ := word_consts
  have r1 := real_one
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = real a^2 := ⟨_, rfl⟩
  have Z0 : 1/2^52 ≤ Z := by
    rw [hZ]
    calc (1:ℝ)/2^52 = (1/2^26)^2 := by norm_num
      _ ≤ _ := by gcongr
  have Z1 : Z ≤ 1/2^8 := by
    rw [hZ]
    calc real a^2 ≤ (1/16)^2 := by gcongr
      _ = _ := by norm_num
  have Zp : 0 < Z := lt_of_lt_of_le (by positivity) Z0
  obtain ⟨f2, -⟩ := mul_real fa fa (by rw [← pow_two, ← hZ, abs_of_pos Zp]; norm_num at *; linarith)
  obtain ⟨o, ev⟩ := Asin.prod_ok fa fa f2 (le_trans (by norm_num) x0) (le_trans (by norm_num) x0)
  rw [← pow_two, ← hZ] at ev
  rw [← hZ]
  unfold growth growthPoly
  generalize asif_df_2prod a a = q at *
  have pq := parts_of o
  rw [ev, abs_of_pos Zp] at pq
  have Fq : Fit (Z*(1+1/2^21)) q := Fit.of_ok o (B := Z) (by rw [ev, abs_of_pos Zp]) (by norm_num at *; linarith) Zp.le
  have qh := abs_le.mp pq.1
  have ql := abs_le.mp pq.2
  have qe : real q.hi + real q.lo = Z := ev
  -- 1/6 + z/24
  obtain ⟨fw, ew⟩ := mul_real (a := q.hi) (b := 0x3d2aaaab#32) o.hi (by unfold finite; decide +kernel) (by
    rw [c1, abs_mul]
    calc |real q.hi| * |(11184811/2^28 : ℝ)| ≤ 1*1 := by
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
          · refine pq.1.trans ?_; norm_num at *; linarith
          · norm_num [abs_of_pos]
      _ ≤ _ := by norm_num)
  have pb : |real q.hi*real 0x3d2aaaab#32| ≤ Z*(5/100) := by
    rw [abs_mul, c1, abs_of_pos (by norm_num : (0:ℝ) < 11184811/2^28)]
    calc |real q.hi| * (11184811/2^28) ≤ ((1+1/2^23)*Z)*(11184811/2^28) := by gcongr; exact pq.1
      _ ≤ _ := by norm_num; linarith
  have ew : |real (fmul q.hi 0x3d2aaaab#32) - Z/24| ≤ Z/2^24 := by
    have k : |real q.hi*real 0x3d2aaaab#32 - Z/24| ≤ Z/2^25 := by
      rw [c1, show real q.hi*(11184811/2^28) - Z/24 = -real q.lo*(11184811/2^28) + Z*(11184811/2^28 - 1/24) by rw [← qe]; ring]
      rw [abs_le]; constructor <;> norm_num at * <;> linarith [ql.1, ql.2]
    have t := abs_add_le (real (fmul q.hi 0x3d2aaaab#32) - real q.hi*real 0x3d2aaaab#32) (real q.hi*real 0x3d2aaaab#32 - Z/24)
    rw [sub_add_sub_cancel] at t
    norm_num [-abs_nonneg] at *; linarith
  generalize fmul q.hi 0x3d2aaaab#32 = w at *
  have w' := abs_le.mp ew
  have oc : Ok (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) := ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, by
    dsimp only; rw [c2, c3]; norm_num [abs_of_pos]⟩
  obtain ⟨F1, e1⟩ := addf_any (B := 1/4) (D := 1/4) oc fw (by dsimp only; rw [c2]; norm_num [abs_of_pos]) (by norm_num)
    (by dsimp only; rw [c2, abs_le]; constructor <;> norm_num at * <;> linarith) le_rfl
    (by rw [abs_le]; constructor <;> norm_num at * <;> linarith)
  have dc : dv (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) = 11184811/2^26 - 11184811/2^51 := by
    change real _ + real _ = _; rw [c2, c3]; ring
  rw [dc] at e1
  generalize asif_df_add_f (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) w = r1' at *
  have e1 : |dv r1' - (1/6 + Z/24)| ≤ Z/2^24 + 1/2^48 := by
    have t := abs_le.mp e1
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  -- q*(1/6 + z/24)
  have F1 := F1.mono (B := 1/2) (by norm_num)
  obtain ⟨F2, e2⟩ := mul_fit Fq F1 (by norm_num at *; linarith) (by norm_num at *; linarith)
  have F2 := F2.mono (B := Z*(6/10)) (by norm_num; linarith)
  rw [ev] at e2
  generalize asif_df_mul q r1' = r2 at *
  have oh : Ok (DF.mk 0x3f000000#32 0x00000000#32) := ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, by
    dsimp only; rw [c4, c5]; norm_num⟩
  have dh : dv (DF.mk 0x3f000000#32 0x00000000#32) = 1/2 := by change real _ + real _ = _; rw [c4, c5, add_zero]
  have Fh : Fit (1/2) (DF.mk 0x3f000000#32 0x00000000#32) := by
    have := Erf.Ok.fit oh; dsimp only at this; rw [c4] at this; exact this.mono (by norm_num)
  obtain ⟨F3, e3⟩ := add_fit Fh F2 (by norm_num at *; linarith) (by norm_num at *; linarith)
  have F3 := F3.mono (B := 6/10) (by norm_num at *; linarith)
  rw [dh] at e3
  generalize asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) r2 = r3 at *
  obtain ⟨F4, e4⟩ := mul_fit Fq F3 (by norm_num at *; linarith) (by norm_num at *; linarith)
  have F4 := F4.mono (B := Z*(7/10)) (by norm_num; linarith)
  rw [ev] at e4
  generalize asif_df_mul q r3 = r4 at *
  -- 1 + ...
  have R3 : 49/100 ≤ dv r3 := by
    have a := abs_le.mp e2; have b := abs_le.mp e3; have c := abs_le.mp e1
    have : 0 ≤ Z*dv r1' := mul_nonneg Zp.le (by norm_num at *; linarith)
    norm_num at *; linarith
  have R4 : 48/100*Z ≤ dv r4 := by
    have a := abs_le.mp e4
    have : Z*(49/100) ≤ Z*dv r3 := mul_le_mul_of_nonneg_left R3 Zp.le
    norm_num at *; linarith
  have b4 := F4.big
  have s4 := F4.small
  have H4 : 47/100*Z ≤ real r4.hi := by
    have : dv r4 = real r4.hi + real r4.lo := rfl
    have := abs_le.mp s4
    norm_num at *; linarith
  have a4 : |real r4.hi| = real r4.hi := abs_of_pos (by linarith)
  obtain ⟨o5, t, -, -, t3, e5⟩ := addf_real (r := r4) (q := 0x3f800000#32) F4.hi F4.lo
    (by rw [a4]; norm_num [-abs_nonneg] at *; linarith) fin_one (by rw [r1, abs_one]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [r1, abs_of_pos (show 0 < real r4.hi + 1 by linarith)]; norm_num [-abs_nonneg] at *; linarith)
  rw [r1, abs_of_pos (show 0 < real r4.hi + 1 by linarith)] at t3
  rw [r1] at e5
  rw [a4] at b4
  have e5 : |dv (asif_df_add_f r4 0x3f800000#32) - (dv r4 + 1)| ≤ 11/10/2^48 := by
    refine e5.trans ?_
    norm_num [-abs_nonneg] at *; linarith
  -- The chain of errors.
  have n2 := near_trans e2 (shrink Zp.le Z1 e1) (g := 258/2^48) (by norm_num at *; linarith)
  have n3 : |dv r3 - (1/2 + Z*(1/6 + Z/24))| ≤ 260/2^48 := by
    refine near_trans e3 (z := 1/2 + Z*(1/6 + Z/24)) (f := 258/2^48) ?_ (by norm_num at *; linarith)
    rw [add_sub_add_left_eq_sub]; exact n2
  have n4 := near_trans e4 (shrink Zp.le Z1 n3) (g := 104/100/2^48) (by norm_num at *; linarith)
  have n5 : |dv (asif_df_add_f r4 0x3f800000#32) - (1 + Z*(1/2 + Z*(1/6 + Z/24)))| ≤ 215/100/2^48 := by
    refine near_trans e5 (z := 1 + Z*(1/2 + Z*(1/6 + Z/24))) (f := 104/100/2^48) ?_ (by norm_num)
    rw [add_comm 1, add_sub_add_right_eq_sub]; exact n4
  have F5 : Fit (1005/1000) (asif_df_add_f r4 0x3f800000#32) := by
    refine Fit.of_ok (B := 1004/1000) o5 ?_ (by norm_num) (by norm_num)
    have a := abs_le.mp n4
    have b := abs_le.mp e5
    have c : Z*(1/2 + Z*(1/6 + Z/24)) ≤ 1/2^8*(1/2 + 1/2^8*(1/6 + 1/2^8/24)) := by gcongr
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  generalize asif_df_add_f r4 0x3f800000#32 = r5 at *
  obtain ⟨F6, e6⟩ := mul_fit Fq F5 (by norm_num at *; linarith) (by norm_num at *; linarith)
  rw [ev] at e6
  refine ⟨F6.mono (by norm_num at *; linarith), ?_⟩
  have n6 : |Z*dv r5 - Z*(1 + Z*(1/2 + Z*(1/6 + Z/24)))| ≤ Z*(215/100/2^48) := by
    rw [← mul_sub, abs_mul, abs_of_pos Zp]; gcongr
  have n6 := near_trans e6 n6 (g := Z*(9/2^48)) (by norm_num at *; linarith)
  exact near_trans n6 (growth_near Zp.le Z1) le_rfl

/-- The pair before the last addition of the small branch. -/
theorem small_near {neg : Bool} {a x : W} (fa : finite a) (fx : finite x) (rx : real x = cond neg (-real a) (real a))
    (x0 : 1/2^26 ≤ real a) (x1 : real a ≤ 1/16) :
    Fit (14/10*real a) (smallTerm (headProd x a) (growth a)) ∧
      |1 + dv (smallTerm (headProd x a) (growth a)) - value neg (real a)| ≤ real a*(66000/2^60) + 108/100*(real a^10/119) := by
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  obtain ⟨F, h, l1, l2⟩ := head_near' fa fx rx x0 (x1.trans (by norm_num))
  obtain ⟨G, g⟩ := growth_pair fa x0 x1
  have val' : value neg (real a) = exp (real a^2)*(1 + sg neg*erf (real a)) := by
    cases neg
    · change exp _*erfc _ = _; unfold erfc sg; simp only [Bool.cond_false]; ring
    · change exp ((-real a)^2)*erfc (-real a) = _; rw [erfc_neg, neg_sq]; unfold erfc sg; simp only [Bool.cond_true]; ring
  rw [val']
  have E1 : exp (real a^2) ≤ 1004/1000 := by
    have h := (abs_le.mp (growth_near (z := real a^2) (by positivity) (by nlinarith))).1
    have z1 : real a^2 ≤ 1/2^8 := by nlinarith
    have b1 : real a^2*(1 + real a^2*(1/2 + real a^2*(1/6 + real a^2/24))) ≤ 1/2^8*(1 + 1/2^8*(1/2 + 1/2^8*(1/6 + 1/2^8/24))) := by gcongr
    have b2 : (real a^2)^5/119 ≤ (1/2^8)^5/119 := by gcongr
    norm_num at *; linarith
  have E0 := exp_pos (real a^2)
  have sq : real a^2 ≤ 1/16*real a := by nlinarith
  have sq0 : 0 < real a^2 := by positivity
  have t10 : (real a^2)^5 = real a^10 := by ring
  rw [t10] at g
  have P10 : 0 ≤ real a^10 := by positivity
  unfold smallTerm
  generalize headProd x a = p at *
  generalize growth a = e at *
  generalize exp (real a^2) = X at *
  generalize erf (real a) = r at *
  generalize real a^10 = T at *
  have np : Fit (125/100*real a) (negPair p) ∧ dv (negPair p) = -dv p := by
    refine ⟨⟨finite_neg F.hi, finite_neg F.lo, ?_, ?_⟩, ?_⟩
    · change |real (fneg _)| ≤ _; rw [real_neg, abs_neg]; exact F.big
    · change |real (fneg _)| ≤ _; rw [real_neg, abs_neg]; exact F.small
    · change real (fneg _) + real (fneg _) = _; rw [real_neg, real_neg]; unfold dv; ring
  obtain ⟨nF, nd⟩ := np
  generalize negPair p = q at *
  generalize real a^2 = Z at *
  generalize real a = A at *
  have G' := G.mono (B := A/15) (by norm_num at *; linarith)
  obtain ⟨F1, e1⟩ := add_fit G nF (by norm_num at *; linarith) (by norm_num at *; linarith)
  have F1 := F1.mono (B := 13133/10000*A) (by norm_num at *; linarith)
  have AA : A*A ≤ 1/16*A := by nlinarith
  have A0 : 1/2^52 ≤ A*A := by
    calc (1:ℝ)/2^52 = 1/2^26*(1/2^26) := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨F2, e2⟩ := mul_fit nF G' (by norm_num at *; linarith) (by norm_num at *; linarith)
  have F2 := F2.mono (B := 523/100000*A) (by norm_num at *; linarith)
  obtain ⟨F3, e3⟩ := add_fit F1 F2 (by norm_num at *; linarith) (by norm_num at *; linarith)
  refine ⟨F3.mono (by norm_num at *; linarith), ?_⟩
  rw [nd] at e1 e2
  have de : |dv e| ≤ 4/1000 := by
    have a := abs_le.mp G.big
    have b := abs_le.mp G.small
    have d : dv e = real e.hi + real e.lo := rfl
    rw [d, abs_le]; constructor <;> norm_num at * <;> linarith
  have c1 : |(1 + dv e)*-(dv p + sg neg*r)| ≤ 1005/1000*(A*(30635/2^60)) :=
    mul_le_abs (by have := abs_le.mp de; rw [abs_le]; constructor <;> linarith) (by rw [abs_neg]; exact h)
  have c2 : |(1 + sg neg*r)*(dv e - (X-1))| ≤ 108/100*(Z*(9/2^48) + T/119) :=
    mul_le_abs (by
      have : |sg neg*r| ≤ 1.15*A := by rw [abs_mul, sg_one, one_mul, abs_of_pos (by linarith)]; exact l2
      have := abs_le.mp this
      rw [abs_le]; constructor <;> norm_num at * <;> linarith) g
  have t : 1 + dv (asif_df_add (asif_df_add e q) (asif_df_mul q e)) - X*(1 + sg neg*r) =
      (dv (asif_df_add (asif_df_add e q) (asif_df_mul q e)) - (dv (asif_df_add e q) + dv (asif_df_mul q e))) +
      (dv (asif_df_add e q) - (dv e + -dv p)) + (dv (asif_df_mul q e) - -dv p*dv e) +
      (1 + dv e)*-(dv p + sg neg*r) + (1 + sg neg*r)*(dv e - (X-1)) := by ring
  rw [t]
  have u1 := abs_add_le (dv (asif_df_add (asif_df_add e q) (asif_df_mul q e)) - (dv (asif_df_add e q) + dv (asif_df_mul q e)))
    (dv (asif_df_add e q) - (dv e + -dv p))
  have u2 := abs_add_le ((dv (asif_df_add (asif_df_add e q) (asif_df_mul q e)) - (dv (asif_df_add e q) + dv (asif_df_mul q e))) +
    (dv (asif_df_add e q) - (dv e + -dv p))) (dv (asif_df_mul q e) - -dv p*dv e)
  have u3 := abs_add_le ((dv (asif_df_add (asif_df_add e q) (asif_df_mul q e)) - (dv (asif_df_add e q) + dv (asif_df_mul q e))) +
    (dv (asif_df_add e q) - (dv e + -dv p)) + (dv (asif_df_mul q e) - -dv p*dv e)) ((1 + dv e)*-(dv p + sg neg*r))
  have u4 := abs_add_le ((dv (asif_df_add (asif_df_add e q) (asif_df_mul q e)) - (dv (asif_df_add e q) + dv (asif_df_mul q e))) +
    (dv (asif_df_add e q) - (dv e + -dv p)) + (dv (asif_df_mul q e) - -dv p*dv e) + (1 + dv e)*-(dv p + sg neg*r))
    ((1 + sg neg*r)*(dv e - (X-1)))
  refine u4.trans ?_
  norm_num [-abs_nonneg] at *
  linarith

theorem one_plus {r : DF} {B : ℝ} (F : Fit B r) (_b0 : 1/2^30 ≤ B) (b1 : B ≤ 1/10) : Nearest (1 + dv r) (onePlus r) := by
  unfold onePlus
  have big := F.big
  have small := F.small
  have hv := abs_le.mp big
  have lv := abs_le.mp small
  have r1 := real_one
  obtain ⟨os, es⟩ := two_real fin_one F.hi
    (by rw [r1, abs_one]; norm_num [-abs_nonneg] at *; linarith)
  rw [r1] at es
  generalize asif_df_2sum 0x3f800000#32 r.hi = s at *
  have sp := parts_of os
  have de : dv s = real s.hi + real s.lo := rfl
  have pos : 0 < dv s := by rw [es]; linarith [hv.1]
  rw [abs_of_pos pos] at sp
  have sl := abs_le.mp sp.2
  have h0 : 8/10 ≤ real s.hi := by norm_num at *; linarith
  have e : 1 + dv r = real s.hi + real s.lo + real r.lo := by
    unfold dv at es ⊢; linarith
  rw [e]
  refine rto_nearest os.hi os.lo F.lo ?_ ?_ ?_
  · have : real s.hi ≤ |real s.hi| := le_abs_self _
    norm_num [-abs_nonneg] at *; linarith
  · rw [abs_of_pos (by linarith)]; norm_num at *; linarith
  · rw [← e]; unfold dv; norm_num at *; linarith

/-- **Below 1/16** the code is within the error that the sweep admits. -/
theorem small_admits {neg : Bool} {g m e : ℕ} {a x : W} (fa : finite a) (fx : finite x) (rx : real x = cond neg (-real a) (real a))
    (ra : real a = (m:ℝ)/2^g) (g1 : 28 ≤ g) (x0 : 1/2^26 ≤ real a) (x1 : real a < 2^24/2^g) :
    ∃ V, Nearest V (smallOut x a) ∧ Admits neg 0 g e ((m:ℝ)/2^g) V := by
  have G : (2:ℝ)^28 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g1
  have a1 : real a ≤ 1/16 := x1.le.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num at *; linarith)
  obtain ⟨F, h⟩ := small_near fa fx rx x0 a1
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  refine ⟨_, one_plus F (by norm_num at *; linarith) (by norm_num at *; linarith), .inl ⟨rfl, ?_⟩⟩
  rw [← ra]
  refine h.trans ?_
  -- The truncation: `a^9` is at most `2^-36` and below 1/32 at most `2^-45`.
  by_cases g28 : g = 28
  · subst g28
    have t : real a^10 ≤ real a*(1/2^36) := by
      calc real a^10 = real a*real a^9 := by ring
        _ ≤ real a*(1/16)^9 := by gcongr
        _ = _ := by norm_num
    cases neg <;> simp only [sideErr, Bool.cond_true, Bool.cond_false, show Nat.beq 28 28 = true from rfl] <;> norm_num at * <;> linarith
  · have a2 : real a ≤ 1/32 := by
      have G : (2:ℝ)^29 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
      exact x1.le.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num at *; linarith)
    have t : real a^10 ≤ real a*(1/2^45) := by
      calc real a^10 = real a*real a^9 := by ring
        _ ≤ real a*(1/32)^9 := by gcongr
        _ = _ := by norm_num
    have b : Nat.beq g 28 = false := by
      rw [Bool.eq_false_iff]; intro c; exact g28 (Nat.beq_eq.mp c)
    cases neg <;> simp only [sideErr, Bool.cond_true, Bool.cond_false, b] <;> norm_num at * <;> linarith

/-! ### From 3/2 on -/

theorem zero_real : real 0x00000000#32 = 0 := word_consts.2.2.2.2
theorem zero_finite : finite 0x00000000#32 := by unfold finite; decide +kernel

/-- The rational approximation of `erfcx` in the code. -/
theorem ratio_value {a : W} (fa : finite a) (x0 : 3/2 ≤ real a) (x1 : real a < 83/8) :
    Ok (tailRatio a) ∧ |dv (tailRatio a) - erfcx (real a)| ≤ 53/2^49*erfcx (real a) ∧
      1/2^10 ≤ erfcx (real a) ∧ erfcx (real a) ≤ 4/10 := by
  have xp : 0 < real a := by linarith
  have r2 : real 0x40000000#32 = 2 := by unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
  obtain ⟨os, es⟩ := two_real fa (b := 0x40000000#32) (by unfold finite; decide +kernel) (by
    rw [r2, abs_of_pos xp]; norm_num at *; linarith)
  obtain ⟨hp, hv⟩ := tail_horner (u := tailArg a) os x0 x1 (by
    rw [es, r2, _root_.sub_self, abs_zero]; positivity) rfl
  have od : Ok (DF.mk a 0x00000000#32) := ⟨fa, zero_finite, by
    dsimp only; rw [zero_real, abs_zero]; positivity⟩
  obtain ⟨ov, v⟩ := tail_value hp hv od (by change real a + real 0x00000000#32 = real a; rw [zero_real, add_zero]) x0 x1
  refine ⟨ov, v, ?_, ?_⟩
  · have := ratio_low x0
    by_contra c
    have c := not_le.mp c
    have : real a*erfcx (real a) ≤ 83/8*(1/2^10) := mul_le_mul x1.le c.le (erfcx_pos _).le (by norm_num)
    norm_num at *; linarith
  · have h := erfcx_le_inv xp
    have s : (1.7:ℝ) ≤ √π := le_sqrt_of_sq_le (by norm_num; linarith [pi_gt_three])
    have : (1.7:ℝ)*(3/2) ≤ √π*real a := mul_le_mul s x0 (by norm_num) (by positivity)
    have : 1/(√π*real a) ≤ 1/(1.7*(3/2)) := one_div_le_one_div_of_le (by norm_num) this
    norm_num at *; linarith

/-- **Positive inputs from 3/2 to 10.** -/
theorem ratio_admits {a : W} {g m e : ℕ} (fa : finite a) (ra : real a = (m:ℝ)/2^g) (x0 : 3/2 ≤ real a) (x1 : real a < 83/8) :
    ∃ V, Nearest V (fadd (tailRatio a).hi (tailRatio a).lo) ∧ Admits false 4 g e ((m:ℝ)/2^g) V := by
  obtain ⟨o, v, y0, y1⟩ := ratio_value fa x0 x1
  have a' := abs_le.mp v
  refine ⟨_, sum_nearest o.hi o.lo ?_, .inr ⟨by decide, ?_⟩⟩
  · norm_num at *; linarith
  · rw [← ra]
    refine v.trans (mul_le_mul_of_nonneg_right ?_ (erfcx_pos _).le)
    simp only [epsOf, Bool.cond_false]; norm_num

/-- The scale `2^-(k+1)` of the code. -/
theorem down_word {k : W} (k0 : 0 ≤ k.toInt) (k1 : k.toInt ≤ 60) :
    finite ((127#32 - (k + 1#32)) <<< 23) ∧ val ((127#32 - (k + 1#32)) <<< 23) = 2^(148 - k.toInt.toNat) := by
  have all : ((List.range 61).all fun i => decide (((127#32 - (BitVec.ofNat 32 i + 1#32)) <<< 23).toNat % 2^31 < F.inf ∧
      val ((127#32 - (BitVec.ofNat 32 i + 1#32)) <<< 23) = 2^(148 - i))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all k.toInt.toNat (List.mem_range.mpr (by omega)))
  have e : BitVec.ofNat 32 k.toInt.toNat = k := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ofNat]
    have := BitVec.toInt_eq_toNat_cond k
    have := k.isLt
    split at * <;> omega
  rw [e] at h
  exact h

theorem down_exact {c w : W} {K : ℕ} (fc : finite c) (vc : val c = 2^(149-K)) (hK : 1 ≤ K ∧ K ≤ 100) (fw : finite w)
    (h : 1/2^20 ≤ |real w|) : finite (fmul w c) ∧ real (fmul w c) = real w/2^K := by
  obtain ⟨m, s, eq, hm, -, hs⟩ := mantissa fw
  have big : (2:ℝ)^129 ≤ (((val w).natAbs : ℕ) : ℝ) := by
    have n : |real w| = ((val w).natAbs : ℝ)/2^149 := by
      unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
    rw [n, le_div_iff₀ (by positivity)] at h
    norm_num at *; linarith
  have big : 2^129 ≤ (val w).natAbs := by exact_mod_cast big
  have sK : K ≤ s := by
    by_contra c
    have : 2^s ≤ 2^99 := Nat.pow_le_pow_right (by decide) (by omega)
    have : m*2^s ≤ 2^24*2^99 := Nat.mul_le_mul hm.le this
    rw [eq] at big
    norm_num at *; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le sK
  have dvd : ((2^K : ℕ) : ℤ) ∣ val w := by
    rw [Int.natCast_dvd, eq]
    exact ⟨m*2^d, by rw [pow_add]; ring⟩
  obtain ⟨y, hy⟩ := dvd
  have ny : y.natAbs = m*2^d := by
    have : (val w).natAbs = 2^K*y.natAbs := by rw [hy, Int.natAbs_mul, Int.natAbs_natCast]
    rw [eq, pow_add] at this
    refine Nat.eq_of_mul_eq_mul_left (show 0 < 2^K by positivity) ?_
    rw [← this]; ring
  have P : (2:ℤ)^K*2^(149-K) = 2^149 := by rw [← pow_add]; congr 1; omega
  obtain ⟨f, v⟩ := mul_exact fw fc (y := y) (by rw [vc, hy, ← P]; push_cast; ring) (fits_of m d ny hm.le (by omega))
  have v : val (fmul w c) = y := v
  refine ⟨f, ?_⟩
  unfold real
  rw [v, hy]; push_cast; field_simp

theorem exp_low {z : ℝ} (z0 : 9/4 ≤ z) : 9.2 ≤ exp z := by
  refine le_trans ?_ (exp_le_exp.mpr z0)
  rw [show (9/4:ℝ) = 1 + (1 + 1/4) by norm_num, exp_add, exp_add]
  have a := exp_one_gt_d9
  have b := add_one_le_exp (1/4:ℝ)
  calc (9.2:ℝ) ≤ 2.718*(2.718*(1/4+1)) := by norm_num
    _ ≤ _ := by gcongr <;> linarith

/-- The exponent that the error bound of the exponential needs can be taken small. -/
theorem small_exponent {z : ℝ} (z0 : 9/4 ≤ z) (e : ℕ) (h : z ≤ 2^e*(1-1/2^24)) :
    ∃ e0 ≤ e, z ≤ 2^e0*(1-1/2^24) ∧ (2:ℝ)^(e0+1) ≤ exp z := by
  have low := exp_low z0
  induction e with
  | zero => exfalso; norm_num at h; linarith
  | succ e ih =>
    by_cases c : z ≤ 2^e*(1-1/2^24)
    · obtain ⟨e0, l, r⟩ := ih c
      exact ⟨e0, by omega, r⟩
    · refine ⟨e+1, le_rfl, h, ?_⟩
      have c := not_le.mp c
      by_cases e2 : e ≤ 1
      · have : (2:ℝ)^(e+1+1) ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at *; linarith
      · have p : (2:ℝ)^2 ≤ 2^e := pow_le_pow_right₀ (by norm_num) (by omega)
        have q := Real.quadratic_le_exp_of_nonneg (x := z/2) (by linarith)
        have s : exp z = exp (z/2)*exp (z/2) := by rw [← exp_add]; congr 1; ring
        rw [s, pow_succ, pow_succ]
        generalize (2:ℝ)^e = T at *
        have z4 : 399/100 ≤ z := by norm_num at *; linarith
        have T1 : T ≤ 1.001*z := by norm_num at *; linarith
        have q' : 1 + z/2 + (z/2)^2/2 ≤ exp (z/2) := q
        have k : (1 + z/2 + (z/2)^2/2)*(1 + z/2 + (z/2)^2/2) ≤ exp (z/2)*exp (z/2) := by gcongr
        refine le_trans ?_ k
        have a : 2.4*(z/2) ≤ 1 + z/2 + (z/2)^2/2 := by nlinarith [sq_nonneg (z/2-1.4)]
        calc T*2*2 ≤ 4.004*z := by linarith
          _ ≤ 2.4*(z/2)*(2.4*(z/2)) := by nlinarith
          _ ≤ _ := by gcongr

theorem mirror_room {G R q t T v m r : ℝ} (G0 : 0.98 ≤ G) (q0 : 0 < q) (q1 : q ≤ 1/16) (R0 : 0 < R) (R1 : R ≤ 4/10)
    (t0 : 0 ≤ t) (tT : t ≤ T) (tq : t*q ≤ G/4) (hm : |m - G| ≤ (17+5*t)/2^48*G) (hr : |r + R*q| ≤ 53/2^49*R*q + q/2^49)
    (hv : |v - (m + r)| ≤ (3+1/2^6)/2^48*((1+1/2^19)*G + 41/100*q)) :
    |v - (G - R*q)| ≤ (24+5*T - 1/2^10)/2^48*(G - R*q) := by
  have t1 := abs_add_le (v - (m + r)) (m - G)
  have t2 := abs_add_le (v - (m + r) + (m - G)) (r + R*q)
  rw [show v - (m + r) + (m - G) + (r + R*q) = v - (G - R*q) by ring] at t2
  have Rq0 : 0 < R*q := by positivity
  have Rq1 : R*q ≤ 4/10*q := by gcongr
  have pos : 0 ≤ G - R*q := by linarith
  have a1 : t*(R*q) ≤ 1/10*G := by
    calc t*(R*q) = R*(t*q) := by ring
      _ ≤ 4/10*(G/4) := by gcongr
      _ = _ := by ring
  have a2 : t*(G - R*q) ≤ T*(G - R*q) := by gcongr
  have e1 : (17+5*t)/2^48*G = 1/2^48*(17*G+5*(t*G)) := by ring
  have e2 : (24+5*T - 1/2^10)/2^48*(G - R*q) = 1/2^48*((24-1/2^10)*(G - R*q) + 5*(T*(G - R*q))) := by ring
  have e3 : 53/2^49*R*q = 53/2^49*(R*q) := by ring
  rw [e1] at hm
  rw [e3] at hr
  rw [e2]
  rw [mul_sub t] at a2
  generalize R*q = u at *
  generalize t*u = tu at *
  generalize t*G = tG at *
  generalize T*(G-u) = Tu at *
  norm_num [-abs_nonneg] at *
  linarith

set_option maxHeartbeats 1000000 in
/-- **Negative inputs from -6 to -3/2.** -/
theorem mirror_admits {a : W} {e : ℕ} (fa : finite a) (x0 : 3/2 ≤ real a) (x1 : real a < 6) (he : e ≤ 7)
    (h : real a^2 ≤ 2^e*(1-1/2^24)) :
    ∃ V, Nearest V (mirrorOut a) ∧ |V - value true (real a)| ≤ ((epsOf true 4 e : ℕ) - 1/2^10)/2^48*value true (real a) := by
  have xp : 0 < real a := by linarith
  have z0 : 9/4 ≤ real a^2 := by nlinarith
  have z1 : real a^2 ≤ 36 := by nlinarith
  obtain ⟨o, v, R0, R1⟩ := ratio_value fa x0 (by linarith)
  obtain ⟨e0, e1, h0, E0⟩ := small_exponent z0 e h
  have low := exp_low z0
  have high : exp (real a^2) ≤ 2^52 := by
    refine (exp_le_exp.mpr z1).trans ?_
    have := Real.exp_one_pow 36
    push_cast at this
    rw [← this]
    calc exp 1^36 ≤ 2.7183^36 := by gcongr; linarith [exp_one_lt_d9]
      _ ≤ _ := by norm_num
  obtain ⟨va, ve⟩ := sq_valid fa (le_trans (by norm_num) x0) (e1.trans he) h0
  have core := exp_parts va rfl
  rw [ve] at core
  have eps : ((epsOf true 4 e : ℕ) : ℝ) = 24+5*2^e := by simp only [epsOf, Bool.cond_true]; push_cast; ring
  have val' : value true (real a) = 2*exp (real a^2) - erfcx (real a) := erfcx_neg _
  rw [eps, val']
  have tT : (2:ℝ)^e0 ≤ 2^e := pow_le_pow_right₀ (by norm_num) e1
  have t0 : (0:ℝ) ≤ 2^e0 := by positivity
  rw [pow_succ] at E0
  unfold mirrorOut mirrorPair
  generalize tailRatio a = r at *
  generalize asif_exp_df_scaled (asif_df_2prod a a) = c at *
  obtain ⟨w, k⟩ := c
  dsimp only at core ⊢
  obtain ⟨pw, k1, ew, g0, g1⟩ := core
  change |dv w - _| ≤ _ at ew
  have ow : Ok w := ok_norm pw
  -- The exponent.
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  have back : exp (real a^2) = exp (real a^2)*(2:ℝ)^(-k.toInt)*2^k.toInt := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨G, hG⟩ : ∃ G, G = exp (real a^2)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hG] at ew g0 g1 back
  rw [back] at low high E0 ⊢
  have k3 : 3 ≤ k.toInt := by
    by_contra c
    have b : (2:ℝ)^k.toInt ≤ 2^(2:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : G*2^k.toInt ≤ 2.02*2^(2:ℤ) := mul_le_mul g1 b K0.le (by norm_num)
    norm_num at *; linarith
  have k52 : k.toInt ≤ 52 := by
    by_contra c
    have b : (2:ℝ)^(53:ℤ) ≤ 2^k.toInt := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : 0.98*(2:ℝ)^(53:ℤ) ≤ G*2^k.toInt := mul_le_mul g0 b (by positivity) (by linarith)
    norm_num at *; linarith
  have next : (k + 1#32).toInt = k.toInt + 1 := by
    rw [BitVec.toInt_add, show (1#32).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  obtain ⟨fc, vc⟩ := down_word (k := k) (by omega) (by omega)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k.toInt = n := ⟨k.toInt.toNat, by omega⟩
  have rs := scaled_nearest (r := asif_df_add w (DF.mk (fmul (fneg r.hi) ((127#32 - (k + 1#32)) <<< 23)) (fmul (fneg r.lo) ((127#32 - (k + 1#32)) <<< 23))))
    (k := k + 1#32)
  rw [next, hn] at rs
  rw [hn] at k3 k52 vc E0 ⊢
  have n3 : 3 ≤ n := by omega
  have n52 : n ≤ 52 := by omega
  rw [Int.toNat_natCast, show 148 - n = 149 - (n+1) by omega] at vc
  rw [show ((n:ℤ)+1) = ((n+1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at rs
  rw [zpow_natCast] at E0 ⊢
  generalize (127#32 - (k + 1#32)) <<< 23 = c at *
  clear back low high K0 k3 k52 next hG va ve hn k1
  have rc : real c = 1/2^(n+1) := by
    unfold real; rw [vc]; push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul]; congr 1; omega
  -- The rational approximation.
  have pr := parts_of o
  have v' := abs_le.mp v
  have r0 : 0 < dv r := by norm_num at *; linarith
  rw [abs_of_pos r0] at pr
  have rh1 : |real r.hi| ≤ 401/1000 := by norm_num [-abs_nonneg] at *; linarith [pr.1]
  have rh0 : 1/2^20 ≤ |real (fneg r.hi)| := by
    rw [real_neg, abs_neg]
    have a := o.small
    have b := abs_add_le (real r.hi) (real r.lo)
    change |dv r| ≤ _ at b
    rw [abs_of_pos r0] at b
    norm_num [-abs_nonneg] at *; linarith
  have nh : finite (fneg r.hi) := finite_neg o.hi
  have nl : finite (fneg r.lo) := finite_neg o.lo
  obtain ⟨fh, vh⟩ := down_exact fc vc (by omega) nh rh0
  have rl : |real r.lo| ≤ 1/2^24*(401/1000) := o.small.trans (by gcongr)
  have S0 : (2:ℝ)^4 ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have S1 : (2:ℝ)^(n+1) ≤ 2^53 := pow_le_pow_right₀ (by norm_num) (by omega)
  have S2 : (2:ℝ)^n = 2^(n+1)/2 := by rw [pow_succ]; ring
  rw [S2] at E0 ⊢
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1/2^(n+1) := ⟨_, rfl⟩
  have q1 : q ≤ 1/16 := by rw [hq]; exact one_div_le_one_div_of_le (by norm_num) (by norm_num at *; linarith)
  have q2 : 1/2^53 ≤ q := by rw [hq]; exact one_div_le_one_div_of_le (by positivity) S1
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) q2
  have qS : q*2^(n+1) = 1 := by rw [hq]; field_simp
  rw [← hq] at rc
  rw [real_neg, neg_div, div_eq_mul_one_div, ← hq] at vh
  have lq : |real (fneg r.lo)*real c| ≤ 1/2^24*(401/1000)*q := by
    rw [real_neg, neg_mul, abs_neg, rc, abs_mul, abs_of_pos q0]; gcongr
  obtain ⟨fl, vl⟩ := mul_real nl fc (lq.trans (by norm_num at *; linarith))
  have vl' := abs_le.mp (vl.trans (add_le_add_left (mul_le_mul_of_nonneg_left lq (by norm_num)) _))
  have lq' := abs_le.mp lq
  rw [real_neg, rc] at vl' lq'
  generalize fmul (fneg r.hi) c = h1 at *
  generalize fmul (fneg r.lo) c = l1 at *
  have Fr : Fit (41/100*q) (DF.mk h1 l1) := by
    refine ⟨fh, fl, ?_, ?_⟩
    · change |real h1| ≤ _
      rw [vh, abs_neg, abs_mul, abs_of_pos q0]
      gcongr; linarith
    · change |real l1| ≤ _
      rw [abs_le]; constructor <;> norm_num at * <;> linarith [vl'.1, vl'.2, lq'.1, lq'.2]
  have dr : |dv (DF.mk h1 l1) + erfcx (real a)*q| ≤ 53/2^49*erfcx (real a)*q + q/2^49 := by
    have d : dv (DF.mk h1 l1) = real h1 + real l1 := rfl
    have k1 : |(dv r - erfcx (real a))*q| ≤ 53/2^49*erfcx (real a)*q := by
      rw [abs_mul, abs_of_pos q0]; gcongr
    obtain ⟨k2, k3⟩ := abs_le.mp k1
    clear k1
    obtain ⟨v1, v2⟩ := vl'
    have d' : dv r = real r.hi + real r.lo := rfl
    rw [d, vh, abs_le]
    rw [sub_mul, d', add_mul] at k2 k3
    constructor <;> norm_num at * <;> linarith
  -- The exponential.
  have G0 : 0 < G := by linarith
  have tq : 2^e0*q ≤ G/4 := by
    have : 2^e0*2*q ≤ G*(2^(n+1)/2)*q := by gcongr
    have e : G*(2^(n+1)/2)*q = G/2*(q*2^(n+1)) := by ring
    rw [e, qS] at this; linarith
  have t7 : (2:ℝ)^e0 ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
  have ew' : |dv w - G| ≤ 1/2^38*G := ew.trans (mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at t7 ⊢; linarith) G0.le)
  have w' := abs_le.mp ew'
  have w0 : 0 < dv w := by norm_num at *; linarith
  have pw' := parts_of ow
  rw [abs_of_pos w0] at pw'
  have Fw : Fit ((1+1/2^19)*G) w := (Erf.Ok.fit ow).mono (by norm_num [-abs_nonneg] at *; linarith [pw'.1])
  have Rq0 : 0 ≤ erfcx (real a)*q := by positivity
  have Rq1 : erfcx (real a)*q ≤ 4/10*(1/16) := mul_le_mul R1 q1 q0.le (by norm_num)
  have dr' := abs_le.mp dr
  rw [show 53/2^49*erfcx (real a)*q = 53/2^49*(erfcx (real a)*q) by ring] at dr'
  have sum0 : 9/10 ≤ dv w + dv (DF.mk h1 l1) := by norm_num at *; linarith
  obtain ⟨-, er⟩ := add_fit Fw Fr (by norm_num at *; linarith) (by norm_num at *; linarith)
  obtain ⟨z, pz⟩ := add_pair Fw Fr (by norm_num at *; linarith) (by rw [abs_of_pos (by linarith)]; norm_num at *; linarith)
  have room := mirror_room g0 q0 q1 (lt_of_lt_of_le (by positivity) R0) R1 t0 tT tq ew dr er
  have er' := abs_le.mp er
  generalize asif_df_add w (DF.mk h1 l1) = u at *
  have u0 : 8/10 ≤ dv u := by norm_num at *; linarith
  have u1 : dv u ≤ 4 := by norm_num at *; linarith
  refine ⟨_, rs (pair_word pz (by linarith)) (le_trans (by norm_num) u0) u1 (by omega) (by omega), ?_⟩
  have s : 2*(G*(2^(n+1)/2)) - erfcx (real a) = (G - erfcx (real a)*q)*2^(n+1) := by
    calc 2*(G*(2^(n+1)/2)) - erfcx (real a) = G*2^(n+1) - erfcx (real a)*1 := by ring
      _ = _ := by rw [← qS]; ring
  rw [s, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(n+1)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right room (by positivity)

/-- **Negative inputs below -6.** The code leaves out `erfcx |x|`. -/
theorem big_admits {a : W} {e : ℕ} (fa : finite a) (x0 : 6 ≤ real a) (he : e ≤ 7) (h : real a^2 ≤ 2^e*(1-1/2^24)) :
    ∃ V, Nearest V (bigOut a) ∧ |V - value true (real a)| ≤ ((epsOf true 4 e : ℕ) - 1/2^10)/2^48*value true (real a) := by
  obtain ⟨va, ve⟩ := sq_valid fa (le_trans (by norm_num) x0) he h
  have R1 := erfcx_le (x := real a) (by linarith)
  have R0 := erfcx_pos (real a)
  have X0 : 2^51 ≤ exp (real a^2) := by
    refine le_trans ?_ (exp_le_exp.mpr (by nlinarith : (36:ℝ) ≤ real a^2))
    have := Real.exp_one_pow 36
    push_cast at this
    rw [← this]
    calc (2:ℝ)^51 ≤ 2.7^36 := by norm_num
      _ ≤ _ := by gcongr; linarith [exp_one_gt_d9]
  have core := exp_parts va rfl
  rw [ve] at core
  have eps : ((epsOf true 4 e : ℕ) : ℝ) = 24+5*2^e := by simp only [epsOf, Bool.cond_true]; push_cast; ring
  have val' : value true (real a) = 2*exp (real a^2) - erfcx (real a) := erfcx_neg _
  rw [eps, val']
  have t0 : (0:ℝ) ≤ 2^e := by positivity
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  unfold bigOut
  generalize asif_exp_df_scaled (asif_df_2prod a a) = c at *
  obtain ⟨w, k⟩ := c
  dsimp only at core ⊢
  obtain ⟨pw, k1, ew, g0, g1⟩ := core
  change |dv w - _| ≤ _ at ew
  have next : (k + 1#32).toInt = k.toInt + 1 := by
    rw [BitVec.toInt_add, show (1#32).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  have back : exp (real a^2) = exp (real a^2)*(2:ℝ)^(-k.toInt)*2^k.toInt := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  have small : (17+5*(2:ℝ)^e)/2^48 ≤ 1/2^38 := by norm_num at *; linarith
  have w' := abs_le.mp (ew.trans (mul_le_mul_of_nonneg_right small (by linarith)))
  have near : |dv w*2^k.toInt - exp (real a^2)| ≤ (17+5*2^e)/2^48*exp (real a^2) := by
    have := mul_le_mul_of_nonneg_right ew K0.le
    rw [← abs_of_pos K0, ← abs_mul, sub_mul, abs_of_pos K0, ← back, mul_assoc, ← back] at this
    exact this
  have rs := scaled_nearest (k := k + 1#32) pw (by norm_num at *; linarith [w'.1]) (by norm_num at *; linarith [w'.2])
    (by rw [next]; omega) (by rw [next]; omega)
  refine ⟨_, rs, ?_⟩
  rw [next, zpow_add₀ (by norm_num), zpow_one, ← mul_assoc]
  generalize dv w*2^k.toInt = V at *
  generalize exp (real a^2) = X at *
  generalize erfcx (real a) = R at *
  have t := abs_add_le (2*(V - X)) R
  rw [abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2), abs_of_pos R0, show 2*(V - X) + R = V*2 - (2*X - R) by ring] at t
  refine t.trans ?_
  have e1 : (17+5*2^e)/2^48*X = 1/2^48*(17*X+5*(2^e*X)) := by ring
  have e2 : (24+5*2^e - 1/2^10)/2^48*(2*X - R) = 1/2^48*((24-1/2^10)*(2*X - R) + 10*(2^e*X) - 5*(2^e*R)) := by ring
  rw [e1] at near
  rw [e2]
  have b : 2^e*R ≤ 2^7*1 := by gcongr
  generalize 2^e*X = u at *
  generalize 2^e*R = u' at *
  norm_num [-abs_nonneg] at *
  linarith

/-! ### The inputs below 10 and above -9.4 -/

theorem scales_spec : ∀ t ∈ nearScales, (t.1 = 0 ∧ 28 ≤ t.2 ∧ t.2 ≤ 49) ∨ (t.1 = 1 ∧ 25 ≤ t.2 ∧ t.2 ≤ 27) ∨ (t.1 = 2 ∧ t.2 = 24) ∨
    (t.1 = 3 ∧ t.2 = 23) ∨ (t.1 = 4 ∧ 20 ≤ t.2 ∧ t.2 ≤ 23) := by decide +kernel

theorem seg_range {a : W} {s : ℕ} (h1 : ((s:ℝ)+1)/2 ≤ real a) (h2 : real a < ((s:ℝ)+2)/2) :
    ((s:ℤ)+1)*2^148 ≤ val a ∧ val a < ((s:ℤ)+2)*2^148 := by
  unfold real at h1 h2
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  rw [show (2:ℝ)^149 = 2^148*2 by norm_num] at h1 h2
  constructor
  · have : (((s:ℤ)+1)*2^148 : ℝ) ≤ val a := by push_cast; linarith
    exact_mod_cast this
  · have : (val a : ℝ) < ((s:ℤ)+2)*2^148 := by push_cast; linarith
    exact_mod_cast this

theorem value_split (neg : Bool) (x : ℝ) : value neg x = exp (x^2)*(1 + sg neg*erf x) := by
  cases neg
  · change exp _*erfc _ = _; unfold erfc sg; simp only [Bool.cond_false]; ring
  · change exp ((-x)^2)*erfc (-x) = _; rw [erfc_neg, neg_sq]; unfold erfc sg; simp only [Bool.cond_true]; ring

theorem prod_admits {neg : Bool} {b g m e : ℕ} {p : DF} {a : W} {η : ℝ} (b0 : b ≠ 0) (fa : finite a) (ra : real a = (m:ℝ)/2^g)
    (a0 : 1/2^30 ≤ real a) (a1 : real a ≤ 3/2) (he : e ≤ 7) (h : real a^2 ≤ 2^e*(1-1/2^24)) (op : Ok p) (η0 : 1/2^10 ≤ η) (η1 : η ≤ 2^10)
    (hp : |dv p - (1 + sg neg*erf (real a))| ≤ (η - 1/2^10)/2^48*(1 + sg neg*erf (real a)))
    (eps : ((epsOf neg b e : ℕ) : ℝ) = η + (24+5*2^e)) :
    ∃ V, Nearest V (prodOut p a) ∧ Admits neg b g e ((m:ℝ)/2^g) V := by
  have e0 : 0 ≤ erf (real a) := by
    have := erf_strictMono.monotone (le_trans (by positivity) a0 : (0:ℝ) ≤ real a)
    rwa [erf_zero] at this
  have e1 : erf (real a) ≤ 9662/10000 := by
    refine (erf_strictMono.monotone a1).trans ((le_of_eq ?_).trans erf_three'); norm_num
  obtain ⟨V, N, hV⟩ := prod_core fa a0 he h op hp (by linarith) (by linarith)
    (by cases neg <;> simp only [sg, Bool.cond_true, Bool.cond_false] <;> norm_num at * <;> linarith)
    (by cases neg <;> simp only [sg, Bool.cond_true, Bool.cond_false] <;> norm_num at * <;> linarith)
  refine ⟨V, N, .inr ⟨b0, ?_⟩⟩
  rw [← ra, value_split, eps]
  refine hV.trans (le_of_eq ?_)
  ring

theorem nearF_small (neg : Bool) (a : W) (k : W → Bool) : nearF neg 0 a k = forceWord (withSign neg a) fun x => smallF x a k := by
  unfold nearF; rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
theorem nearF_head (neg : Bool) (a : W) (k : W → Bool) : nearF neg 1 a k = forceWord (withSign neg a) fun x => headOutF x a k := by
  unfold nearF; rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false, show Nat.beq 1 1 = true from rfl, Bool.cond_true]
theorem nearF_half (neg : Bool) (a : W) (k : W → Bool) : nearF neg 2 a k = segOutF neg 0 a k := by
  unfold nearF
  rw [show Nat.beq 2 0 = false from rfl, Bool.cond_false, show Nat.beq 2 1 = false from rfl, Bool.cond_false,
    show Nat.beq 2 4 = false from rfl, Bool.cond_false, show 2-2 = 0 from rfl]
theorem nearF_one (neg : Bool) (a : W) (k : W → Bool) : nearF neg 3 a k = segOutF neg 1 a k := by
  unfold nearF
  rw [show Nat.beq 3 0 = false from rfl, Bool.cond_false, show Nat.beq 3 1 = false from rfl, Bool.cond_false,
    show Nat.beq 3 4 = false from rfl, Bool.cond_false, show 3-2 = 1 from rfl]
theorem nearF_ratio (a : W) (k : W → Bool) : nearF false 4 a k = ratioF a fun r => addF r.hi r.lo k := by
  unfold nearF
  rw [show Nat.beq 4 0 = false from rfl, Bool.cond_false, show Nat.beq 4 1 = false from rfl, Bool.cond_false,
    show Nat.beq 4 4 = true from rfl, Bool.cond_true, Bool.cond_false]
theorem nearF_big {a : W} (h : 0x40c00000 ≤ a.toNat) (k : W → Bool) : nearF true 4 a k = bigF a k := by
  unfold nearF
  rw [show Nat.beq 4 0 = false from rfl, Bool.cond_false, show Nat.beq 4 1 = false from rfl, Bool.cond_false,
    show Nat.beq 4 4 = true from rfl, Bool.cond_true, Bool.cond_true, Nat.ble_eq.mpr h, Bool.cond_true]
theorem nearF_mirror {a : W} (h : a.toNat < 0x40c00000) (k : W → Bool) : nearF true 4 a k = mirrorF a k := by
  have h : Nat.ble 0x40c00000 a.toNat = false := by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  unfold nearF
  rw [show Nat.beq 4 0 = false from rfl, Bool.cond_false, show Nat.beq 4 1 = false from rfl, Bool.cond_false,
    show Nat.beq 4 4 = true from rfl, Bool.cond_true, Bool.cond_true, h, Bool.cond_false]

/-- What the code computes in a branch, for the sweep and for the listed inputs. -/
def Coded (neg : Bool) (b g m e : ℕ) (a x : W) : Prop :=
  (∃ V, Nearest V (main neg x a) ∧ Admits neg b g e ((m:ℝ)/2^g) V) ∧
    ∀ k : W → Bool, nearF neg b a k = true → k (main neg x a) = true

theorem cast_low {m : ℕ} (m1 : 2^23 ≤ m) : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
theorem cast_high {m : ℕ} (m2 : m < 2^24) : (m:ℝ) < 2^24 := by exact_mod_cast m2

section
variable {neg : Bool} {g m e : ℕ} {a x : W}

theorem near_code0 (g1 : 28 ≤ g) (g2 : g ≤ 49) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (ea : a.toNat = (149-g)*2^23 + m) (fx : finite x) (rx : real x = cond neg (-real a) (real a)) (wx : withSign neg a = x) :
    Coded neg 0 g m e a x := by
  obtain ⟨r, fa⟩ := code_real (a := a) (g := g) (m := m) (by omega) (by omega) m1 m2 ea
  unfold Coded
  rw [main_small (by omega)]
  refine ⟨small_admits fa fx rx r g1 ?_ ?_, fun k h => ?_⟩
  · rw [r, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (cast_low m1)
    calc 1/2^26*(2:ℝ)^g ≤ 1/2^26*2^49 := by gcongr; norm_num
      _ = _ := by norm_num
  · rw [r]; gcongr; exact cast_high m2
  · rwa [nearF_small, forceWord_eq, wx, smallF_eq] at h

theorem near_code1 (g1 : 25 ≤ g) (g2 : g ≤ 27) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (ea : a.toNat = (149-g)*2^23 + m) (fx : finite x) (rx : real x = cond neg (-real a) (real a)) (wx : withSign neg a = x)
    (he : e ≤ 7) (size : (m+1)^2 ≤ 2^(e+2*g)) : Coded neg 1 g m e a x := by
  obtain ⟨r, fa⟩ := code_real (a := a) (g := g) (m := m) (by omega) (by omega) m1 m2 ea
  unfold Coded
  rw [main_head (by omega) (by omega)]
  have x0 : 1/16 ≤ real a := by
    rw [r, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (cast_low m1)
    calc 1/16*(2:ℝ)^g ≤ 1/16*2^27 := by gcongr; norm_num
      _ = _ := by norm_num
  have x1 : real a ≤ 1/2*(1-1/2^24) := by
    have : (m:ℝ) ≤ 2^24-1 := by
      have : m+1 ≤ 2^24 := m2
      have : (m:ℝ)+1 ≤ 2^24 := by exact_mod_cast this
      linarith
    rw [r, div_le_iff₀ (by positivity)]
    refine this.trans ?_
    calc (2:ℝ)^24-1 = 1/2*(1-1/2^24)*2^25 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨o, h⟩ := head_pair fa fx rx x0 x1
  have eps : ((epsOf neg 1 e : ℕ) : ℝ) = cond neg 7 11 + (24+5*2^e) := by
    cases neg <;> simp only [epsOf, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring
  refine ⟨prod_admits (η := cond neg 7 11) (by decide) fa r (le_trans (by norm_num) x0) (x1.trans (by norm_num)) he
    (by rw [r]; exact square_size m2 size) o (by cases neg <;> norm_num) (by cases neg <;> norm_num) h eps, fun k h => ?_⟩
  rw [nearF_head, forceWord_eq, wx] at h
  exact headOutF_sound h

theorem near_code2 (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (149-24)*2^23 + m)
    (he : e ≤ 7) (size : (m+1)^2 ≤ 2^(e+2*24)) : Coded neg 2 24 m e a x := by
  obtain ⟨r, fa⟩ := code_real (a := a) (g := 24) (m := m) (by omega) (by omega) m1 m2 ea
  unfold Coded
  rw [main_seg (by omega) (by omega)]
  have l := cast_low m1
  have h := cast_high m2
  have x0 : 1/2 ≤ real a := by rw [r, le_div_iff₀ (by positivity)]; linarith
  have x1 : real a < 1 := by rw [r, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨v1, v2⟩ := seg_range (a := a) (s := 0) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨o, h⟩ := seg_core (neg := neg) (s := 0) (by decide) fa v1 v2
  rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true] at h
  have eps : ((epsOf neg 2 e : ℕ) : ℝ) = cond neg 10 53 + (24+5*2^e) := by
    cases neg <;> simp only [epsOf, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring
  refine ⟨prod_admits (η := cond neg 10 53) (by decide) fa r (le_trans (by norm_num) x0) (by linarith) he
    (by rw [r]; exact square_size m2 size) o (by cases neg <;> norm_num) (by cases neg <;> norm_num) h eps, fun k h => ?_⟩
  rw [nearF_half] at h
  exact segOutF_sound (s := 0) (by decide) (seg_spec (s := 0) (by decide) fa v1 v2).1 h

theorem near_code3 (m1 : 2^23 ≤ m) (m2 : m < 3*2^22) (ea : a.toNat = (149-23)*2^23 + m)
    (he : e ≤ 7) (size : (m+1)^2 ≤ 2^(e+2*23)) : Coded neg 3 23 m e a x := by
  obtain ⟨r, fa⟩ := code_real (a := a) (g := 23) (m := m) (by omega) (by omega) m1 (by omega) ea
  unfold Coded
  rw [main_seg (by omega) (by omega)]
  have l := cast_low m1
  have h : (m:ℝ) < 3*2^22 := by exact_mod_cast m2
  have x0 : 1 ≤ real a := by rw [r, le_div_iff₀ (by positivity)]; linarith
  have x1 : real a < 3/2 := by rw [r, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨v1, v2⟩ := seg_range (a := a) (s := 1) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨o, h⟩ := seg_core (neg := neg) (s := 1) (by decide) fa v1 v2
  rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false] at h
  have eps : ((epsOf neg 3 e : ℕ) : ℝ) = cond neg 10 170 + (24+5*2^e) := by
    cases neg <;> simp only [epsOf, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring
  refine ⟨prod_admits (η := cond neg 10 170) (by decide) fa r (le_trans (by norm_num) x0) x1.le he
    (by rw [r]; exact square_size (by omega) size) o (by cases neg <;> norm_num) (by cases neg <;> norm_num) h eps, fun k h => ?_⟩
  rw [nearF_one] at h
  exact segOutF_sound (s := 1) (by decide) (seg_spec (s := 1) (by decide) fa v1 v2).1 h

/-- The arguments of the last branch. -/
theorem last_range (g1 : 20 ≤ g) (g2 : g ≤ 23) (n1 : 2^23 ≤ m) (n2 : m < 2^24) (n3 : g = 23 → 3*2^22 ≤ m)
    (n5 : g = 20 → m < 0xa00000) (r : real a = (m:ℝ)/2^g) : 3/2 ≤ real a ∧ real a < 10 := by
  have l := cast_low n1
  have h := cast_high n2
  rw [r]
  interval_cases g
  · have : (m:ℝ) < 10485760 := by exact_mod_cast n5 rfl
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]; constructor <;> linarith
  · rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]; constructor <;> linarith
  · rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]; constructor <;> linarith
  · have : (3:ℝ)*2^22 ≤ m := by exact_mod_cast n3 rfl
    rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]; constructor <;> linarith

/-- Where the code changes at 6. -/
theorem six_range (g1 : 20 ≤ g) (g2 : g ≤ 23) (n1 : 2^23 ≤ m) (n2 : m < 2^24) (ea : a.toNat = (149-g)*2^23 + m)
    (r : real a = (m:ℝ)/2^g) : (0x40c00000 ≤ a.toNat → 6 ≤ real a) ∧ (a.toNat < 0x40c00000 → real a < 6) := by
  have l := cast_low n1
  have h := cast_high n2
  rw [r]
  interval_cases g
  · exact ⟨fun _ => by rw [le_div_iff₀ (by positivity)]; linarith, fun c => by omega⟩
  · constructor
    · intro c
      have : 3*2^22 ≤ m := by omega
      have : (3:ℝ)*2^22 ≤ m := by exact_mod_cast this
      rw [le_div_iff₀ (by positivity)]; linarith
    · intro c
      have : m < 3*2^22 := by omega
      have : (m:ℝ) < 3*2^22 := by exact_mod_cast this
      rw [div_lt_iff₀ (by positivity)]; linarith
  · exact ⟨fun c => by omega, fun _ => by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  · exact ⟨fun c => by omega, fun _ => by rw [div_lt_iff₀ (by positivity)]; linarith⟩

theorem near_code4 (g1 : 20 ≤ g) (g2 : g ≤ 23) (n1 : 2^23 ≤ m) (n2 : m < 2^24) (n3 : g = 23 → 3*2^22 ≤ m)
    (n5 : g = 20 → m < 0xa00000) (ea : a.toNat = (149-g)*2^23 + m) (he : e ≤ 7) (size : (m+1)^2 ≤ 2^(e+2*g)) : Coded neg 4 g m e a x := by
  obtain ⟨r, fa⟩ := code_real (a := a) (g := g) (m := m) (by omega) (by omega) n1 n2 ea
  obtain ⟨x0, x1⟩ := last_range g1 g2 n1 n2 n3 n5 r
  have code : 0x3fc00000 ≤ a.toNat ∧ a.toNat < 0x41200000 := by
    clear size
    interval_cases g
    · have := n5 rfl; omega
    · omega
    · omega
    · have := n3 rfl; omega
  have sq : real a^2 ≤ 2^e*(1-1/2^24) := by rw [r]; exact square_size n2 size
  have six := six_range g1 g2 n1 n2 ea r
  clear size
  unfold Coded
  cases neg
  · rw [main_ratio code.1 code.2]
    refine ⟨ratio_admits fa r x0 (by linarith), fun k h => ?_⟩
    rwa [nearF_ratio, ratioF_eq, addF_eq] at h
  · rcases Nat.lt_or_ge a.toNat 0x40c00000 with c | c
    · rw [main_mirror code.1 c]
      obtain ⟨V, N, hV⟩ := mirror_admits fa x0 (six.2 c) he sq
      exact ⟨⟨V, N, .inr ⟨by decide, by rw [← r]; exact hV⟩⟩, fun k h => mirrorF_sound (by rwa [nearF_mirror c] at h)⟩
    · rw [main_big c (by omega)]
      obtain ⟨V, N, hV⟩ := big_admits fa (six.1 c) he sq
      exact ⟨⟨V, N, .inr ⟨by decide, by rw [← r]; exact hV⟩⟩, fun k h => bigF_sound (by rwa [nearF_big c] at h)⟩
end

theorem last_ends {neg : Bool} {g m : ℕ} (g1 : 20 ≤ g) (g2 : g ≤ 23) (m1 : nearFirst 4 g ≤ m) (m2 : m < nearLast neg 4 g) :
    2^23 ≤ m ∧ m < 2^24 ∧ (g = 23 → 3*2^22 ≤ m) ∧ (g = 20 → m < 0xa00000) := by
  interval_cases g
  · have f : nearFirst 4 20 = 8388608 := by decide
    have l : nearLast neg 4 20 ≤ 10485760 := by cases neg <;> decide
    rw [f] at m1
    omega
  · have f : nearFirst 4 21 = 8388608 := by decide
    have l : nearLast neg 4 21 = 16777216 := by cases neg <;> decide
    rw [f] at m1; rw [l] at m2
    omega
  · have f : nearFirst 4 22 = 8388608 := by decide
    have l : nearLast neg 4 22 = 16777216 := by cases neg <;> decide
    rw [f] at m1; rw [l] at m2
    omega
  · have f : nearFirst 4 23 = 12582912 := by decide
    have l : nearLast neg 4 23 = 16777216 := by cases neg <;> decide
    rw [f] at m1; rw [l] at m2
    omega

theorem near_ends (neg : Bool) (b g : ℕ) (h : b < 4) : nearFirst b g = 2^23 ∧ nearLast neg b g = cond (Nat.beq b 3) (3*2^22) (2^24) := by
  unfold nearFirst nearLast
  have : Nat.beq b 4 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
  rw [this, Bool.false_and, Bool.false_and, Bool.cond_false, Bool.cond_false]
  exact ⟨rfl, rfl⟩

/-- What the code computes in each branch, for the sweep and for the listed inputs. -/
theorem near_code {neg : Bool} {b g m e : ℕ} {a x : W} (t : (b, g) ∈ nearScales) (m1 : nearFirst b g ≤ m) (m2 : m < nearLast neg b g)
    (ea : a.toNat = (149-g)*2^23 + m) (fx : finite x) (rx : real x = cond neg (-real a) (real a)) (wx : withSign neg a = x)
    (he : e ≤ 7) (size : (m+1)^2 ≤ 2^(e+2*g)) : Coded neg b g m e a x := by
  have s := scales_spec _ t
  clear t
  dsimp only at s
  rcases s with ⟨h, g1, g2⟩ | ⟨h, g1, g2⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, g1, g2⟩
  · subst h
    obtain ⟨f, l⟩ := near_ends neg 0 g (by decide)
    rw [f] at m1; rw [l, show Nat.beq 0 3 = false from rfl, Bool.cond_false] at m2
    exact near_code0 g1 g2 m1 m2 ea fx rx wx
  · subst h
    obtain ⟨f, l⟩ := near_ends neg 1 g (by decide)
    rw [f] at m1; rw [l, show Nat.beq 1 3 = false from rfl, Bool.cond_false] at m2
    exact near_code1 g1 g2 m1 m2 ea fx rx wx he size
  · subst h h'
    obtain ⟨f, l⟩ := near_ends neg 2 24 (by decide)
    rw [f] at m1; rw [l, show Nat.beq 2 3 = false from rfl, Bool.cond_false] at m2
    exact near_code2 m1 m2 ea he size
  · subst h h'
    obtain ⟨f, l⟩ := near_ends neg 3 23 (by decide)
    rw [f] at m1; rw [l, show Nat.beq 3 3 = true from rfl, Bool.cond_true] at m2
    exact near_code3 m1 m2 ea he size
  · subst h
    obtain ⟨n1, n2, n3, n4⟩ := last_ends g1 g2 m1 m2
    exact near_code4 g1 g2 n1 n2 n3 n4 ea he size

theorem near_nearest {neg : Bool} {b g m : ℕ} {a x : W} (t : (b, g) ∈ nearScales) (m1 : nearFirst b g ≤ m) (m2 : m < nearLast neg b g)
    (ea : a.toNat = (149-g)*2^23 + m) (fx : finite x) (rx : real x = cond neg (-real a) (real a)) (wx : withSign neg a = x)
    (tab : a ∉ hardAbs neg) : Nearest (value neg (real a)) (main neg x a) := by
  obtain ⟨cover, groups⟩ := near_cover neg (b, g) t
  dsimp only at cover groups
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover m1 m2
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, kn⟩ := groups k hk
  obtain ⟨tk, ts, C⟩ := AsIf.Erfcx.nearClear_spec (near_clears k kn) hp
  have R := List.all_eq_true.mp (near_runs k kn) p hp
  rw [sk] at C R
  dsimp only at C R
  rw [Bool.and_eq_true, Nat.ble_eq] at C
  obtain ⟨hi, C⟩ := C
  obtain ⟨e7, size, -⟩ := xClear_spec ts C
  have size : (m+1)^2 ≤ 2^(p.e+2*g) := (Nat.pow_le_pow_left (by omega) 2).trans size
  have g12 : 20 ≤ g ∧ g ≤ 49 := by have := scales_spec _ t; dsimp only at this; omega
  have m0 : 2^23 ≤ m := by
    refine le_trans ?_ m1
    unfold nearFirst; cases (Nat.beq b 4 && Nat.beq g 23) <;> decide
  have m24 : m < 2^24 := by
    refine lt_of_lt_of_le m2 ?_
    unfold nearLast
    cases Nat.beq b 3 <;> cases (Nat.beq b 4 && Nat.beq g 20) <;> cases neg <;> decide
  obtain ⟨⟨V, N, hV⟩, sound⟩ := near_code t m1 m2 ea fx rx wx e7 size
  rw [(code_real (by omega) (by omega) m0 m24 ea).1]
  exact near_patch g12.1 g12.2 ts C hi R m0 p1 p2 (by rw [wordOf_eq ea]; exact tab)
    (fun k h => by rw [wordOf_eq ea] at h; exact sound k h) N hV

/-! ### Overflow -/

/-- Values above the last midpoint round to infinity. -/
theorem nearest_over {v : ℝ} (h : (2^25-1)*2^103 < v) : Nearest v 0x7f800000#32 := by
  refine ⟨by decide, fun i hi => ⟨fun _ => .inl (lt_of_le_of_lt ?_ h), fun _ => hi⟩⟩
  have : mid i ≤ (2^25-1)*2^253 := (mid_mono (show i ≤ 0x7f7fffff by omega)).trans (by decide +kernel)
  have : (mid i : ℝ) ≤ ((2^25-1)*2^253 : ℕ) := by exact_mod_cast this
  unfold cut
  rw [div_le_iff₀ (by positivity)]
  refine this.trans (le_of_eq ?_)
  push_cast; norm_num

theorem over_value {x : ℝ} (h : (overFrom : ℝ)/2^20 ≤ x) : (2^25-1)*2^103 < (1-1000/2^48)*value true x := by
  obtain ⟨m1, m2, ok, s⟩ := xOver_spec over_ok
  have n := (abs_le.mp (line_value true (i := 300) (g := 20) (m := overFrom) (by decide) (by decide) ok m1 m2)).1
  have s := (Int.cast_lt (R := ℝ)).mpr s
  have mono : value true ((overFrom : ℝ)/2^20) ≤ value true x := value_neg_mono (by positivity) h
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left mono (by norm_num))
  generalize eval (xLine true 300 20) ((overFrom:ℤ)-((300*2^(20-5) : ℕ) : ℤ)) = A at *
  generalize 2^(xScale 20+shiftAt true 300-78) = R at *
  rw [show xScale 20+103+48 = xScale 20+(103+48) by omega] at s
  push_cast at s n
  rw [pow_add] at s
  have T0 : (0:ℝ) < 2^(xScale 20) := by positivity
  generalize (2:ℝ)^(xScale 20) = T at *
  generalize value true ((overFrom : ℝ)/2^20) = v at *
  have n : ((A:ℝ)-R)/T ≤ v := by rw [sub_div]; linarith
  rw [div_le_iff₀ T0] at n
  refine lt_of_mul_lt_mul_right ?_ (show (0:ℝ) ≤ T*2^48 by positivity)
  calc (2^25-1)*2^103*(T*2^48) = 33554431*(T*2^151) := by ring
    _ < ((A:ℝ)-R)*(2^48-1000) := by rw [show (2:ℝ)^48-1000 = 281474976709656 by norm_num]; exact s
    _ ≤ v*T*(2^48-1000) := by gcongr
    _ = _ := by ring

/-- From `overFrom` on the value and the result of the code overflow. -/
theorem over_nearest {a x : W} {m : ℕ} (m1 : overFrom ≤ m) (h : a.toNat < 0x41200000) (ea : a.toNat = (149-20)*2^23 + m) :
    Nearest (value true (real a)) (main true x a) := by
  have o : 9838175 ≤ m := m1
  obtain ⟨r, fa⟩ := code_real (by omega) (by omega) (by omega) (by omega) ea
  have k1 : ((9838175:ℕ):ℝ) ≤ m := by exact_mod_cast o
  have k2 : (m:ℝ) < ((10485760:ℕ):ℝ) := by exact_mod_cast (by omega : m < 10485760)
  have k3 : ((overFrom:ℕ):ℝ) ≤ m := by exact_mod_cast m1
  push_cast at k1 k2
  have x0 : 6 ≤ real a := by rw [r, le_div_iff₀ (by positivity)]; linarith
  have x1 : real a < 10 := by rw [r, div_lt_iff₀ (by positivity)]; linarith
  have v := over_value (x := real a) (by rw [r]; gcongr)
  have pos := value_pos true (real a)
  rw [main_big (by omega) (by omega)]
  obtain ⟨V, N, hV⟩ := big_admits (e := 7) fa x0 le_rfl (by
    have : real a^2 ≤ 10^2 := by gcongr
    norm_num at *; linarith)
  have e : epsOf true 4 7 = 664 := by decide
  rw [e] at hV
  have hV := abs_le.mp hV
  rw [N.unique (nearest_over (by norm_num at *; linarith))]
  exact nearest_over (by norm_num at *; linarith)

/-! ### The table of the C code -/

theorem hard_word {x y : W} {neg : Bool} {i g m : ℕ} (h : xAt neg i g m y = true) (hi : i ≤ 320) (g1 : 5 ≤ g) (g2 : g ≤ 149)
    (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ex : x.toNat = cond neg (2^31) 0 + (149-g)*2^23 + m) : Nearest (erfcx (real x)) y := by
  obtain ⟨i1, i2, ok, ins⟩ := xAt_spec h
  have ea : (AsIf.Atan.mag x).toNat = (149-g)*2^23 + m := by
    rw [AsIf.Atan.mag_toNat, ex]
    cases neg
    · rw [Bool.cond_false]; omega
    · rw [Bool.cond_true]; omega
  have r := (code_real (by omega) g2 m1 m2 ea).1
  have s : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := AsIfReal.real_sign x
  have v : erfcx (real x) = value neg ((m:ℝ)/2^g) := by
    rw [← r]
    refine value_at (s.trans ?_)
    cases neg
    · rw [show AsIf.Sincos.neg? x = false from decide_eq_false (by rw [ex, Bool.cond_false]; omega),
        ite_eq_right Bool.false_ne_true, Bool.cond_false]
    · rw [show AsIf.Sincos.neg? x = true from decide_eq_true (by rw [ex, Bool.cond_true]; omega), ite_eq_left rfl, Bool.cond_true]
  rw [v]
  exact inside_nearest ins (line_value neg hi g1 ok i1 i2)

theorem hard_abs {x : W} (tab : x ∉ ASIF_HARD_ERFCX.map fun l => at1 l 0#32) :
    AsIf.Atan.mag x ∉ hardAbs (decide (2^31 ≤ x.toNat)) := by
  have all : ∀ l ∈ ASIF_HARD_ERFCX, (at1 l 0#32 &&& 0x7fffffff#32).toNat = (at1 l 0#32).toNat % 2^31 := by decide +kernel
  have all : ∀ w ∈ ASIF_HARD_ERFCX.map (fun l => at1 l 0#32), (w &&& 0x7fffffff#32).toNat = w.toNat % 2^31 := by
    intro w hw
    obtain ⟨l, hl, e⟩ := List.mem_map.mp hw
    rw [← e]
    exact all l hl
  unfold hardAbs
  generalize ASIF_HARD_ERFCX.map (fun l => at1 l 0#32) = L at *
  intro h
  obtain ⟨w, hw, e⟩ := List.mem_filterMap.mp h
  have k := all w hw
  have go (e : w &&& 0x7fffffff#32 = AsIf.Atan.mag x) (s : 2^31 ≤ w.toNat ↔ 2^31 ≤ x.toNat) : False := by
    rw [e, AsIf.Atan.mag_toNat] at k
    have same : x = w := BitVec.eq_of_toNat_eq (by have := x.isLt; have := w.isLt; omega)
    rw [same] at tab
    exact tab hw
  by_cases p : 2^31 ≤ w.toNat <;> by_cases q : 2^31 ≤ x.toNat
  · rw [decide_eq_true p, decide_eq_true q, show (true == true) = true from rfl, Bool.cond_true] at e
    exact go (Option.some.inj e) (iff_of_true p q)
  · rw [decide_eq_true p, decide_eq_false q, show (true == false) = false from rfl, Bool.cond_false] at e
    exact absurd e (Option.some_ne_none _).symm
  · rw [decide_eq_false p, decide_eq_true q, show (false == true) = false from rfl, Bool.cond_false] at e
    exact absurd e (Option.some_ne_none _).symm
  · rw [decide_eq_false p, decide_eq_false q, show (false == false) = true from rfl, Bool.cond_true] at e
    exact go (Option.some.inj e) (iff_of_false p q)

end AsIfReal.Erfcx
