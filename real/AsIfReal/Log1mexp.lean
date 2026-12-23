import AsIfReal.LogitLog
import AsIf.MathCore.Log1mexpTable
import AsIf.MathCore.Log1mexpSmall

/-! Correct rounding of `as_if_log1mexpf_cr`: `log(1 - e^-x)`, which with the opposite sign is its own inverse. Below 1/4 the proof walks
over the midpoints of the results, from there to 38 it sweeps over the inputs, and above it follows the exponential. -/

namespace AsIfReal.Log1mexp
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p
open AsIfReal.Softplus hiding tailR
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (const Near Make scaleP pointIs pointOk of_pointRange coverOk_sound)
open AsIf.Invsoftplus (logPart slope)
open AsIf.Logit (floorOf first)
open AsIf.Log1mexp
open AsIf.Model (Within)
open AsIfReal.Invsoftplus (real_value binadeOf negative_sum mag_test exp_near)
open AsIfReal.Logit (Inverse of_rate walk_rounds edge_real between quarter binade_bounds ln_rel ln_word ln_add slope_rel code_le)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The function and its inverse -/

/-- `log(1 - e^-x)`. -/
noncomputable def size (x : ℝ) : ℝ := log (1 - exp (-x))

/-- The inverse of the function, `-log(1 - e^t)`. -/
noncomputable def inv (t : ℝ) : ℝ := -log (1 - exp t)

theorem inv_flip (x : ℝ) : inv (-x) = -size x := rfl

theorem sixteenth : real (0x3d800000#32 : W) = 1/16 :=
  (real_const (q := 1/16) (by decide +kernel)).trans (by push_cast; norm_num)

theorem exp_le_pow {X : ℝ} (n : ℕ) (h : X ≤ -(0.6931471808*n)) : exp X ≤ 1/2^n := by
  have l := log_two_lt_d9
  have : (1:ℝ)/2^n = exp (-(log 2*n)) := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  rw [this]
  refine exp_le_exp.mpr (h.trans ?_)
  have : log 2*n ≤ 0.6931471808*n := by gcongr
  linarith

theorem xor_top {n : ℕ} (h : n < 2^31) : n ^^^ 2^31 = 2^31 + n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i 31 with c | rfl | c
  · rw [Nat.testBit_two_pow_add_gt c, decide_eq_false (by omega), Bool.xor_false]
  · rw [Nat.testBit_two_pow_add_eq, decide_eq_true rfl, Bool.xor_true]
  · have a : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) c
    rw [Nat.testBit_lt_two_pow (x := n) (by omega), Nat.testBit_lt_two_pow (x := 2^31+n) (by omega),
      decide_eq_false (by omega)]; rfl

theorem less_pos {t : ℝ} (h : t < 0) : 0 < 1 - exp t := sub_pos.mpr (exp_lt_one_iff.mpr h)

theorem inv_size {x : ℝ} (x0 : 0 < x) : inv (size x) = x := by
  unfold inv size
  rw [exp_log (less_pos (by linarith)), sub_sub_cancel, log_exp, neg_neg]

theorem inv_pos {t : ℝ} (h : t < 0) : 0 < inv t := by
  have := log_neg (less_pos h) (by linarith [exp_pos t])
  unfold inv; linarith

theorem size_neg {x : ℝ} (x0 : 0 < x) : size x < 0 := by
  have := inv_pos (t := -x) (by linarith)
  rw [inv_flip] at this; linarith

/-- The first terms of the series. -/
theorem size_series {x b : ℝ} (x0 : 0 < x) (b0 : 0 ≤ b) (h : b ≤ exp (-x)) (n : ℕ) :
    ∑ i ∈ Finset.range n, b^(i+1)/((i:ℝ)+1) ≤ -size x := by
  have E := exp_pos (-x)
  have hs := hasSum_pow_div_log_of_abs_lt_one (x := exp (-x)) (by rw [abs_of_pos E]; exact exp_lt_one_iff.mpr (by linarith))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_le_hasSum (Finset.range n) (fun i _ => by positivity) hs)
  gcongr

theorem inv_low {t : ℝ} (h : t < 0) : exp t*(1 + exp t/2) ≤ inv t := by
  have a := size_series (x := -t) (b := exp t) (by linarith) (exp_pos t).le (by rw [neg_neg]) 2
  rw [← inv_flip, neg_neg] at a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a
  norm_num at a; linarith

theorem inv_high {t : ℝ} (h : t < 0) : inv t ≤ exp t/(1 - exp t) := by
  have p := less_pos h
  have a := one_sub_inv_le_log_of_pos p
  have : exp t/(1 - exp t) = (1 - exp t)⁻¹ - 1 := by field_simp; ring
  unfold inv; rw [this]; linarith

/-- `e^-x` from above, by a power of `e`. -/
theorem exp_top {x b : ℝ} (n m : ℕ) (n0 : n ≠ 0) (h : (m:ℝ) ≤ n*x) (b0 : 0 ≤ b) (ok : 1 ≤ b^n*2.7182818283^m) : exp (-x) ≤ b := by
  rw [← pow_le_pow_iff_left₀ (exp_pos _).le b0 n0, ← exp_natCast_mul]
  have e : exp (n*(-x)) ≤ 1/exp 1^m := by
    rw [← exp_natCast_mul, one_div, ← exp_neg]; apply exp_le_exp.mpr; linarith
  refine e.trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine ok.trans ?_
  gcongr; exact exp_one_gt_d9.le

theorem exp_bot {x b : ℝ} (n m : ℕ) (n0 : n ≠ 0) (h : n*x ≤ (m:ℝ)) (b0 : 0 ≤ b) (ok : b^n*2.7182818286^m ≤ 1) : b ≤ exp (-x) := by
  rw [← pow_le_pow_iff_left₀ b0 (exp_pos _).le n0, ← exp_natCast_mul]
  have e : 1/exp 1^m ≤ exp (n*(-x)) := by
    rw [← exp_natCast_mul, one_div, ← exp_neg]; apply exp_le_exp.mpr; linarith
  refine le_trans ?_ e
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ ok
  gcongr; exact exp_one_lt_d9.le

theorem inverse : Inverse inv size 1.16 where
  pos := inv_pos
  grow := fun h hb => of_rate (S := inv) (r := fun t => exp t/(1 - exp t)/inv t) inv_pos
    (fun {t} ht => by
      have p := less_pos ht
      have q := inv_pos ht
      have d : HasDerivAt inv (-(-exp t/(1 - exp t))) t := (((hasDerivAt_exp t).const_sub 1).log p.ne').neg
      convert d using 1
      field_simp)
    (fun {t} ht => by
      have q := inv_pos ht
      rw [le_div_iff₀ q]
      linarith [inv_high ht]) h hb
  neg := fun x0 _ => size_neg x0
  back := fun x0 _ => inv_size x0
  close := by
    intro a b d ha hb hS h d1
    have d0 : 0 ≤ d := (abs_nonneg _).trans h
    obtain ⟨h1, h2⟩ := abs_le.mp h
    have A0 := exp_pos a
    have B0 := exp_pos b
    have A1 : exp a ≤ 0.2213 := by
      have e : 1 - exp a = exp (-inv a) := by unfold inv; rw [neg_neg, exp_log (less_pos ha)]
      have := exp_bot (x := 1/4) (b := 0.7787) 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have m := exp_le_exp.mpr (show -(1/4) ≤ -inv a by linarith)
      linarith
    have e := exp_near d0 d1
    have up : exp b ≤ exp a*(1 + 1.00001*d) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left e A0.le)
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have dn : exp a ≤ exp b*(1 + 1.00001*d) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left e B0.le)
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have low := inv_low ha
    unfold inv at *
    generalize exp a = A at *
    generalize exp b = B at *
    have dA0 : 0 ≤ d*A := by positivity
    have dA1 : d*A ≤ 1/2^20*A := by gcongr
    have dB : d*B ≤ d*(A*(1 + 1.00001*d)) := by gcongr
    have ddA : d*(d*A) ≤ 1/2^20*(d*A) := by gcongr
    have near : |(1 - B) - (1 - A)| ≤ 1.0001*d*A := by
      rw [abs_le]; constructor <;> norm_num at up dn dA1 dB ddA ⊢ <;> linarith
    have p : 0 < 0.9999*(1 - A) := by norm_num at A1 ⊢; linarith
    have n := abs_le.mp near
    have c := AsIfReal.Log.log_close (B := 0.9999*(1 - A)) p (by norm_num at n dA1 A1 ⊢; linarith [n.1]) (by norm_num at A1 ⊢; linarith) near
    rw [show -log (1 - B) - -log (1 - A) = -(log (1 - B) - log (1 - A)) by ring, abs_neg]
    refine c.trans ?_
    rw [div_le_iff₀ p]
    have K : 0.8624 ≤ (1 + A/2)*(1 - A) := by
      have : A*A ≤ 0.2213*A := by gcongr
      norm_num at this A1 ⊢; linarith
    calc 1.0001*d*A ≤ 1.16*0.9999*(d*A)*0.8624 := by norm_num; linarith
      _ ≤ 1.16*0.9999*(d*A)*((1 + A/2)*(1 - A)) := by gcongr
      _ = 1.16*d*(A*(1 + A/2))*(0.9999*(1 - A)) := by ring
      _ ≤ 1.16*d*(-log (1 - A))*(0.9999*(1 - A)) := by gcongr

/-! ### The makers -/

theorem less_is {R n d l c : ℕ} {t : Near} {T y : ℝ} {f : Near → ℤ → Bool} (hy : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t T)
    (h : lessNear n d l c R t f = true) : ∃ m k, Is y m (inv T/2^k) ∧ f m k = true := by
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold lessNear at h
  obtain ⟨U, k, hU, h⟩ := exp_is hy hR ht h
  rw [Bool.and_eq_true, decide_eq_true_eq, hold_eq] at h
  obtain ⟨k0, h⟩ := h
  have sh : Is y (AsIf.Softplus.shift k U) (exp T) := by
    have := shift_is k0 y1 hU
    rwa [show exp T/2^k*2^k = exp T by field_simp] at this
  have flip {m : Near} {v : ℝ} (hm : Is y m v) : Is y ⟨scaleP (-1) m.p, m.e⟩ (-v) := by
    unfold Is at hm ⊢
    dsimp only
    rw [line_scale, show -v*2^100 - ((-1 : ℤ) : ℝ)*line m.p y = -(v*2^100 - line m.p y) by push_cast; ring, abs_neg]
    exact hm
  cases b : decide (k ≤ -5)
  · rw [b, cond_f] at h
    obtain ⟨v, hv, h⟩ := sub_is (one_is y) sh h
    obtain ⟨-, L, hL, h⟩ := log_is hy hR hv h
    rw [hold_eq] at h
    exact ⟨_, 0, by rw [zpow_zero, div_one]; exact flip hL, h⟩
  · rw [b, cond_t, hold_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨small, h⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, s = AsIf.Sigmoid1.norm R (AsIf.Softplus.shift k U).p + (AsIf.Softplus.shift k U).e := ⟨_, rfl⟩
    rw [← hs] at small h
    have size := size_of hy sh hs
    have sizeU := size_of hy hU rfl
    obtain ⟨S, hS, h⟩ := logSeries_is hy hR (flip sh) l h
    obtain ⟨r, hr, h⟩ := mul_is hy hR hU hS h
    rw [hold_eq] at h
    refine ⟨_, k, ?_, h⟩
    have half : |-exp T| ≤ 1/2 := by
      rw [abs_neg]
      refine size.trans ?_
      have : (s:ℝ) ≤ ((2^99 : ℕ) : ℝ) := by exact_mod_cast small
      rw [div_le_iff₀ (by positivity)]
      exact this.trans (le_of_eq (by norm_num))
    have near := log_series_near half l
    have P : (0:ℝ) < 2^k := by positivity
    have E0 := exp_pos T
    rw [abs_neg, abs_of_pos E0, ← sub_eq_add_neg] at near
    rw [abs_of_pos E0] at size
    rw [abs_of_pos (by positivity : 0 < exp T/2^k)] at sizeU
    have g := floor_div (a := s^l*(AsIf.Sigmoid1.norm R U.p + U.e)*2) (b := 2^(100*l)) (Nat.pow_pos (by decide))
    have rem : 2*exp T^(l+1)/2^k*2^100 ≤ (s^l*(AsIf.Sigmoid1.norm R U.p + U.e)*2/2^(100*l) : ℕ) + 1 := by
      refine le_trans ?_ g
      calc 2*exp T^(l+1)/2^k*2^100 = 2*exp T^l*(exp T/2^k)*2^100 := by ring
        _ ≤ 2*((s:ℝ)/2^100)^l*(((AsIf.Sigmoid1.norm R U.p + U.e : ℕ) : ℝ)/2^100)*2^100 := by gcongr
        _ = _ := by
          push_cast
          rw [div_pow, ← pow_mul]
          field_simp
    unfold Is at hr ⊢
    dsimp only
    have a : |(inv T/2^k - exp T/2^k*AsIfReal.Softplus.series (-exp T) l 1)*2^100| ≤ 2*exp T^(l+1)/2^k*2^100 := by
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity),
        show inv T/2^k - exp T/2^k*AsIfReal.Softplus.series (-exp T) l 1 =
          -(log (1 - exp T) - -exp T*AsIfReal.Softplus.series (-exp T) l 1)/2^k by unfold inv; ring,
        abs_div, abs_of_pos P, abs_neg]
      gcongr
    have a := abs_le.mp (a.trans rem)
    have hr := abs_le.mp hr
    push_cast at a ⊢
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, hr.1, hr.2]

/-- **The inverse, as a maker.** -/
theorem inv_makes (n d l : ℕ) : Makes (job.inv n d l) (fun t => t < 0) inv :=
  fun _ z _ hR h y hy _ => less_is hy hR (argument_is z y) h

/-- **The function itself, as a maker.** -/
theorem size_makes (n d l c : ℕ) : Makes (sizeAt n d l c) (fun _ => True) (fun x => -size x) :=
  fun _ z _ hR h y hy _ => less_is hy hR (negative_argument z y) h

theorem out {x : W} {f : W → Bool} (h : job.out x f = true) : f (outcome x) = true := outcomeF_sound h

/-! ### The small terms -/

/-- `log(1 - e^-x)` next to 0. -/
theorem size_small {X : ℝ} (x0 : 0 < X) (h : X ≤ 1/16) :
    |size X - (log X + (-X/2 + X^2/24 - X^4/2880 + X^6/181440))| ≤ 1/2^53 := by
  obtain ⟨t, ht⟩ : ∃ t, t = X/2 := ⟨_, rfl⟩
  have t0 : 0 < t := by linarith
  have t1 : t ≤ 1/32 := by linarith
  have X2 : X = 2*t := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = t^2 := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have v1 : v ≤ 1/1024 := by
    rw [hv]; calc t^2 ≤ (1/32)^2 := by gcongr
      _ = _ := by norm_num
  have v2 : v^2 ≤ 1/1024*v := by rw [pow_two]; gcongr
  have v3 : v^3 ≤ 1/1024*v^2 := by rw [show v^3 = v*v^2 by ring]; gcongr
  have v20 : 0 ≤ v^2 := by positivity
  have v30 : 0 ≤ v^3 := by positivity
  -- The hyperbolic sine.
  have a := exp_bound (x := t) (by rw [abs_of_pos t0]; linarith) (n := 10) (by norm_num)
  have b := exp_bound (x := -t) (by rw [abs_neg, abs_of_pos t0]; linarith) (n := 10) (by norm_num)
  rw [abs_neg] at b
  rw [abs_of_pos t0] at a b
  have t9 : t^10 ≤ 1/2^45*t := by
    rw [show t^10 = t^9*t by ring]
    calc t^9*t ≤ (1/32)^9*t := by gcongr
      _ = _ := by norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a b
  norm_num at a b
  have a := abs_le.mp a
  have b := abs_le.mp b
  obtain ⟨r, hr⟩ : ∃ r, r = (exp t - exp (-t))/X := ⟨_, rfl⟩
  have rX : exp t - exp (-t) = r*X := by rw [hr]; field_simp
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + v/6 + v^2/120 + v^3/5040 + v^4/362880 := ⟨_, rfl⟩
  have near1 : |r - Q| ≤ 1/2^66 := by
    have : |(r - Q)*X| ≤ 1/2^66*X := by
      have e : (r - Q)*X = (exp t - exp (-t)) - 2*(t + t^3/6 + t^5/120 + t^7/5040 + t^9/362880) := by rw [sub_mul, ← rX, hQ, hv, X2]; ring
      rw [e, X2, abs_le]
      norm_num at t9 ⊢
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    rw [abs_mul, abs_of_pos x0] at this
    exact le_of_mul_le_mul_right this x0
  -- The exponential of the polynomial.
  obtain ⟨P, hP⟩ : ∃ P, P = v/6 - v^2/180 + v^3/2835 := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; norm_num at v2 v3 ⊢; linarith
  have P1 : P ≤ v/6 := by rw [hP]; norm_num at v2 v3 ⊢; linarith
  have P2 : P ≤ 1/6144 := by linarith
  have c := exp_bound (x := P) (by rw [abs_of_nonneg P0]; linarith) (n := 4) (by norm_num)
  rw [abs_of_nonneg P0] at c
  have P4 : P^4 ≤ (1/6144)^4 := by gcongr
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at c
  norm_num at c P4
  have near2 : |(1 + P + P^2/2 + P^3/6) - Q| ≤ 1/2^56 := by
    have pw (k : ℕ) : 0 ≤ v^k ∧ v^k ≤ (1/1024)^k := ⟨by positivity, by gcongr⟩
    have p4 := pw 4
    have p5 := pw 5
    have p6 := pw 6
    have p7 := pw 7
    have p8 := pw 8
    have p9 := pw 9
    rw [hP, hQ, abs_le]
    norm_num at p4 p5 p6 p7 p8 p9 ⊢
    constructor <;> linarith [p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2, p8.1, p8.2, p9.1, p9.2]
  have near : |r - exp P| ≤ 0.99*(1/2^53) := by
    have a := abs_sub_le r Q (exp P)
    have b := abs_sub_le Q (1 + P + P^2/2 + P^3/6) (exp P)
    rw [abs_sub_comm Q (1 + P + P^2/2 + P^3/6)] at b
    rw [abs_sub_comm (exp P)] at c
    norm_num [-abs_nonneg] at a b near1 near2 c ⊢; linarith
  have e1 : 1 ≤ exp P := one_le_exp P0
  have r1 : 0.99 ≤ r := by have := (abs_le.mp near).1; norm_num at this ⊢; linarith
  have l := AsIfReal.Log.log_close (B := 0.99) (by norm_num) r1 (by linarith) near
  rw [log_exp, mul_div_cancel_left₀ _ (by norm_num)] at l
  have s : size X = -t + (log X + log r) := by
    unfold size
    have : 1 - exp (-X) = exp (-t)*(X*r) := by
      rw [mul_comm X r, ← rX, mul_sub, ← exp_add, ← exp_add, neg_add_cancel, exp_zero, X2]; congr 2; ring
    have rp : 0 < r := by linarith
    rw [this, log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul x0.ne' rp.ne']
  rw [s, show -t + (log X + log r) - (log X + (-X/2 + X^2/24 - X^4/2880 + X^6/181440)) = log r - P by rw [hP, hv, X2]; ring]
  exact l

/-- The sum of the small terms in the arithmetic. -/
theorem small_value {x : W} (fx : finite x) (n : 2^24 ≤ x.toNat % 2^31) (h : |real x| ≤ 1/16) : finite (small x).hi ∧ finite (small x).lo ∧
    |real (small x).hi| ≤ 0.34 ∧ |real (small x).lo| ≤ 0.34/2^24 ∧
    |dv (small x) - (-real x/2 + real x^2/24 - real x^4/2880 + real x^6/181440)| ≤ 0.27/2^48 := by
  have go {w : W} {r : ℕ} (h : |real w| ≤ r/2^160) : Within (Real32.rv w*AsIf.Model.unit - ((0:ℤ) : ℚ)) (r : ℚ) := by
    rw [Softsign.real_rv, le_div_iff₀ (by positivity)] at h
    have h' : |Real32.rv w| * 2^160 ≤ (r:ℚ) := by exact_mod_cast h
    rw [Int.cast_zero, _root_.sub_zero, show AsIf.Model.unit = 2^160 from rfl]
    rw [← abs_of_pos (show (0:ℚ) < 2^160 by positivity), ← abs_mul] at h'
    exact abs_le.mp h'
  obtain ⟨fu, hu⟩ := neg_half n fx
  rw [show fneg 0x3f000000#32 = 0xbf000000#32 by decide] at fu hu
  have h' : |real (fmul 0xbf000000#32 x)| ≤ 1/32 := by
    rw [hu, abs_neg, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; linarith
  obtain ⟨f1, f2, w1, w2, wg⟩ := small_near (x := x)
    ⟨⟨fx, go (h.trans (by push_cast; norm_num))⟩, ⟨fu, go (h'.trans (by push_cast; norm_num))⟩, trivial⟩
  have U : (0:ℝ) < 2^160 := by positivity
  have size {w : W} {n : ℕ} (h : Within (Real32.rv w*AsIf.Model.unit) (n : ℚ)) : |real w| ≤ n/2^160 := by
    have := within_real h
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U, Rat.cast_natCast] at this
    rwa [le_div_iff₀ U]
  have b1 := size w1
  have b2 := size w2
  have near := within_real wg
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv,
    ← Softsign.real_rv, hu, Rat.cast_natCast, ← le_div_iff₀ U] at near
  refine ⟨f1, f2, b1.trans (by push_cast; norm_num), b2.trans (by push_cast; norm_num), ?_⟩
  change |dv (small x) - _| ≤ _ at near
  obtain ⟨X, hX⟩ : ∃ X, X = real x := ⟨_, rfl⟩
  have ser : |-(real x/2) + ((AsIf.LogTools.series smallCoeffs (Real32.rv x) : ℚ) : ℝ) - (-X/2 + X^2/24 - X^4/2880 + X^6/181440)| ≤ 1/2^90 := by
    have X2 : X^2 ≤ 1 := by rw [← sq_abs, hX]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
    have X20 := sq_nonneg X
    have X4 : X^4 ≤ 1 := by rw [show X^4 = (X^2)^2 by ring]; exact pow_le_one₀ X20 X2
    have X40 : 0 ≤ X^4 := by positivity
    have X6 : X^6 ≤ 1 := by rw [show X^6 = (X^2)^3 by ring]; exact pow_le_one₀ X20 X2
    have X60 : 0 ≤ X^6 := by positivity
    rw [hX, Softsign.real_rv]; rw [hX, Softsign.real_rv] at X2 X20 X4 X40 X6 X60
    generalize Real32.rv x = q at *
    simp only [smallCoeffs, AsIf.LogTools.series]
    push_cast
    rw [abs_le]
    norm_num
    constructor <;> linarith
  rw [← hX]
  refine (abs_sub_le _ _ _).trans ((add_le_add near ser).trans ?_)
  push_cast; norm_num

/-! ### The exponential -/

theorem minus_rel {x : W} (fx : finite x) (x0 : 0 < real x) (h : real x ≤ 38) :
    Rel (minus x) (-exp (-real x)) (17.002 + 2.15*real x) := by
  have s := (real_sign x).1 x0
  have e : AsIf.Softplus.negAbs x = fneg x := by
    apply BitVec.eq_of_toNat_eq
    rw [negAbs_code, show fneg x = x ^^^ 0x80000000#32 from rfl, BitVec.toNat_xor]
    have : x.toNat ^^^ (0x80000000#32 : W).toNat = x.toNat + 2^31 := by
      rw [show (0x80000000#32 : W).toNat = 2^31 by decide]
      rw [xor_top s, Nat.add_comm]
    omega
  have R := (exp_part fx (by rwa [abs_of_pos x0])).neg
  rw [abs_of_pos x0] at R
  unfold minus power
  rw [← e]
  exact R

/-- **The logarithm of `1 - e^-x`**, for an upper bound `E` of `e^-x`. -/
theorem middle_value {x : W} {b E τ : ℝ} {k : ℕ} (fx : finite x) (x0 : 1/16 ≤ real x) (xb : real x ≤ b) (b1 : b ≤ 17/4) (hE : exp (-real x) ≤ E)
    (E1 : E ≤ 0.95) (h : (17.002 + 2.15*b)*E + 1.02 ≤ τ*(1 - E)) (τ1 : τ ≤ 10^4) (k1 : k ≤ 60) (lo : 1.001/2^k ≤ 1 - E) :
    finite (middle x).hi ∧ finite (middle x).lo ∧ (1/2^8 ≤ |dv (middle x)| → Ok (middle x)) ∧
      |dv (middle x) - size (real x)| ≤ (7.5*(1 + k) + 6.06 + 1.0001*τ)/2^48 := by
  have R := minus_rel fx (by linarith) (by linarith)
  obtain ⟨f1, r1⟩ := one_word
  have e0 := exp_pos (-real x)
  have e1 : 0.01 ≤ exp (-real x) := (exp_bot (x := 17/4) 4 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
    (exp_le_exp.mpr (by linarith))
  unfold size
  generalize exp (-real x) = e at *
  have u : 0 < 1 - e := by linarith
  have τ0 : 0 ≤ τ := by
    by_contra n
    have a : τ*(1 - E) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have : 0 ≤ (17.002 + 2.15*b)*E := mul_nonneg (by linarith) (by linarith)
    linarith
  have V : |-e + 1| = 1 - e := by rw [abs_of_pos (by linarith)]; ring
  have A := R.addf f1 (by norm_num; linarith) (τ := τ) (by rw [r1, V, abs_neg, abs_of_pos e0]; norm_num; linarith)
    (by rw [r1, abs_one, abs_neg, abs_of_pos e0]; norm_num; linarith)
    (by
      rw [r1, V, abs_neg, abs_of_pos e0]
      have a : (17.002 + 2.15*real x)*e ≤ (17.002 + 2.15*b)*E := by
        refine mul_le_mul (by linarith) hE e0.le (by linarith)
      have c : τ*(1 - E) ≤ τ*(1 - e) := by gcongr
      linarith)
  rw [r1, show -e + 1 = 1 - e by ring] at A
  exact ln_rel A τ0 τ1 k1 (by linarith) (by linarith)

/-! ### Below 1/4 -/

theorem below_test {x : W} (fx : finite x) : flt x 0x3f400000#32 = decide (real x < 3/4) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have c : real 0x3f400000#32 = 3/4 := (real_const (q := 3/4) (by decide +kernel)).trans (by push_cast; norm_num)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← c]
  refine (AsIf.Exp.flt_iff fx (by unfold finite; decide)).trans ?_
  unfold real
  rw [div_lt_div_iff_of_pos_right T, Int.cast_lt]

/-- The unrounded result, next to the exact one. -/
theorem low_value {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) :
    finite (pair x).hi ∧ finite (pair x).lo ∧ dv (pair x) < 0 ∧
      ∃ E : ℝ, |dv (pair x) - size (real x)| ≤ E ∧ 1.16*E ≤ 1.0005*((lossOf (binadeOf x) : ℝ)/2^48) := by
  obtain ⟨i124, -, -⟩ := binade_bounds x0 h
  have x4 := quarter h
  -- The value is below `-1.3`.
  have top : size (real x) ≤ -1.3 := by
    have a : exp (-(1.3:ℝ)) ≤ 0.2726 := exp_top 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b := exp_bot (x := 1/4) (b := 0.7787) 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have c := exp_le_exp.mpr (show -(1/4) ≤ -real x by linarith)
    unfold size
    rw [log_le_iff_le_exp (less_pos (by linarith))]
    have d := exp_bot (x := 1.3) (b := 0.2725) 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  -- It is enough to bound the error.
  suffices ok : finite (pair x).hi ∧ finite (pair x).lo ∧
      ∃ E : ℝ, |dv (pair x) - size (real x)| ≤ E ∧ 1.16*E ≤ 1.0005*((lossOf (binadeOf x) : ℝ)/2^48) by
    obtain ⟨f1, f2, E, e1, e2⟩ := ok
    refine ⟨f1, f2, ?_, E, e1, e2⟩
    have l13 : (lossOf (binadeOf x) : ℝ) ≤ 2^13 := by exact_mod_cast (done.loss _ i124).2
    have : (lossOf (binadeOf x) : ℝ)/2^48 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; norm_num at l13 ⊢; linarith
    have := (abs_le.mp e1).2
    linarith
  obtain ⟨E, E1, ex, L1, L2, o, near⟩ := ln_word fx x0 h
  have E2 : E ≤ 150 := ex.trans (by exact_mod_cast (by (cases Nat.beq (binadeOf x) 0 <;> simp); omega : (cond (Nat.beq (binadeOf x) 0) 150 (127 - binadeOf x) : ℕ) ≤ 150))
  have ax : |real x| = real x := abs_of_pos x0
  unfold pair
  by_cases c : x.toNat < 0x26800000
  · -- `log x` alone.
    rw [show BitVec.ult x 0x26800000#32 = true by rw [BitVec.ult, decide_eq_true_eq]; exact c, cond_t]
    have x50 : real x ≤ 1/2^50 := (code_le (c := 0x26800000#32) (by omega) (by decide) c.le).trans
      (le_of_eq ((real_const (q := 1/2^50) (by decide +kernel)).trans (by push_cast; norm_num)))
    have s := abs_le.mp (size_small x0 (x50.trans (by norm_num)))
    have x2 : real x^2 ≤ 1/2^50*real x := by rw [pow_two]; gcongr
    have x20 := sq_nonneg (real x)
    have x4' : real x^4 ≤ 1/2^50*real x := by
      rw [show real x^4 = real x^2*real x^2 by ring]
      calc real x^2*real x^2 ≤ (1/2^50*(1/2^50))*(1/2^50*real x) := by
            refine mul_le_mul (x2.trans (by gcongr)) x2 x20 (by positivity)
        _ ≤ 1*(1/2^50*real x) := by gcongr; norm_num
        _ = _ := one_mul _
    have x40 : 0 ≤ real x^4 := by positivity
    have x6 : real x^6 ≤ 1/2^50*real x := by
      rw [show real x^6 = real x^2*real x^4 by ring]
      calc real x^2*real x^4 ≤ (1/2^50*(1/2^50))*(1/2^50*real x) := by
            refine mul_le_mul (x2.trans (by gcongr)) x4' x40 (by positivity)
        _ ≤ 1*(1/2^50*real x) := by gcongr; norm_num
        _ = _ := one_mul _
    have x60 : 0 ≤ real x^6 := by positivity
    refine ⟨o.hi, o.lo, (7.5*E + 6.5)/2^48, ?_, ?_⟩
    · have a := abs_sub_le (dv (first x)) (log (real x)) (size (real x))
      have b : |log (real x) - size (real x)| ≤ 1/2^50 := by
        rw [abs_le]; constructor <;> norm_num at s x50 x2 x4' x6 ⊢ <;> linarith [s.1, s.2]
      rw [le_div_iff₀ (by positivity)] at near ⊢
      norm_num [-abs_nonneg] at near a b ⊢; linarith
    · have i75 : binadeOf x ≤ 75 := by unfold binadeOf; omega
      have : 8.7*E + 7.54 ≤ lossOf (binadeOf x) := by
        generalize binadeOf x = i at *
        unfold lossOf
        cases z : Nat.beq i 0
        · rw [z, cond_f] at ex
          rw [cond_f, Nat.ble_eq_true_of_le i75, cond_t]
          push_cast; norm_num at ex ⊢; linarith
        · rw [cond_t]; norm_num at E2 ⊢; linarith
      have P : (0:ℝ) ≤ lossOf (binadeOf x) := Nat.cast_nonneg _
      rw [← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      norm_num at this ⊢; linarith
  rw [show BitVec.ult x 0x26800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact c, cond_f]
  by_cases d : x.toNat < 0x3d800000
  · -- `log x` and the small terms.
    rw [show BitVec.ult x 0x3d800000#32 = true by rw [BitVec.ult, decide_eq_true_eq]; exact d, cond_t]
    have x16 : real x ≤ 1/16 := (code_le (c := 0x3d800000#32) (by omega) (by decide) d.le).trans
      sixteenth.le
    obtain ⟨f1, f2, b1, b2, e⟩ := small_value fx (by omega) (by rwa [ax])
    obtain ⟨A, err⟩ := ln_add o rfl L1 L2 E2 near f1 f2 b1 b2 e
    refine ⟨A.hi, A.lo, (9.6*E + 5.31)/2^48, ?_, ?_⟩
    · have a := abs_sub_le (dv (low x)) (log (real x) + (-real x/2 + real x^2/24 - real x^4/2880 + real x^6/181440)) (size (real x))
      have b := size_small x0 x16
      rw [abs_sub_comm] at b
      change |dv (low x) - _| ≤ _ at err
      rw [le_div_iff₀ (by positivity)] at err ⊢
      norm_num [-abs_nonneg] at err a b ⊢; linarith
    · have : 11.136*E + 6.16 ≤ lossOf (binadeOf x) := by
        have i75 : 76 ≤ binadeOf x := by unfold binadeOf; omega
        have i121 : binadeOf x ≤ 121 := by unfold binadeOf; omega
        generalize binadeOf x = i at *
        unfold lossOf
        rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f, show Nat.ble i 75 = false by
          rw [Bool.eq_false_iff]; intro t; have := Nat.le_of_ble_eq_true t; omega, cond_f, Nat.ble_eq_true_of_le i121, cond_t]
        rw [show Nat.beq i 0 = false by rw [← Bool.not_eq_true, Nat.beq_eq]; omega, cond_f] at ex
        have q : (6:ℝ) ≤ ((127 - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 127 - i)
        push_cast; norm_num at ex ⊢; linarith
      have P : (0:ℝ) ≤ lossOf (binadeOf x) := Nat.cast_nonneg _
      rw [← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      norm_num at this ⊢; linarith
  -- The logarithm of `1 - e^-x`.
  rw [show BitVec.ult x 0x3d800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact d, cond_f, below_test fx,
    decide_eq_true (by linarith), cond_t]
  have x16 : 1/16 ≤ real x := sixteenth.symm.le.trans
    (code_le (x := 0x3d800000#32) (by decide) (by omega) (not_lt.mp d))
  by_cases e : x.toNat < 0x3e000000
  · have x8 : real x ≤ 1/8 := (code_le (c := 0x3e000000#32) (by omega) (by decide) e.le).trans
      (le_of_eq ((real_const (q := 1/8) (by decide +kernel)).trans (by push_cast; norm_num)))
    obtain ⟨f1, f2, -, near⟩ := middle_value (b := 1/8) (E := 0.93942) (τ := 284.7) (k := 5) fx x16 x8 (by norm_num)
      (exp_top 16 1 (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨f1, f2, _, near, ?_⟩
    rw [show binadeOf x = 122 by unfold binadeOf; omega, show lossOf 122 = 390 by decide]; push_cast; norm_num
  · have x8 : 1/8 ≤ real x := (le_of_eq ((real_const (q := 1/8) (by decide +kernel)).trans (by push_cast; norm_num)).symm).trans
      (code_le (x := 0x3e000000#32) (by decide) (by omega) (not_lt.mp e))
    obtain ⟨f1, f2, -, near⟩ := middle_value (b := 1/4) (E := 0.8825) (τ := 140.5) (k := 4) fx x16 x4.le (by norm_num)
      (exp_top 8 1 (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨f1, f2, _, near, ?_⟩
    rw [show binadeOf x = 123 by unfold binadeOf; omega, show lossOf 123 = 215 by decide]; push_cast; norm_num

/-- **`0 < x < 1/4`**, outside the table. -/
theorem low_rounds {x : W} (fx : finite x) (x0 : 0 < real x) (h : x.toNat < 0x3e800000) (ordinary : x ∉ hardWords) :
    Rounds (size (real x)) (outcome x) := by
  obtain ⟨f1, f2, neg, E, near, small⟩ := low_value fx x0 h
  obtain ⟨s, N⟩ := negative_sum f1 f2 neg
  exact .inr ⟨size_neg x0, s, walk_rounds done inverse inv_makes out (by norm_num) x0 h ordinary N
    (by rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg]) small⟩

/-! ### From 1/4 to 38 -/

/-- The result where `e^-x` is small. -/
theorem slope_value {x : W} (fx : finite x) (x0 : 0 < real x) (x1 : real x < 38) (h : |real (minus x).hi| < 1/2^6) :
    Rel (asif_df_mul (slope (minus x)) (minus x)) (size (real x)) (48 + 2.15*real x) := by
  have R := minus_rel fx x0 x1.le
  have e0 : (1:ℝ)/2^56 ≤ exp (-real x) := le_trans (by norm_num) (exp_low.trans (exp_le_exp.mpr (by linarith)))
  have b := (R.hi (by norm_num; linarith)).1
  rw [abs_neg, abs_of_pos (exp_pos _)] at b
  have s := slope_rel R (by linarith) (by linarith) (by linarith) (by norm_num [-abs_nonneg] at b h ⊢; linarith)
  rw [← sub_eq_add_neg] at s
  exact s.mono (by linarith)

/-- One line of the table `zones`: `a ≤ 4x < b`, and an error of `e` units. -/
theorem zone_value {x : W} {a b e k : ℕ} {E l τ : ℝ} (fx : finite x) (x4 : 1/4 ≤ real x) (xa : (a:ℝ)/4 ≤ real x) (xb : real x ≤ (b:ℝ)/4) (b17 : b ≤ 17)
    (hE : exp (-((a:ℝ)/4)) ≤ E) (hl : l ≤ exp (-((b:ℝ)/4))) (l0 : 0 ≤ l) (E1 : E ≤ 0.95) (h : (17.002 + 2.15*((b:ℝ)/4))*E + 1.02 ≤ τ*(1 - E))
    (τ1 : τ ≤ 10^4) (k1 : k ≤ 60) (lo : 1.001/2^k ≤ 1 - E) (e58 : 58 ≤ e)
    (fin : 7.5*(1 + k) + 6.06 + 1.0001*τ ≤ e*∑ i ∈ Finset.range 8, l^(i+1)/((i:ℝ)+1)) :
    finite (pair x).hi ∧ finite (pair x).lo ∧ |dv (pair x) - size (real x)| ≤ (e:ℝ)/2^48*(-size (real x)) := by
  have b17 : (b:ℝ) ≤ 17 := by exact_mod_cast b17
  have s := size_series (x := real x) (by linarith) l0 (hl.trans (exp_le_exp.mpr (by linarith))) 8
  have code : 0x3d800000 ≤ x.toNat := by
    by_contra n
    have := (code_le (c := 0x3d800000#32) (x := x) (by omega) (by decide) (not_le.mp n).le).trans
      sixteenth.le
    norm_num at this; linarith
  unfold pair
  rw [show BitVec.ult x 0x26800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr (le_trans (by decide) code), cond_f,
    show BitVec.ult x 0x3d800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr code, cond_f, below_test fx]
  obtain ⟨g1, g2, -, near⟩ := middle_value fx (by linarith) xb (by linarith) ((exp_le_exp.mpr (by linarith)).trans hE) E1 h τ1 k1 lo
  have near : |dv (middle x) - size (real x)| ≤ (e:ℝ)/2^48*(-size (real x)) := by
    refine near.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    refine fin.trans ?_
    gcongr
  by_cases c : real x < 3/4
  · rw [decide_eq_true c, cond_t]
    exact ⟨g1, g2, near⟩
  · rw [decide_eq_false c, cond_f]
    have R := minus_rel fx (by linarith) (by linarith)
    unfold logPart
    rw [mag_test R.ok.hi]
    by_cases d : |real (minus x).hi| < 1/2^6
    · rw [decide_eq_true d, cond_t]
      have S := slope_value fx (by linarith) (by linarith) d
      refine ⟨S.ok.hi, S.ok.lo, S.err.trans ?_⟩
      rw [abs_of_neg (size_neg (by linarith))]
      have := size_neg (x := real x) (by linarith)
      have e58 : (58:ℝ) ≤ e := by exact_mod_cast e58
      gcongr
      · linarith
      · linarith
    · rw [decide_eq_false d, cond_f]
      exact ⟨g1, g2, near⟩

/-- What a fitting span says about the errors. -/
theorem span_value {d : Direct} (fit : d.fits = true) {x : W} (fx : finite x) (x4 : 1/4 ≤ real x) (x38 : real x < 38) {s : ℤ}
    (hX : real x*2^d.r.g = s) (lo : d.r.lo ≤ s) (hi : s < d.r.hi) :
    d.r.sound = true ∧ finite (pair x).hi ∧ finite (pair x).lo ∧ |dv (pair x) - size (real x)| ≤ (d.r.rel:ℝ)/2^80*(-size (real x)) := by
  have G : (0:ℝ) < 2^d.r.g := by positivity
  have neg := size_neg (x := real x) (by linarith)
  unfold Direct.fits at fit
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at fit
  obtain ⟨⟨⟨sound, -⟩, -⟩, fit⟩ := fit
  refine ⟨sound, ?_⟩
  rcases fit with fit | fit
  · obtain ⟨⟨a, b, e⟩, mem, ok⟩ := List.any_eq_true.mp fit
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
    obtain ⟨⟨ha, hb⟩, he⟩ := ok
    have xa : (a:ℝ)/4 ≤ real x := by
      have : ((a*2^d.r.g : ℕ) : ℤ) ≤ 4*s := by omega
      have : ((a*2^d.r.g : ℕ) : ℝ) ≤ 4*s := by exact_mod_cast this
      push_cast at this
      rw [← hX] at this
      refine le_of_mul_le_mul_right ?_ G
      linarith
    have xb : real x ≤ (b:ℝ)/4 := by
      have : 4*s ≤ ((b*2^d.r.g : ℕ) : ℤ) := by omega
      have : 4*(s:ℝ) ≤ ((b*2^d.r.g : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      rw [← hX] at this
      refine le_of_mul_le_mul_right ?_ G
      linarith
    have he : (e:ℝ)/2^48 ≤ (d.r.rel:ℝ)/2^80 := by
      have : (e:ℝ)*2^32 ≤ d.r.rel := by exact_mod_cast he
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num at this ⊢; linarith
    suffices ok : finite (pair x).hi ∧ finite (pair x).lo ∧ |dv (pair x) - size (real x)| ≤ (e:ℝ)/2^48*(-size (real x)) from
      ⟨ok.1, ok.2.1, ok.2.2.trans (mul_le_mul_of_nonneg_right he (by linarith))⟩
    simp only [zones, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact zone_value (E := 0.7789) (l := 0.6065) (τ := 68.3) (k := 3) fx x4 xa xb (by norm_num) (exp_top 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.6066) (l := 0.4723) (τ := 31.3) (k := 2) fx x4 xa xb (by norm_num) (exp_top 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.4724) (l := 0.3678) (τ := 19.09) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.3679) (l := 0.2231) (τ := 13.39) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.2232) (l := 0.1353) (τ := 7.44) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.1354) (l := 0.082) (τ := 4.69) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.0821) (l := 0.0497) (τ := 3.21) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.0498) (l := 0.0301) (τ := 2.36) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.0302) (l := 0.0183) (τ := 1.85) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    · exact zone_value (E := 0.0184) (l := 0.0142) (τ := 1.53) (k := 1) fx x4 xa xb (by norm_num) (exp_top 4 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (exp_bot 4 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at fit
    obtain ⟨ha, hr⟩ := fit
    have xa : 17/4 ≤ real x := by
      have : ((17*2^d.r.g : ℕ) : ℤ) ≤ 4*s := by omega
      have : ((17*2^d.r.g : ℕ) : ℝ) ≤ 4*s := by exact_mod_cast this
      push_cast at this
      rw [← hX] at this
      refine le_of_mul_le_mul_right ?_ G
      linarith
    have code : 0x3d800000 ≤ x.toNat := by
      by_contra n
      have := (code_le (c := 0x3d800000#32) (x := x) (by omega) (by decide) (not_le.mp n).le).trans
        sixteenth.le
      norm_num at this; linarith
    have R := minus_rel fx (by linarith) x38.le
    have h : |real (minus x).hi| < 1/2^6 := by
      have a := (R.hi (by norm_num; linarith)).2
      rw [abs_neg, abs_of_pos (exp_pos _)] at a
      have b : exp (-real x) ≤ 0.0143 := exp_top 4 17 (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
      norm_num [-abs_nonneg] at a b ⊢; linarith
    have S := slope_value fx (by linarith) x38 h
    unfold pair logPart
    rw [show BitVec.ult x 0x26800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr (le_trans (by decide) code), cond_f,
      show BitVec.ult x 0x3d800000#32 = false by rw [BitVec.ult, decide_eq_false_iff_not]; exact not_lt.mpr code, cond_f, below_test fx,
      decide_eq_false (by linarith), cond_f, mag_test R.ok.hi, decide_eq_true h, cond_t]
    refine ⟨S.ok.hi, S.ok.lo, S.err.trans ?_⟩
    rw [abs_of_neg neg]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have hs : s ≤ d.r.hi - 1 := by omega
    have hr : (960*2^d.r.g + 43*s)*2^32 ≤ 20*(d.r.rel : ℤ)*2^d.r.g := le_trans (by gcongr) hr
    have hr : (960*2^d.r.g + 43*(s:ℝ))*2^32 ≤ 20*(d.r.rel : ℝ)*2^d.r.g := by exact_mod_cast hr
    rw [← hX] at hr
    have hr : (960 + 43*real x)*2^32 ≤ 20*(d.r.rel : ℝ) := le_of_mul_le_mul_right (by linarith) G
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at hr ⊢; linarith

/-- One input, computed on its own. -/
theorem point_rounds {c g : ℕ} {s : ℤ} {x : W} (x0 : 0 < real x) (hX : real x*2^g = s) (w : AsIf.Exp.wordOf g s = x)
    (ordinary : x ∉ hardWords) (ok : pointOk (sizeOne c) hardWords magF g s = true) : Rounds (size (real x)) (outcome x) := by
  rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
  have ok := ok.resolve_left (fun c => ordinary (List.contains_iff_mem.mp c))
  have ok := outcomeF_sound ok
  rw [Bool.and_eq_true, Nat.ble_eq] at ok
  refine .inr ⟨size_neg x0, ok.1, ?_⟩
  exact point_nearest (size_makes 1 12 14 c) (y := outcome x &&& 0x7fffffff#32) (by rw [AsIf.MathCore.mag_eq]; exact ok.2) hX trivial

/-- **`1/4 ≤ x < 38`**, outside the table. -/
theorem direct_rounds {x : W} (fx : finite x) (h1 : 0x3e800000 ≤ x.toNat) (h2 : x.toNat < 0x42180000) (ordinary : x ∉ hardWords) :
    Rounds (size (real x)) (outcome x) := by
  have m : x.toNat % 2^31 = x.toNat := by omega
  have x4 : 1/4 ≤ real x := (le_of_eq ((real_const (q := 1/4) (by decide +kernel)).trans (by push_cast; norm_num)).symm).trans
    (code_le (x := 0x3e800000#32) (by decide) (by omega) h1)
  have x0 : 0 < real x := by linarith
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  rw [m] at hg hs
  have sp : s = ((2^23 + x.toNat % 2^23 : ℕ) : ℤ) := by omega
  have x38 : real x < 38 := by
    have T : (0:ℝ) < 2^149 := by positivity
    rw [real_value (by omega), div_lt_iff₀ T]
    have a : value F.n x.toNat < value F.n 0x42180000 := by
      refine Nat.lt_of_le_of_ne (value_le.mpr (by omega)) fun z => ?_
      have := value_le |>.mp (le_of_eq z.symm)
      omega
    rw [show value F.n 0x42180000 = 38*2^149 by decide +kernel] at a
    exact_mod_cast a
  obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (s := s) direct_cover h1 h2 (by omega : g = 150 - x.toNat/2^23) (by rw [cond_f]; exact sp)
  obtain ⟨d, md, rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨l, swept⟩, points⟩ := all_directs d md
  have hX' : real x*2^d.r.g = s := by rw [rg]; exact hX
  obtain ⟨sound, f1, f2, near⟩ := span_value (List.all_eq_true.mp directs_fit d md) fx x4 x38 hX' rlo rhi
  by_cases sk : (s - d.r.lo).toNat ∈ d.r.skip
  · exact point_rounds x0 hX' (by rw [rg]; exact w) ordinary (of_pointRange points sk rlo rhi)
  obtain ⟨-, far⟩ := span_far (size_makes d.r.n l l d.c) sound swept rlo rhi sk hX' trivial
  have rel : (d.r.rel:ℝ)/2^80 ≤ 1/2 := by
    simp only [AsIf.Sigmoid1.Span.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
    have : (d.r.rel:ℝ) ≤ 2^53 := by exact_mod_cast sound.1.1.2
    rw [div_le_iff₀ (by positivity)]; exact this.trans (by norm_num)
  have V0 := size_neg x0
  have small : (d.r.rel:ℝ)/2^80*(-size (real x)) ≤ 1/2*(-size (real x)) := by gcongr; linarith
  have near' := abs_le.mp near
  obtain ⟨sgn, N⟩ := negative_sum f1 f2 (by linarith [near'.2])
  refine .inr ⟨V0, sgn, nearest_of_far N ?_ far⟩
  rwa [show -dv (pair x) - -size (real x) = -(dv (pair x) - size (real x)) by ring, abs_neg]

/-! ### The table, and the large inputs -/

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) (x0 : 0 < real x) : Rounds (size (real x)) (as_if_log1mexpf_cr x) := by
  have ok := List.all_eq_true.mp entries_ok x h
  have hy : (as_if_log1mexpf_cr x &&& 0x7fffffff#32).toNat = (as_if_log1mexpf_cr x).toNat % 2^31 := AsIf.MathCore.mag_eq _
  rw [← hy] at ok
  generalize as_if_log1mexpf_cr x = y at *
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨⟨x1, x2⟩, sgn⟩, ok⟩ := ok
  refine .inr ⟨size_neg x0, sgn.le, ?_⟩
  by_cases c : x.toNat < 0x3e800000
  · rw [Nat.blt_eq.mpr c, cond_t] at ok
    have x4 := (quarter c).le
    unfold Logit.Job.backIs at ok
    rw [Bool.and_eq_true] at ok
    have a1 := (edge_real inv_makes ok.1).2 rfl
    have a2 := (edge_real inv_makes ok.2).1 rfl
    have vx : (((val x).toNat : ℕ) : ℝ)/2^149 = real x := by
      have : 0 ≤ val x := (val_code x).2.1 (by omega)
      unfold real
      congr 1
      have e : (((val x).toNat : ℕ) : ℤ) = val x := Int.toNat_of_nonneg this
      exact_mod_cast congrArg (Int.cast (R := ℝ)) e
    rw [vx] at a1 a2
    have code : 0 < (y &&& 0x7fffffff#32).toNat ∧ (y &&& 0x7fffffff#32).toNat ≤ 0x7f800000 := by
      have b := ok.1
      unfold Logit.Job.edgeAt at b
      simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at b
      have := b.1.1
      have := b.1.2
      omega
    have S := inv_pos (neg_neg_of_pos (Asin.cut_pos (y &&& 0x7fffffff#32).toNat))
    have S' := inv_pos (neg_neg_of_pos (Asin.cut_pos ((y &&& 0x7fffffff#32).toNat - 1)))
    refine between inverse x0 x4 code.1 code.2 rfl ?_ ?_
    · push_cast at a2; norm_num at a2 ⊢; linarith
    · push_cast at a1; norm_num at a1 ⊢; linarith
  · rw [show Nat.blt x.toNat 0x3e800000 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact c, cond_f] at ok
    unfold AsIf.Sigmoid1.hardOk at ok
    extract_lets g m s at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
    exact point_nearest (size_makes 1 12 14 1) ok.2 (word_real ok.1.2 ok.1.1) trivial

/-- The function and the exponential, for a small `e = e^-x`. -/
theorem size_exp {X : ℝ} (h : 38 ≤ X) : exp (-X) ≤ -size X ∧ -size X ≤ exp (-X)*(1 + 2*exp (-X)) ∧ exp (-X) ≤ 1/2^54 := by
  have E := exp_pos (-X)
  have e : exp (-X) ≤ 1/2^54 := by
    have := exp_le_pow (X := -X) 54 (by norm_num; linarith)
    exact this
  have a := inv_low (t := -X) (by linarith)
  have b := inv_high (t := -X) (by linarith)
  rw [inv_flip] at a b
  have sq : 0 ≤ exp (-X)*exp (-X) := by positivity
  refine ⟨by linarith, b.trans ?_, e⟩
  rw [div_le_iff₀ (by norm_num at e ⊢; linarith)]
  have : exp (-X)*exp (-X) ≤ 1/2^54*exp (-X) := by gcongr
  have c : exp (-X)*(exp (-X)*exp (-X)) ≤ 1/2*(exp (-X)*exp (-X)) :=
    mul_le_mul_of_nonneg_right (e.trans (by norm_num)) sq
  linarith

/-- **`38 ≤ x < 104`**: no midpoint lies between the function and `e^-x`. The sweeps are the ones of `softplusf`. -/
theorem large_rounds {x : W} (fx : finite x) (lo : 38 ≤ real x) (hi : real x < 104) :
    Nearest (-size (real x)) (as_if_expf_cr (fneg x)) := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = fneg x := ⟨_, rfl⟩
  have fz : finite z := by rw [hz]; exact finite_neg fx
  have rz : real z = -real x := by rw [hz, real_neg]
  rw [← hz]
  have N := expf_correct fz
  have a : |real z| = real x := by rw [rz, abs_neg, abs_of_pos (by linarith)]
  have h2 : z.toNat % 2^31 < 0x42d00000 := code_below (n := 104*2^149) (by decide +kernel) (by
    rw [show ((104*2^149 : ℕ) : ℝ)/2^149 = 104 by norm_num, a]; exact hi)
  have h1 : 0x42180000 ≤ z.toNat % 2^31 := by
    have : value F.n 0x42180000 ≤ (val z).natAbs := by
      have b : 38 ≤ |real z| := by rw [a]; exact lo
      unfold real at b
      rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T] at b
      rw [show value F.n 0x42180000 = 38*2^149 by decide +kernel]
      exact_mod_cast b
    rw [(val_code z).1] at this; exact value_le.mp this
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := z) (by omega) (by omega)
  have hX := word_real (by omega) e
  obtain ⟨b1, b2, b3⟩ := size_exp lo
  have c1 := (softplus_exp (real z)).1
  have c2 := (softplus_exp (real z)).2
  have P := Softplus.exp_rounds fz (by rw [rz]; linarith) (by rw [rz]; linarith)
  -- One of the two spans, without a skipped input.
  have go {r : AsIf.Sigmoid1.Span} (rg : r.g = g) (sound : r.sound = true)
      (swept : r.part (AsIf.Softplus.softplusAt r.n 6 8) 0 r.count = true)
      (rel : r.rel = 2^32) (rlo : r.lo ≤ s) (rhi : s < r.hi) (sk : (s - r.lo).toNat ∉ r.skip) :
      Nearest (-size (real x)) (as_if_expf_cr z) := by
    subst rg
    obtain ⟨F0, far⟩ := span_far (softplus_makes r.n 6 8) sound swept rlo rhi sk hX trivial
    rw [rz] at F0 far P c1 c2
    rw [rel] at far
    generalize softplus (-real x) = V at *
    generalize exp (-real x) = u at *
    generalize -size (real x) = Y at *
    have u0 : 0 < u := F0.trans_le c1
    have uu : u*u ≤ 1/2^54*u := by gcongr
    have uV : u*V ≤ u*u := by gcongr
    have near : |V - Y| ≤ 1/2^50*V := by
      rw [abs_le]; constructor <;> norm_num at uu uV b2 ⊢ <;> linarith
    refine nearest_of_far P near fun i => ?_
    have a := abs_sub_le V Y (cut i)
    have b := far i
    push_cast at b
    norm_num [-abs_nonneg] at a b near F0 ⊢; linarith
  have cases : g = 17 ∨ g = 18 := by omega
  have up : s ≤ -38*2^g := by
    have : (s:ℝ) ≤ ((-38*2^g : ℤ) : ℝ) := by
      rw [← hX, rz]; push_cast
      have : (0:ℝ) < 2^g := by positivity
      nlinarith
    exact_mod_cast this
  have dn : -104*2^g < s := by
    have : ((-104*2^g : ℤ) : ℝ) < s := by
      rw [← hX, rz]; push_cast
      have : (0:ℝ) < 2^g := by positivity
      nlinarith
    exact_mod_cast this
  rcases cases with rfl | rfl
  · by_cases sk : (s - (-13631487)).toNat ∈ AsIf.Softplus.low0.skip
    · have ok := List.all_eq_true.mp AsIf.Softplus.low0_points _ sk
      have e : (s - (-13631487)).toNat = 1906791 := List.mem_singleton.mp sk
      rw [AsIf.Softplus.sameAt, Bool.and_eq_true, e] at ok
      have hs : s = -13631487 + ((1906791 : ℕ) : ℤ) := by omega
      have y := N.unique (point_nearest (exp_makes 1 12) (y := 0x000f6dce#32) ok.1 (by have h := hX; rw [hs] at h; exact h) trivial)
      rw [y]
      refine point_nearest (size_makes 1 12 14 1) (y := 0x000f6dce#32) large_point (g := 17) (s := 11724696) ?_ trivial
      rw [rz, hs] at hX
      push_cast at hX ⊢; linarith
    · exact go (r := AsIf.Softplus.low0) rfl AsIf.Softplus.low_sound.1 AsIf.Softplus.low0_clear rfl
        (by change (-13631487 : ℤ) ≤ s; omega) (by change s < (-8388607 : ℤ); omega) sk
  · exact go (r := AsIf.Softplus.low1) rfl AsIf.Softplus.low_sound.2 AsIf.Softplus.low1_clear rfl
      (by change (-16777215 : ℤ) ≤ s; omega) (by change s < (-9961471 : ℤ); omega) List.not_mem_nil

end AsIfReal.Log1mexp

namespace AsIfReal
open AsIf AsIf.Log1mexp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1

set_option maxRecDepth 10000

/-- **`as_if_log1mexpf_cr` is correctly rounded.** For every finite `x > 0`, subnormals included, the result is the binary32 number nearest to
`log(1 - e^-x)`, ties to even, with the sign of the exact value and gradual underflow to `-0`. -/
theorem log1mexpf_correct {x : BitVec 32} (fx : finite x) (x0 : 0 < real x) : Rounds (log (1 - exp (-real x))) (as_if_log1mexpf_cr x) := by
  change Rounds (AsIfReal.Log1mexp.size (real x)) _
  have T : (0:ℝ) < 2^149 := by positivity
  have s := (AsIfReal.Softsign.real_sign x).1 x0
  have rx := AsIfReal.Invsoftplus.real_value s
  have fin : x.toNat < 0x7f800000 := by unfold finite at fx; change x.toNat % 2^31 < 0x7f800000 at fx; omega
  have p0 : 0 < x.toNat := by
    by_contra n
    rw [show x.toNat = 0 by omega, show value F.n 0 = 0 by decide +kernel] at rx
    simp at rx; linarith
  have neg := AsIfReal.Log1mexp.size_neg x0
  -- The words of the large results.
  have flip {y : BitVec 32} (N : Nearest (-AsIfReal.Log1mexp.size (real x)) y) : Rounds (AsIfReal.Log1mexp.size (real x)) (fneg y) := by
    have t := N.1
    have e : fneg y = y ^^^ 0x80000000#32 := rfl
    have w : (fneg y).toNat = y.toNat + 2^31 := by
      rw [e, BitVec.toNat_xor, show (0x80000000#32 : BitVec 32).toNat = 2^31 by decide]
      rw [AsIfReal.Log1mexp.xor_top (by omega), Nat.add_comm]
    refine .inr ⟨neg, by omega, ?_⟩
    have : fneg y &&& 0x7fffffff#32 = y := by
      apply BitVec.eq_of_toNat_eq
      rw [AsIf.MathCore.mag_eq, w]; omega
    rwa [this]
  by_cases hard : x ∈ hardWords
  · exact AsIfReal.Log1mexp.hard_rounds hard x0
  rw [unfolded]
  by_cases c : x.toNat < 0x42180000
  · rw [of_ordinary p0 c hard]
    by_cases q : x.toNat < 0x3e800000
    · exact AsIfReal.Log1mexp.low_rounds fx x0 q hard
    · exact AsIfReal.Log1mexp.direct_rounds fx (by omega) c hard
  by_cases d : x.toNat < 0x42d00000
  · rw [of_large (by omega) d]
    refine flip (AsIfReal.Log1mexp.large_rounds fx ?_ ?_)
    · rw [rx, le_div_iff₀ T]
      have a : value F.n 0x42180000 ≤ value F.n x.toNat := value_le.mpr (by omega)
      rw [show value F.n 0x42180000 = 38*2^149 by decide +kernel] at a
      exact_mod_cast a
    · rw [rx, div_lt_iff₀ T]
      have a : value F.n x.toNat < value F.n 0x42d00000 := by
        refine Nat.lt_of_le_of_ne (value_le.mpr (by omega)) fun z => ?_
        have := value_le |>.mp (le_of_eq z.symm)
        omega
      rw [show value F.n 0x42d00000 = 104*2^149 by decide +kernel] at a
      exact_mod_cast a
  · rw [of_huge (by omega) (by omega)]
    have x104 : 104 ≤ real x := by
      rw [rx, le_div_iff₀ T]
      have a : value F.n 0x42d00000 ≤ value F.n x.toNat := value_le.mpr (by omega)
      rw [show value F.n 0x42d00000 = 104*2^149 by decide +kernel] at a
      exact_mod_cast a
    have N : Nearest (-AsIfReal.Log1mexp.size (real x)) 0#32 := by
      refine nearest_zero ?_
      obtain ⟨-, b, e⟩ := AsIfReal.Log1mexp.size_exp (X := real x) (by linarith)
      have a : exp (-real x) ≤ 1/2^150*0.99 := by
        have a := AsIfReal.Log1mexp.exp_le_pow (X := -real x + 0.02) 150 (by norm_num; linarith)
        have c : 1.02 ≤ exp (0.02:ℝ) := by have := add_one_le_exp (0.02:ℝ); linarith
        rw [exp_add] at a
        have p := exp_pos (-real x)
        have : exp (-real x)*1.02 ≤ exp (-real x)*exp 0.02 := by gcongr
        norm_num at a this ⊢; linarith
      calc -AsIfReal.Log1mexp.size (real x) ≤ exp (-real x)*(1 + 2*exp (-real x)) := b
        _ ≤ 1/2^150*0.99*(1 + 2*(1/2^54)) := by gcongr
        _ ≤ _ := by norm_num
    have := flip N
    rwa [show fneg 0#32 = 0x80000000#32 by decide] at this

/-- The other inputs: zeros of both signs give `-inf`, `+inf` gives `-0`, negative numbers and `-inf` give the NaN `0x7fc00000`, and a NaN
gives a NaN. -/
theorem log1mexpf_special : as_if_log1mexpf_cr 0#32 = 0xff800000#32 ∧ as_if_log1mexpf_cr 0x80000000#32 = 0xff800000#32 ∧
    as_if_log1mexpf_cr 0x7f800000#32 = 0x80000000#32 ∧
    (∀ x : BitVec 32, 0x80000000 < x.toNat → x.toNat ≤ 0xff800000 → as_if_log1mexpf_cr x = 0x7fc00000#32) ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_log1mexpf_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, ?_, fun x h1 h2 => ?_, fun x h => ?_⟩
  · rw [unfolded]; exact of_zero (by decide) _ _
  · rw [unfolded]; exact of_zero (by decide) _ _
  · rw [unfolded]; exact of_huge (by decide) (by decide) _ _
  · rw [unfolded]; exact of_negative (by omega) (by omega) h1.le _ _
  · rw [unfolded, of_nan h]
    exact Hypot1.nan_add h

end AsIfReal
