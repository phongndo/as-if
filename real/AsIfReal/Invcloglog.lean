import Mathlib.Analysis.Complex.ExponentialBounds
import AsIfReal.Exprel
import AsIfReal.GeluTanh
import AsIf.MathCore.InvcloglogTable

/-! Correct rounding of `as_if_invcloglogf_cr`: `1 - e^(-e^x)`. -/

namespace AsIfReal.Invcloglog
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p AsIfReal.Softplus
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (Near Make Span pointIs pointOk of_pointRange coverOk_sound scaleP rateWords)
open AsIf.Softplus (scaled)
open AsIf.Exp (power scaleOf product)
open AsIf.Invcloglog (cloglogAt grow tail third second first low rest high last outcome units)
open AsIfReal.Exprel (ratio ratio_ne ratio_pos ratio_series Rel.near coefficients flt_real power_exponent)
open AsIfReal.GeluTanh (power_exact power_shift rate_rel mul_own)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### The function -/

noncomputable def cloglog (X : ℝ) : ℝ := 1 - exp (-exp X)

theorem cloglog_ratio (X : ℝ) : cloglog X = exp X*ratio (-exp X) := by
  have E := exp_pos X
  rw [ratio_ne (by linarith)]
  unfold cloglog; field_simp; ring

theorem cloglog_pos (X : ℝ) : 0 < cloglog X := by
  rw [cloglog_ratio]; exact mul_pos (exp_pos X) (ratio_pos _)

/-! ### The maker -/

theorem grow_is {y v : ℝ} {m : Near} {k : ℤ} (y1 : |y| ≤ 1) (h : Is y m (v/2^k)) : Is y (grow k m) v := by
  unfold grow
  cases c : decide (k ≤ 0)
  · have k0 : 0 ≤ k := by have := of_decide_eq_false c; omega
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    rw [cond_f, Int.toNat_natCast]
    unfold Is at h ⊢
    dsimp only
    rw [line_scale, zpow_natCast] at *
    have P : (0:ℝ) < 2^n := by positivity
    push_cast
    rw [show v*2^100 - 2^n*line m.p y = (v/2^n*2^100 - line m.p y)*2^n by field_simp, abs_mul, abs_of_pos P]
    gcongr
  · have := shift_is (of_decide_eq_true c) y1 h
    rw [cond_t]
    rwa [show v/2^k*2^k = v by field_simp] at this

/-- **The maker describes the function.** -/
theorem cloglog_makes (n d l : ℕ) : Makes (cloglogAt n d l) (fun _ => True) cloglog := by
  intro R z f hR h y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  have a := argument_is z y
  unfold cloglogAt at h
  obtain ⟨U, k, hU, h⟩ := exp_is hy hR a h
  rw [hold_eq, hold_eq] at h
  have u := grow_is y1 hU
  have w : Is y ⟨scaleP (-1) (grow k U).p, (grow k U).e⟩ (-exp (z/2^80 + y)) := by
    unfold Is at u ⊢
    dsimp only
    rw [line_scale, show -exp (z/2^80 + y)*2^100 - ((-1:ℤ):ℝ)*line (grow k U).p y =
      -(exp (z/2^80 + y)*2^100 - line (grow k U).p y) by push_cast; ring, abs_neg]
    exact u
  generalize (⟨scaleP (-1) (grow k U).p, (grow k U).e⟩ : Near) = W at h w
  cases c : decide (k ≤ -5)
  · rw [c, cond_f] at h
    obtain ⟨V, j, hV, h⟩ := exp_is hy hR w h
    rw [Bool.and_eq_true, decide_eq_true_eq, hold_eq] at h
    obtain ⟨j0, h⟩ := h
    have sh : Is y (AsIf.Softplus.shift j V) (exp (-exp (z/2^80 + y))) := by
      have := shift_is j0 y1 hV
      rwa [show exp (-exp (z/2^80 + y))/2^j*2^j = exp (-exp (z/2^80 + y)) by field_simp] at this
    obtain ⟨q, hq, h⟩ := sub_is (one_is y) sh h
    refine ⟨q, 0, ?_, h⟩
    rw [zpow_zero, div_one]; exact hq
  · rw [c, cond_t, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨small, h⟩ := h
    obtain ⟨s, hs⟩ : ∃ s, s = AsIf.Sigmoid1.norm R W.p + W.e := ⟨_, rfl⟩
    rw [← hs] at small h
    have size := size_of hy w hs
    have one : |-exp (z/2^80 + y)| ≤ 1 := by
      refine size.trans ?_
      rw [div_le_one (by positivity)]; exact_mod_cast small
    obtain ⟨m, hm, h⟩ := horner_is hy hR w l 2 (by decide) h
    rw [hold_eq] at h
    have near := ratio_series one l
    have g := floor_div (a := s^(l+1)*2) (b := 2^(100*l)*AsIf.Sigmoid1.fact (l+2))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (by rw [fact_eq]; exact Nat.factorial_pos _))
    have F0 : (0:ℝ) < (l+2).factorial := by exact_mod_cast Nat.factorial_pos _
    have rem : |(ratio (-exp (z/2^80 + y)) - hor (-exp (z/2^80 + y)) l 2)*2^100| ≤
        ((s^(l+1)*2/(2^(100*l)*AsIf.Sigmoid1.fact (l+2)) : ℕ) : ℝ) + 1 := by
      refine le_trans ?_ g
      rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity), fact_eq]
      calc |ratio (-exp (z/2^80 + y)) - hor (-exp (z/2^80 + y)) l 2| *2^100 ≤ (s/2^100)^(l+1)*(2/((l+2).factorial : ℕ))*2^100 := by
            refine mul_le_mul_of_nonneg_right (near.trans ?_) (by positivity)
            gcongr
        _ = _ := by
            push_cast
            rw [div_pow, ← pow_mul, show 100*(l+1) = 100*l+100 by ring, pow_add 2]
            field_simp
    have S : Is y ⟨m.p, m.e + s^(l+1)*2/(2^(100*l)*AsIf.Sigmoid1.fact (l+2)) + 1⟩ (ratio (-exp (z/2^80 + y))) := by
      unfold Is at hm ⊢
      dsimp only
      have hm := abs_le.mp hm
      have rem := abs_le.mp rem
      push_cast at rem ⊢
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨r, hr, h⟩ := mul_is hy hR hU S h
    refine ⟨r, k, ?_, h⟩
    rwa [cloglog_ratio, mul_div_right_comm]

/-! ### The series for `e^x < 1/16` -/

theorem fma_step {a t c : W} {T C A ε κ M η : ℝ} (fa : finite a) (ft : finite t) (fc : finite c) (ha : |real a| ≤ A)
    (A1 : A ≤ 1) (ht : |real t - T| ≤ ε) (hc : |real c - C| ≤ κ) (hM : |C + real a*T| ≤ M) (M1 : M ≤ 1) (e1 : ε ≤ 1) (k1 : κ ≤ 1)
    (hη : A*ε + κ + 8388609/2^47*(M + (A*ε + κ)) + 1/2^149 ≤ η) :
    finite (fmaf a t c) ∧ |real (fmaf a t c) - (C + real a*T)| ≤ η := by
  have A0 := (abs_nonneg _).trans ha
  have ε0 := (abs_nonneg _).trans ht
  have d : |real a*real t + real c - (C + real a*T)| ≤ A*ε + κ := by
    rw [show real a*real t + real c - (C + real a*T) = real a*(real t - T) + (real c - C) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hc)
    rw [abs_mul]; gcongr
  have p : A*ε ≤ 1*1 := by gcongr
  have s := (abs_near d).trans (add_le_add hM le_rfl)
  obtain ⟨f, e⟩ := fma_real fa ft fc (s.trans (by norm_num; linarith))
  refine ⟨f, ?_⟩
  have tri := abs_sub_le (real (fmaf a t c)) (real a*real t + real c) (C + real a*T)
  have : 8388609/2^47*|real a*real t + real c| ≤ 8388609/2^47*(M + (A*ε + κ)) := by gcongr
  linarith

/-- `-1/24 + X/120 - X^2/720 + X^3/5040`. -/
noncomputable def tailR (X : ℝ) : ℝ := -1/24 + X*(1/120 + X*(-1/720 + X*(1/5040)))

theorem tailR_size {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 0.0627) : |tailR X| ≤ 1/24 ∧ |1/120 + X*(-1/720 + X*(1/5040))| ≤ 0.00834 ∧
    |-1/720 + X*(1/5040)| ≤ 0.00139 := by
  have a : 0 ≤ X*(1/5040) := by positivity
  have a' : X*(1/5040) ≤ 0.0627*(1/5040) := by gcongr
  have b : |-1/720 + X*(1/5040)| ≤ 0.00139 := by rw [abs_le]; constructor <;> norm_num at a' ⊢ <;> linarith
  have b1 : -1/720 + X*(1/5040) ≤ 0 := by norm_num at a' ⊢; linarith
  have c : X*(-1/720 + X*(1/5040)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 b1
  have c' : |X*(-1/720 + X*(1/5040))| ≤ 0.0627*0.00139 := by rw [abs_mul, abs_of_nonneg h0]; gcongr
  have c'' := (abs_le.mp c').1
  have d : |1/120 + X*(-1/720 + X*(1/5040))| ≤ 0.00834 := by rw [abs_le]; constructor <;> norm_num at c'' ⊢ <;> linarith
  have e : 0 ≤ X*(1/120 + X*(-1/720 + X*(1/5040))) := mul_nonneg h0 (by norm_num at c'' ⊢; linarith)
  have e' : X*(1/120 + X*(-1/720 + X*(1/5040))) ≤ 0.0627*0.00834 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]; gcongr
  refine ⟨?_, d, b⟩
  unfold tailR
  rw [abs_le]; constructor <;> norm_num at e' ⊢ <;> linarith

theorem tailR_step {X t : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 0.0627) (t0 : 0 ≤ t) (t1 : t ≤ 0.0627) :
    |tailR t - tailR X| ≤ 0.0085*|t - X| := by
  rw [show tailR t - tailR X = (1/120 - (t + X)/720 + (t^2 + t*X + X^2)/5040)*(t - X) by unfold tailR; ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have a : t^2 ≤ 0.0627^2 := by gcongr
  have b : t*X ≤ 0.0627*0.0627 := by gcongr
  have c : X^2 ≤ 0.0627^2 := by gcongr
  have a0 : 0 ≤ t^2 + t*X + X^2 := by positivity
  rw [abs_le]; constructor <;> norm_num at a b c ⊢ <;> linarith

theorem tail_near {t : W} (ft : finite t) (h0 : 0 ≤ real t) (h1 : real t ≤ 0.0627) :
    finite (tail t) ∧ |real (tail t) - tailR (real t)| ≤ 3.8/10^9 := by
  have a : real 0x39500d01#32 = 13634817/2^36 := (real_const (q := 13634817/2^36) (by decide +kernel)).trans (by norm_num)
  have b : real 0xbab60b61#32 = -(11930465/2^33) := (real_const (q := -(11930465/2^33)) (by decide +kernel)).trans (by norm_num)
  have c : real 0x3c088889#32 = 8947849/2^30 := (real_const (q := 8947849/2^30) (by decide +kernel)).trans (by norm_num)
  have d : real 0xbd2aaaab#32 = -(11184811/2^28) := (real_const (q := -(11184811/2^28)) (by decide +kernel)).trans (by norm_num)
  have top : |real t| ≤ 0.0627 := by rw [abs_of_nonneg h0]; exact h1
  obtain ⟨m3, m2, m1⟩ := tailR_size h0 h1
  obtain ⟨f1, e1⟩ := fma_step (T := 1/5040) (C := -1/720) (ε := 4/10^12) (κ := 3.4/10^11) (η := 1.2/10^10) ft
    (by unfold finite; decide : finite 0x39500d01#32) (by unfold finite; decide : finite 0xbab60b61#32) top (by norm_num)
    (by rw [a, abs_le]; constructor <;> norm_num) (by rw [b, abs_le]; constructor <;> norm_num) m1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f2, e2⟩ := fma_step (C := 1/120) (κ := 4.4/10^10) (η := 9.5/10^10) ft f1
    (by unfold finite; decide : finite 0x3c088889#32) top (by norm_num) e1 (by rw [c, abs_le]; constructor <;> norm_num) m2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f3, e3⟩ := fma_step (C := -1/24) (κ := 1.25/10^9) (η := 3.8/10^9) ft f2
    (by unfold finite; decide : finite 0xbd2aaaab#32) top (by norm_num) e2 (by rw [d, abs_le]; constructor <;> norm_num) m3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f3, e3⟩

/-- `1/6 + X*tailR`, and so on. -/
noncomputable def thirdR (X : ℝ) : ℝ := 1/6 + X*tailR X
noncomputable def secondR (X : ℝ) : ℝ := -1/2 + thirdR X*X

theorem half_neg : finite (fneg 0x3f000000#32) ∧ real (fneg 0x3f000000#32) = -1/2 :=
  ⟨by unfold finite; decide, (real_const (q := -1/2) (by decide +kernel)).trans (by norm_num)⟩

theorem thirdR_size {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 0.0626) : 0.164 ≤ thirdR X ∧ thirdR X ≤ 1/6 := by
  obtain ⟨m, m2, -⟩ := tailR_size h0 (h1.trans (by norm_num))
  have neg : tailR X ≤ 0 := by
    unfold tailR
    have : X*(1/120 + X*(-1/720 + X*(1/5040))) ≤ 0.0626*0.00834 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg h0]; gcongr
    norm_num at this ⊢; linarith
  have a : |X*tailR X| ≤ 0.0626*(1/24) := by rw [abs_mul, abs_of_nonneg h0]; gcongr
  have b : X*tailR X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 neg
  have a := (abs_le.mp a).1
  unfold thirdR
  constructor <;> norm_num at a ⊢ <;> linarith

/-- The pair `1/6 - e/24 + ...`. The word `e.hi` stands for the pair `e` here. -/
theorem third_near {e : DF} {X δ M δ3 : ℝ} (h : Rel e X δ) (lo : 1/2^50 ≤ X) (hM : X ≤ M) (M1 : M ≤ 0.0626) (d1 : δ ≤ 100)
    (h3 : 1.57*10^7*M + 2.5 ≤ δ3) : Rel (third e.hi) (thirdR X) δ3 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) lo
  have X1 := hM.trans M1
  have n := h.high_near X0 (d1.trans (by norm_num))
  have n' := abs_le.mp n
  have t0 : 0 ≤ real e.hi := by norm_num at n' ⊢; linarith [n'.1]
  have t1 : real e.hi ≤ 1.0000001*X := by norm_num at n' ⊢; linarith [n'.2]
  have t2 : real e.hi ≤ 0.0627 := by norm_num at t1 X1 ⊢; linarith
  obtain ⟨ft, et⟩ := tail_near h.ok.hi t0 t2
  have st := tailR_step X0.le (X1.trans (by norm_num)) t0 t2
  obtain ⟨m, -, -⟩ := tailR_size X0.le (X1.trans (by norm_num))
  obtain ⟨u, hu⟩ : ∃ u, u = real (tail e.hi) := ⟨_, rfl⟩
  rw [← hu] at et
  -- The product.
  have p1 : |real e.hi*(u - tailR (real e.hi))| ≤ 1.0000001*X*(3.8/10^9) := by rw [abs_mul, abs_of_nonneg t0]; gcongr
  have p2 : |real e.hi*(tailR (real e.hi) - tailR X)| ≤ 0.0627*(0.0085*(1.001/2^24*X)) := by
    rw [abs_mul, abs_of_nonneg t0]
    exact mul_le_mul t2 (st.trans (by gcongr)) (abs_nonneg _) (by norm_num)
  have p3 : |(real e.hi - X)*tailR X| ≤ 1.001/2^24*X*(1/24) := by rw [abs_mul]; gcongr
  have p : |real e.hi*u - X*tailR X| ≤ 6.35/10^9*X := by
    have a := abs_add_le (real e.hi*(u - tailR (real e.hi)) + real e.hi*(tailR (real e.hi) - tailR X)) ((real e.hi - X)*tailR X)
    have b := abs_add_le (real e.hi*(u - tailR (real e.hi))) (real e.hi*(tailR (real e.hi) - tailR X))
    rw [show real e.hi*(u - tailR (real e.hi)) + real e.hi*(tailR (real e.hi) - tailR X) + (real e.hi - X)*tailR X =
      real e.hi*u - X*tailR X by ring] at a
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  have q := abs_near p
  have q0 : |X*tailR X| ≤ X*(1/24) := by rw [abs_mul, abs_of_pos X0]; gcongr
  obtain ⟨fp, ep⟩ := mul_real h.ok.hi ft (by rw [← hu]; norm_num [-abs_nonneg, -abs_mul] at q q0 X1 ⊢; linarith)
  rw [← hu] at ep
  have tiny : (1:ℝ)/2^149 ≤ 1/2^99*X := by
    calc (1:ℝ)/2^149 = 1/2^99*(1/2^50) := by norm_num
      _ ≤ _ := by gcongr
  have w : |real (fmul e.hi (tail e.hi)) - X*tailR X| ≤ 8.9/10^9*X := by
    have t := abs_sub_le (real (fmul e.hi (tail e.hi))) (real e.hi*u) (X*tailR X)
    norm_num [-abs_nonneg, -abs_mul] at *; linarith
  -- The sum.
  have w' := abs_near w
  have size : |real (fmul e.hi (tail e.hi))| ≤ 0.00262 := by norm_num [-abs_nonneg, -abs_mul] at w' q0 X1 ⊢; linarith
  obtain ⟨g1, g2⟩ := abs_le.mp size
  have pos : 0.164 ≤ 1/6 + real (fmul e.hi (tail e.hi)) := by norm_num at g1 ⊢; linarith
  have a := coefficients.2.1.addf fp (by norm_num) (τ := 2.32)
    (by rw [abs_of_pos (show (0:ℝ) < 1/6 by norm_num), abs_of_pos (by linarith : 0 < 1/6 + real (fmul e.hi (tail e.hi)))]
        norm_num at pos ⊢; linarith)
    (by rw [abs_of_pos (show (0:ℝ) < 1/6 by norm_num)]; norm_num [-abs_nonneg] at size ⊢; linarith)
    (by rw [abs_of_pos (show (0:ℝ) < 1/6 by norm_num), abs_of_pos (by linarith : 0 < 1/6 + real (fmul e.hi (tail e.hi)))]
        norm_num at pos ⊢; linarith)
  obtain ⟨l1, l2⟩ := thirdR_size X0.le X1
  refine Rel.near a (Y := thirdR X) (ρ := 8.9/10^9*X) ?_ (by norm_num) ?_
  · unfold thirdR; rwa [add_sub_add_left_eq_sub]
  · rw [abs_of_pos (by linarith : 0 < thirdR X)]
    generalize thirdR X = Y at *
    have b1 : (1.57*10^7*X + 2.5)*Y ≤ δ3*Y := by
      have : 1.57*10^7*X ≤ 1.57*10^7*M := by gcongr
      gcongr; linarith
    have b2 : X*0.164 ≤ X*Y := by gcongr
    rw [div_mul_eq_mul_div δ3, le_div_iff₀ (by positivity)]
    norm_num at b1 b2 l1 l2 X1 ⊢; linarith

/-- The pair `-1/2 + e/6 - ...`. -/
theorem second_near {e : DF} {X δ M δ3 δ2 : ℝ} (h : Rel e X δ) (lo : 1/2^50 ≤ X) (hM : X ≤ M) (M1 : M ≤ 0.0626) (d0 : 0 ≤ δ)
    (d1 : δ ≤ 100) (h3 : 1.57*10^7*M + 2.5 ≤ δ3) (d3 : δ3 ≤ 2^20) (d2 : 0 ≤ δ2)
    (h2 : (δ3 + δ + 6.01)*(M/6) + 1.52 ≤ δ2*(1/2 - M/6)) : Rel (second e) (secondR X) δ2 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) lo
  have X1 := hM.trans M1
  obtain ⟨l1, l2⟩ := thirdR_size X0.le X1
  have p := third_near h lo hM M1 d1 h3
  have δ30 : 0 ≤ δ3 := by
    have : 0 ≤ 1.57*10^7*M := by have := X0.le.trans hM; positivity
    linarith
  have U0 : 0 < thirdR X*X := mul_pos (by linarith) X0
  have U1 : thirdR X*X ≤ M/6 := by
    calc thirdR X*X ≤ 1/6*M := by gcongr
      _ = _ := by ring
  have p := p.mul h (d3.trans (by norm_num)) (d1.trans (by norm_num)) (by
      calc δ3*δ ≤ 2^20*100 := by gcongr
        _ ≤ _ := by norm_num) (by
      rw [abs_of_pos U0]
      calc (1:ℝ)/2^59 ≤ 0.164*(1/2^50) := by norm_num
        _ ≤ _ := by gcongr) (by rw [abs_of_pos U0]; norm_num at U1 M1 ⊢; linarith) (τ := δ3 + δ + 6.01) (by linarith)
  have c := rel_word half_neg.1
  rw [half_neg.2] at c
  have S : |-1/2 + thirdR X*X| = 1/2 - thirdR X*X := by rw [abs_of_neg (by linarith)]; ring
  refine c.add p (by norm_num) (by norm_num at d3 ⊢; linarith) ?_ ?_ ?_
  · rw [S, abs_of_neg (by norm_num : (-1:ℝ)/2 < 0), abs_of_pos U0]; norm_num; linarith
  · rw [abs_of_neg (by norm_num : (-1:ℝ)/2 < 0), abs_of_pos U0]; norm_num; linarith
  · rw [S, abs_of_neg (by norm_num : (-1:ℝ)/2 < 0), abs_of_pos U0]
    have a : (δ3 + δ + 6.01)*(thirdR X*X) ≤ (δ3 + δ + 6.01)*(M/6) := by gcongr
    have b : δ2*(1/2 - M/6) ≤ δ2*(1/2 - thirdR X*X) := by gcongr
    norm_num at a b h2 ⊢; linarith

theorem secondR_size {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 0.0626) : -1/2 ≤ secondR X ∧ secondR X ≤ -0.489 := by
  obtain ⟨l1, l2⟩ := thirdR_size h0 h1
  have a : 0 ≤ thirdR X*X := mul_nonneg (by linarith) h0
  have b : thirdR X*X ≤ 1/6*0.0626 := by gcongr
  unfold secondR
  constructor <;> norm_num at b ⊢ <;> linarith

/-- The pair `1 - e/2 + ...`. -/
theorem first_near {e : DF} {X δ M δ3 δ2 δ0 : ℝ} (h : Rel e X δ) (lo : 1/2^50 ≤ X) (hM : X ≤ M) (M1 : M ≤ 0.0626) (d0 : 0 ≤ δ)
    (d1 : δ ≤ 100) (h3 : 1.57*10^7*M + 2.5 ≤ δ3) (d3 : δ3 ≤ 2^20) (d2 : 0 ≤ δ2) (d2' : δ2 ≤ 2^20)
    (h2 : (δ3 + δ + 6.01)*(M/6) + 1.52 ≤ δ2*(1/2 - M/6)) (d : 0 ≤ δ0) (h1 : (δ2 + δ + 6.01)*(M/2) + 1.02 ≤ δ0*(1 - M/2)) :
    Rel (first e) (secondR X*X + 1) δ0 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) lo
  have X1 := hM.trans M1
  obtain ⟨l1, l2⟩ := secondR_size X0.le X1
  have p := second_near h lo hM M1 d0 d1 h3 d3 d2 h2
  have U0 : secondR X*X < 0 := mul_neg_of_neg_of_pos (by norm_num at l2; linarith) X0
  have U1 : -(secondR X*X) ≤ M/2 := by
    calc -(secondR X*X) = (-secondR X)*X := by ring
      _ ≤ 1/2*M := by gcongr; linarith
      _ = _ := by ring
  have p := p.mul h (d2'.trans (by norm_num)) (d1.trans (by norm_num)) (by
      calc δ2*δ ≤ 2^20*100 := by gcongr
        _ ≤ _ := by norm_num) (by
      rw [abs_of_neg U0]
      calc (1:ℝ)/2^59 ≤ 0.489*(1/2^50) := by norm_num
        _ ≤ (-secondR X)*X := mul_le_mul (by linarith) lo (by positivity) (by linarith)
        _ = _ := by ring) (by rw [abs_of_neg U0]; norm_num at U1 M1 ⊢; linarith) (τ := δ2 + δ + 6.01) (by linarith)
  obtain ⟨f1, r1⟩ := one_word
  have S : |secondR X*X + 1| = 1 + secondR X*X := by rw [abs_of_pos (by linarith)]; ring
  have a := p.addf f1 (by norm_num at d2' ⊢; linarith) (τ := δ0)
    (by rw [r1, S, abs_of_neg U0]; norm_num; linarith)
    (by rw [r1, abs_one, abs_of_neg U0]; norm_num; linarith)
    (by
      rw [r1, S, abs_of_neg U0]
      have a : (δ2 + δ + 6.01)*(-(secondR X*X)) ≤ (δ2 + δ + 6.01)*(M/2) := by gcongr
      have b : δ0*(1 - M/2) ≤ δ0*(1 + secondR X*X) := by gcongr; linarith
      norm_num at a b h1 ⊢; linarith)
  rwa [r1] at a

theorem inline_rel {Y B : ℝ} {v : DF} {k : W} (I : Inline Y B v k) (B0 : 0 ≤ B) (B1 : B ≤ 2^20) :
    Rel v (Y*(2:ℝ)^(-k.toInt)) B := by
  obtain ⟨-, v1, -, v3, -⟩ := I.sizes B0 B1
  have L := I.low
  refine ⟨⟨I.pair.hi, I.pair.lo, ?_⟩, by rw [abs_of_pos (by linarith : 0 < Y*(2:ℝ)^(-k.toInt))]; exact I.err⟩
  rw [abs_of_pos (by linarith : 0 < real v.hi)]
  exact v3.trans (le_of_eq (by ring))

/-- **The branch for `e^x < 1/16`.** `M` bounds `Y = e^x`, `ρ` the terms that the series leaves out. -/
theorem low_value {v : DF} {k : W} {Y B D M δ3 δ2 δ0 ρ : ℝ} (I : Inline Y B v k) (B0 : 0 ≤ B) (hD : B + 1/2^10 ≤ D) (D1 : D ≤ 100)
    (lo : 1/2^50 ≤ Y)
    (hM : Y ≤ M) (M1 : M ≤ 0.0626) (h3 : 1.57*10^7*M + 2.5 ≤ δ3) (d3 : δ3 ≤ 2^20) (d2 : 0 ≤ δ2) (d2' : δ2 ≤ 2^20)
    (h2 : (δ3 + D + 6.01)*(M/6) + 1.52 ≤ δ2*(1/2 - M/6)) (d : 0 ≤ δ0) (d' : δ0 ≤ 1000)
    (h1 : (δ2 + D + 6.01)*(M/2) + 1.02 ≤ δ0*(1 - M/2)) (hρ : M^7*(2/40320)*2^48 ≤ ρ*0.96) (ρ1 : ρ ≤ 100) :
    ∃ V, Nearest V (low v k) ∧ |V - Y*ratio (-Y)| ≤ (B + δ0 + ρ + 6.02)/2^48*(Y*ratio (-Y)) := by
  have B1 : B ≤ 100 := by norm_num at hD; linarith
  have Y0 : 0 < Y := lt_of_lt_of_le (by positivity) lo
  have Y1 := hM.trans M1
  obtain ⟨k1, k2⟩ := power_exponent I (n := 50) (by norm_num) lo (Y1.trans (by norm_num))
  have e := scaled_near I B0 (B1.trans (by norm_num)) k1 k2
  have P := first_near (e.mono hD) lo hM M1 (by norm_num at hD; linarith) D1 h3 d3 d2 d2' h2 d h1
  obtain ⟨l1, l2⟩ := secondR_size Y0.le Y1
  have P0 : 0.96 ≤ secondR Y*Y + 1 := by
    have : -(1/2)*0.0626 ≤ secondR Y*Y := by
      have : (-secondR Y)*Y ≤ 1/2*0.0626 := by gcongr; linarith
      linarith
    norm_num at this ⊢; linarith
  have P1 : secondR Y*Y + 1 ≤ 1 := by
    have : secondR Y*Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num at l2; linarith) Y0.le
    linarith
  -- The series.
  have near : |secondR Y*Y + 1 - ratio (-Y)| ≤ ρ/2^48*0.96 := by
    have b := ratio_series (X := -Y) (by rw [abs_neg, abs_of_pos Y0]; norm_num at Y1 ⊢; linarith) 6
    rw [show hor (-Y) 6 2 = secondR Y*Y + 1 by
      simp only [hor, secondR, thirdR, tailR]; norm_num; ring, abs_sub_comm, abs_neg, abs_of_pos Y0] at b
    refine b.trans ?_
    rw [show ((6+2 : ℕ).factorial : ℕ) = 40320 by decide, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hρ
    push_cast
    gcongr
  have R0 : 0.95 ≤ ratio (-Y) := by
    have a := (abs_le.mp near).2
    have : ρ/2^48*0.96 ≤ 100/2^48*0.96 := by gcongr
    norm_num at a this P0 ⊢; linarith
  generalize secondR Y*Y + 1 = p at *
  generalize ratio (-Y) = R at *
  -- The product.
  have vr := inline_rel I B0 (B1.trans (by norm_num))
  have L := I.low
  have H := I.high
  obtain ⟨S, hS⟩ : ∃ S, S = Y*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hS] at vr L H
  have S0 : 0 < S := by linarith
  have p0 : 0 < p := by linarith
  have Z : 0 < S*p := by positivity
  have s1 : 0.9 ≤ S*p := by
    calc (0.9:ℝ) ≤ 0.98*0.96 := by norm_num
      _ ≤ _ := by gcongr
  have s2 : S*p ≤ 2.02 := by
    calc S*p ≤ 2.02*1 := by gcongr
      _ = _ := by norm_num
  have r := vr.mul P (B1.trans (by norm_num)) (d'.trans (by norm_num)) (by
      calc B*δ0 ≤ 100*1000 := by gcongr
        _ ≤ _ := by norm_num) (by rw [abs_of_pos Z]; exact le_trans (by norm_num) s1)
      (by rw [abs_of_pos Z]; exact s2.trans (by norm_num)) (τ := B + δ0 + 6.002) le_rfl
  obtain ⟨a1, a2⟩ := vr.hi (B1.trans (by norm_num))
  obtain ⟨b1, b2⟩ := P.hi (d'.trans (by norm_num))
  rw [abs_of_pos S0] at a1 a2
  rw [abs_of_pos p0] at b1 b2
  obtain ⟨y, own⟩ := mul_own vr.ok P.ok (by
      rw [abs_mul]
      calc |real v.hi| * |real (first (scaled v k)).hi| ≤ ((1 + 1/2^22)*2.02)*((1 + 1/2^22)*1) := by
            gcongr
            · exact a2.trans (by gcongr)
            · exact b2.trans (by gcongr)
        _ ≤ _ := by norm_num) (by
      rw [abs_mul]
      calc (1:ℝ)/2^60 ≤ ((1 - 1/2^22)*0.98)*((1 - 1/2^22)*0.96) := by norm_num
        _ ≤ _ := mul_le_mul (le_trans (by gcongr) a1) (le_trans (by gcongr) b1) (by norm_num) (abs_nonneg _))
  obtain ⟨g1, g2⟩ := r.hi (by norm_num; linarith)
  have re := r.err
  rw [abs_of_pos Z] at g1 g2 re
  unfold low
  generalize asif_df_mul v (first (scaled v k)) = t at *
  have small : (B + δ0 + 6.002)/2^48*(S*p) ≤ 1/2^20*(S*p) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have r0 := abs_le.mp re
  have rp : 0 < dv t := by norm_num at small r0 ⊢; linarith [r0.1]
  have sc := scale_rounds (t := t) (k := k) (to_pair own (by
      intro z; rw [z, abs_zero] at g1; norm_num at g1 s1; linarith) (by norm_num [-abs_nonneg] at g2 s2 ⊢; linarith))
    (by change _ ≤ |dv t|; rw [abs_of_pos rp]; norm_num at small r0 s1 ⊢; linarith [r0.1])
    (by change |dv t| ≤ _; rw [abs_of_pos rp]; norm_num at small r0 s2 ⊢; linarith [r0.2]) I.small
  change Rounds (dv t*2^k.toInt) _ at sc
  have K : (0:ℝ) < 2^k.toInt := by positivity
  refine ⟨dv t*2^k.toInt, ?_, ?_⟩
  · have : 0 < dv t*2^k.toInt := by positivity
    rcases sc with N | N
    · exact N.2
    · exact absurd N.1 (not_lt.mpr this.le)
  have back : S*p*2^k.toInt = Y*p := by
    rw [hS, show Y*(2:ℝ)^(-k.toInt)*p*2^k.toInt = Y*p*((2:ℝ)^(-k.toInt)*2^k.toInt) by ring, ← zpow_add₀ (by norm_num)]; simp
  have e1 : |dv t*2^k.toInt - Y*p| ≤ (B + δ0 + 6.002)/2^48*(Y*p) := by
    rw [← back, ← sub_mul, abs_mul, abs_of_pos K, ← mul_assoc]
    gcongr
  have ρ0 : 0 ≤ ρ := by
    have : 0 ≤ M^7*(2/40320)*2^48 := by have := Y0.le.trans hM; positivity
    linarith
  have near' : |p - R| ≤ (ρ + 0.01)/2^48*R := by
    refine near.trans ?_
    have := (abs_le.mp near).2
    have small : ρ/2^48*0.96 ≤ 100/2^48*0.96 := by gcongr
    have r96 : 0.96*(1 - 100/2^48) ≤ R := by norm_num at this small P0 ⊢; linarith
    calc ρ/2^48*0.96 ≤ (ρ + 0.01)/2^48*(0.96*(1 - 100/2^48)) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
          gcongr ?_/2^48
          norm_num; linarith
      _ ≤ _ := by gcongr
  have e2 : |Y*p - Y*R| ≤ (ρ + 0.01)/2^48*(Y*R) := by
    rw [← mul_sub, abs_mul, abs_of_pos Y0]
    calc Y*|p - R| ≤ Y*((ρ + 0.01)/2^48*R) := by gcongr
      _ = _ := by ring
  have R1 : 0 < R := by linarith
  have YR : 0 < Y*R := by positivity
  have t := abs_sub_le (dv t*2^k.toInt) (Y*p) (Y*R)
  have big := (abs_near e2)
  rw [abs_of_pos (by positivity : 0 < Y*p), abs_of_pos YR] at big
  have e3 : (ρ + 0.01)/2^48*(Y*R) ≤ 101/2^48*(Y*R) := by gcongr; linarith
  have e4 : (B + δ0 + 6.002)/2^48*(Y*p) ≤ (B + δ0 + 6.002)/2^48*((1 + 101/2^48)*(Y*R)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e5 : (B + δ0 + 6.002)/2^48*((1 + 101/2^48)*(Y*R)) ≤ (B + δ0 + 6.003)/2^48*(Y*R) := by
    rw [← mul_assoc]; gcongr
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; norm_num; linarith
  rw [show (B + δ0 + ρ + 6.02)/2^48*(Y*R) = (B + δ0 + 6.003)/2^48*(Y*R) + (ρ + 0.01)/2^48*(Y*R) + 0.007/2^48*(Y*R) by ring]
  have : 0 ≤ 0.007/2^48*(Y*R) := by positivity
  linarith

/-- **`x ≤ -34`**, where the result is `e^x`. -/
theorem shallow_value {v : DF} {k : W} {Y B : ℝ} (I : Inline Y B v k) (B0 : 0 ≤ B) (B1 : B ≤ 1000) (hi : Y ≤ 1/2^49) :
    ∃ V, Nearest V (asif_mc_scale_df_pow2 v k) ∧ |V - Y*ratio (-Y)| ≤ (B + 0.6)/2^48*(Y*ratio (-Y)) := by
  obtain ⟨Y0, -⟩ := I.sizes B0 (B1.trans (by norm_num))
  have L := I.low
  have H := I.high
  have er := I.err
  have K : (0:ℝ) < 2^k.toInt := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = Y*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hS] at L H er
  have small : B/2^48*S ≤ 1/2^30*S := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have r0 := abs_le.mp er
  have rp : 0 < realPair v := by norm_num at small r0 ⊢; linarith [r0.1]
  have sc := scale_rounds (t := v) (k := k) I.pair
    (by rw [abs_of_pos rp]; norm_num at small r0 ⊢; linarith [r0.1])
    (by rw [abs_of_pos rp]; norm_num at small r0 ⊢; linarith [r0.2]) I.small
  refine ⟨realPair v*2^k.toInt, ?_, ?_⟩
  · have : 0 < realPair v*2^k.toInt := by positivity
    rcases sc with N | N
    · exact N.2
    · exact absurd N.1 (not_lt.mpr this.le)
  have back : S*2^k.toInt = Y := by
    rw [hS, mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  have e1 : |realPair v*2^k.toInt - Y| ≤ B/2^48*Y := by
    rw [← back, ← sub_mul, abs_mul, abs_of_pos K, ← mul_assoc]
    gcongr
  have near := ratio_series (X := -Y) (by rw [abs_neg, abs_of_pos Y0]; norm_num at hi ⊢; linarith) 0
  rw [show hor (-Y) 0 2 = 1 from rfl, abs_neg, abs_of_pos Y0] at near
  have near : |ratio (-Y) - 1| ≤ 1/2^49 := by
    refine (near.trans (le_of_eq ?_)).trans hi
    simp [Nat.factorial]
  generalize ratio (-Y) = R at *
  obtain ⟨n1, n2⟩ := abs_le.mp near
  have e2 : |Y - Y*R| ≤ 1/2^49*Y := by
    rw [show Y - Y*R = -(Y*(R - 1)) by ring, abs_neg, abs_mul, abs_of_pos Y0, mul_comm]; gcongr
  have t := abs_sub_le (realPair v*2^k.toInt) Y (Y*R)
  have e3 : (1 - 1/2^49)*Y ≤ Y*R := by
    rw [mul_comm]; gcongr; linarith
  calc |realPair v*2^k.toInt - Y*R| ≤ (B + 0.5)/2^48*Y := by
        rw [show (B + 0.5)/2^48*Y = B/2^48*Y + 1/2^49*Y by ring]; linarith
    _ ≤ (B + 0.6)/2^48*((1 - 1/2^49)*Y) := by
        rw [← mul_assoc]; gcongr
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; norm_num; linarith
    _ ≤ _ := by gcongr

/-! ### Two exponentials -/

/-- The product of `1/ln 2` and `-e`. -/
theorem product_near {e : DF} {X δ : ℝ} (h : Rel e X δ) (lo : 0.06 ≤ X) (hi : X ≤ 20.1) (_d0 : 0 ≤ δ) (d1 : δ ≤ 30) :
    Exp.Pair (product ⟨fneg e.hi, fneg e.lo⟩).hi (product ⟨fneg e.hi, fneg e.lo⟩).lo ∧
    |real (product ⟨fneg e.hi, fneg e.lo⟩).hi| ≤ 250 ∧
    |dv (product ⟨fneg e.hi, fneg e.lo⟩) - -X/log 2| ≤ (δ + 6.1)/2^48*|-X/log 2| := by
  have a := h.neg
  obtain ⟨l1, l2⟩ := ln2_bounds
  have X0 : 0 < X := by linarith
  rw [← AsIf.Exp.product_eq]
  change Exp.Pair (asif_df_mul rateWords _).hi (asif_df_mul rateWords _).lo ∧ |real (asif_df_mul rateWords _).hi| ≤ 250 ∧
    |dv (asif_df_mul rateWords _) - _| ≤ _
  have lp : 0 < log 2 := by linarith
  have size : |1/log 2*(-X)| = X/log 2 := by
    rw [mul_neg, abs_neg, abs_of_pos (by positivity)]; ring
  have b0 : 0.08 ≤ |1/log 2*(-X)| := by rw [size, le_div_iff₀ lp]; norm_num at l2 ⊢; linarith
  have b1 : |1/log 2*(-X)| ≤ 29.1 := by rw [size, div_le_iff₀ lp]; norm_num at l1 ⊢; linarith
  have p := rate_rel.mul a (by norm_num) (d1.trans (by norm_num)) (by norm_num; linarith) (τ := δ + 6.1)
    (le_trans (by norm_num) b0) (b1.trans (by norm_num)) (by linarith)
  obtain ⟨r1, r2⟩ := rate_rel.hi (by norm_num)
  obtain ⟨s1, s2⟩ := a.hi (d1.trans (by norm_num))
  have M : |real rateWords.hi * real (fneg e.hi)| ≤ (1 + 1/2^20)*|1/log 2*(-X)| ∧
      (1 - 1/2^20)*|1/log 2*(-X)| ≤ |real rateWords.hi * real (fneg e.hi)| := by
    rw [abs_mul, abs_mul]
    constructor
    · calc |real rateWords.hi| * |real (fneg e.hi)| ≤ ((1 + 1/2^22)*|1/log 2|)*((1 + 1/2^22)*|-X|) := by gcongr
        _ = (1 + 1/2^22)^2*(|1/log 2| * |-X|) := by ring
        _ ≤ _ := by gcongr; norm_num
    · calc (1 - 1/2^20)*(|1/log 2| * |-X|) ≤ (1 - 1/2^22)^2*(|1/log 2| * |-X|) := by gcongr; norm_num
        _ = ((1 - 1/2^22)*|1/log 2|)*((1 - 1/2^22)*|-X|) := by ring
        _ ≤ _ := mul_le_mul r1 s1 (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)
  obtain ⟨y, own⟩ := mul_own rate_rel.ok a.ok (by norm_num [-abs_nonneg, -abs_mul] at M b1 ⊢; linarith)
    (by norm_num [-abs_nonneg, -abs_mul] at M b0 ⊢; linarith)
  obtain ⟨h1, h2⟩ := p.hi (by norm_num; linarith)
  have er := p.err
  generalize asif_df_mul rateWords ⟨fneg e.hi, fneg e.lo⟩ = t at *
  have top : |real t.hi| ≤ 250 := by norm_num [-abs_nonneg, -abs_mul] at h2 b1 ⊢; linarith
  refine ⟨to_pair own ?_ (top.trans (by norm_num)), top, ?_⟩
  · intro z; rw [z, abs_zero] at h1; norm_num [-abs_nonneg, -abs_mul] at h1 b0; linarith
  · rw [show -X/log 2 = 1/log 2*(-X) by ring]; exact er

/-- **The branch for `e^x ≥ 1/16`.** `L` and `κ` describe the cancellation in `1 - e^-X`. -/
theorem high_value {e : DF} {X δ L κ : ℝ} (h : Rel e X δ) (lo : 0.06 ≤ X) (hi : X ≤ 20.1) (d0 : 0 ≤ δ) (d1 : δ ≤ 23.9)
    (L0 : 0.05 ≤ L) (hL : L ≤ exp X - 1) (_κ0 : 0 ≤ κ) (hκ : X ≤ κ*(exp X - 1)) :
    ∃ V, Nearest V (high e) ∧ |V - (1 - exp (-X))| ≤ (18.02/L + 1.02 + 1.0001*(δ + 6.1)*κ)/2^48*(1 - exp (-X)) := by
  have X0 : 0 < X := by linarith
  obtain ⟨pp, pt, pn⟩ := product_near h lo hi d0 (d1.trans (by norm_num))
  have I := power_exact pp pt
  have near := power_shift (X := -X) (ε := δ + 6.1) pn (by rw [abs_neg, abs_of_pos X0]; linarith) (by linarith) (by linarith)
  rw [abs_neg, abs_of_pos X0] at near
  unfold high
  rw [AsIf.Exp.core_eq]
  dsimp only
  generalize power (product ⟨fneg e.hi, fneg e.lo⟩) = v at *
  generalize scaleOf (product ⟨fneg e.hi, fneg e.lo⟩) = k at *
  generalize (2:ℝ)^(dv (product ⟨fneg e.hi, fneg e.lo⟩)) = Z at *
  have G := exp_pos X
  have E := exp_pos (-X)
  have inv : exp X*exp (-X) = 1 := by rw [← exp_add]; simp
  have E1 : exp (-X) ≤ 0.953 := by
    have : 1.05*exp (-X) ≤ exp X*exp (-X) := by gcongr; linarith
    rw [inv] at this; norm_num at this ⊢; linarith
  have E0 : 1/2^30 ≤ exp (-X) := by
    have l := ln2_bounds
    have : (1:ℝ)/2^30 = exp (-(log 2*(30:ℕ))) := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; exact exp_le_exp.mpr (by push_cast; norm_num at l ⊢; linarith [l.1])
  have shift : |Z - exp (-X)| ≤ 1/2^37*exp (-X) := by
    refine near.trans (mul_le_mul_of_nonneg_right ?_ E.le)
    calc 1.0001*(δ + 6.1)*X/2^48 ≤ 1.0001*(23.9 + 6.1)*20.1/2^48 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨z1, z2⟩ := abs_le.mp shift
  have Z0 : 1/2^31 ≤ Z := by norm_num at z1 E0 ⊢; linarith
  have Z1 : Z ≤ 0.9531 := by norm_num at z2 E1 ⊢; linarith
  have Zp : 0 < Z := lt_of_lt_of_le (by positivity) Z0
  obtain ⟨k1, k2⟩ := power_exponent I (n := 31) (by norm_num) Z0 (Z1.trans (by norm_num))
  have s := (scaled_near I (by norm_num) (by norm_num) k1 k2).neg
  obtain ⟨f1, r1⟩ := one_word
  have D : 0 < 1 - Z := by linarith
  have S : |-Z + 1| = 1 - Z := by rw [abs_of_pos (by linarith)]; ring
  have r := s.addf f1 (by norm_num) (τ := (17.002*Z + 1.01)/(1 - Z))
    (by rw [r1, S, abs_neg, abs_of_pos Zp]; norm_num at Z1 ⊢; linarith)
    (by rw [r1, abs_one, abs_neg, abs_of_pos Zp]; norm_num at Z1 ⊢; linarith)
    (by
      rw [r1, S, abs_neg, abs_of_pos Zp, div_mul_cancel₀ _ D.ne']
      norm_num; linarith)
  rw [r1] at r
  change Rel (rest v k) _ _ at r
  have er := r.err
  rw [S, div_div, mul_comm (1 - Z), ← div_div, div_mul_cancel₀ _ D.ne'] at er
  have v0 : 0 < dv (rest v k) := by
    have := (abs_le.mp er).1
    have t : (17.002*Z + 1.01)/2^48 ≤ (17.002*1 + 1.01)/2^48 := by gcongr; linarith
    norm_num at this t Z1; linarith
  refine ⟨dv (rest v k), ?_, ?_⟩
  · rcases nearest_sum r.ok.hi r.ok.lo v0.ne' with N | N
    · exact N.2
    · exact absurd N.1 (not_lt.mpr v0.le)
  have t := abs_sub_le (dv (rest v k)) (-Z + 1) (1 - exp (-X))
  rw [show -Z + 1 - (1 - exp (-X)) = -(Z - exp (-X)) by ring, abs_neg] at t
  refine t.trans ((add_le_add er near).trans ?_)
  -- Multiplied by `2^48*e^X`.
  rw [show 1.0001*(δ + 6.1)*X/2^48*exp (-X) = 1.0001*(δ + 6.1)*X*exp (-X)/2^48 by ring, ← add_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity)]
  have L1 : 0 < L := by linarith
  have c1 : 17.002*Z + 1.01 ≤ 17.003*exp (-X) + 1.01 := by norm_num at z2 ⊢; linarith
  refine (add_le_add c1 le_rfl).trans ?_
  refine le_of_mul_le_mul_left ?_ G
  have key : 17.003 + 1.01*exp X + 1.0001*(δ + 6.1)*X ≤ (18.02/L + 1.02 + 1.0001*(δ + 6.1)*κ)*(exp X - 1) := by
    have a : 18.02 ≤ 18.02/L*(exp X - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ L1]; gcongr
    have b : 1.0001*(δ + 6.1)*X ≤ 1.0001*(δ + 6.1)*(κ*(exp X - 1)) := by gcongr
    have c : 0 ≤ exp X - 1 := by linarith
    norm_num at a b ⊢; linarith
  calc exp X*(17.003*exp (-X) + 1.01 + 1.0001*(δ + 6.1)*X*exp (-X)) =
        17.003*(exp X*exp (-X)) + 1.01*exp X + 1.0001*(δ + 6.1)*X*(exp X*exp (-X)) := by ring
    _ = 17.003 + 1.01*exp X + 1.0001*(δ + 6.1)*X := by rw [inv]; ring
    _ ≤ _ := key
    _ = exp X*((18.02/L + 1.02 + 1.0001*(δ + 6.1)*κ)*(1 - exp (-X))) := by
        rw [show exp X*((18.02/L + 1.02 + 1.0001*(δ + 6.1)*κ)*(1 - exp (-X))) =
          (18.02/L + 1.02 + 1.0001*(δ + 6.1)*κ)*(exp X - exp X*exp (-X)) by ring, inv]

/-! ### All inputs outside the table -/

theorem exp_le_pow {X : ℝ} (n : ℕ) (h : X ≤ -(0.6931471808*n)) : exp X ≤ 1/2^n := by
  have l := log_two_lt_d9
  have : (1:ℝ)/2^n = exp (-(log 2*n)) := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  rw [this]
  refine exp_le_exp.mpr (h.trans ?_)
  have : log 2*n ≤ 0.6931471808*n := by gcongr
  linarith

theorem pow_le_exp {X : ℝ} (n : ℕ) (h : -(0.6931471803*n) ≤ X) : 1/2^n ≤ exp X := by
  have l := log_two_gt_d9
  have : (1:ℝ)/2^n = exp (-(log 2*n)) := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  rw [this]
  refine exp_le_exp.mpr (le_trans ?_ h)
  have : 0.6931471803*n ≤ log 2*n := by gcongr
  linarith

theorem words : (finite (fneg 0x42080000#32) ∧ real (fneg 0x42080000#32) = -34) ∧
    (finite 0x3d800000#32 ∧ real 0x3d800000#32 = 1/16) ∧ (finite 0x40400000#32 ∧ real 0x40400000#32 = 3) ∧
    (finite (fneg 0x42d00000#32) ∧ real (fneg 0x42d00000#32) = -104) :=
  ⟨⟨by unfold finite; decide, (real_const (q := -34) (by decide +kernel)).trans (by norm_num)⟩,
    ⟨by unfold finite; decide, (real_const (q := 1/16) (by decide +kernel)).trans (by norm_num)⟩,
    ⟨by unfold finite; decide, (real_const (q := 3) (by decide +kernel)).trans (by norm_num)⟩,
    ⟨by unfold finite; decide, (real_const (q := -104) (by decide +kernel)).trans (by norm_num)⟩⟩

/-- `c + 2.15*|X|` bounds the error of the C code at `X`, in units of `2^-48` of the value. -/
def Fit (c X : ℝ) : Prop :=
  (c = 25.8 ∧ X ≤ -4.8521) ∨ (c = 34.6 ∧ X ≤ -4.1589) ∨ (c = 107.6 ∧ X ≤ -3.4658) ∨ (c = 25.55 ∧ -(1/64) ≤ X) ∨
  (c = 53.35 ∧ -0.6931 ≤ X) ∨ (c = 88.55 ∧ -1.3862 ≤ X) ∨ (c = 160.2 ∧ -2.0794 ≤ X) ∨ (c = 304.1 ∧ -2.7725 ≤ X) ∨
  c = 758 ∨ (c = 25.15 ∧ 0 ≤ X)

/-- The bound of the table module. -/
theorem units_fit {g a b : ℕ} {X : ℝ} (Xa : (a:ℝ)/2^g ≤ |X|) (Xb : |X| ≤ (b:ℝ)/2^g) :
    Fit (((units (decide (X < 0)) g a b : ℕ) : ℝ)/100) X := by
  have G : (0:ℝ) < 2^g := by positivity
  have far {t : ℕ} (h : Nat.ble (t*2^g) (10000*a) = true) : (t:ℝ)/10000 ≤ |X| := by
    refine le_trans ?_ Xa
    rw [div_le_div_iff₀ (by norm_num) G]
    have := Nat.le_of_ble_eq_true h
    have : (t:ℝ)*2^g ≤ 10000*a := by exact_mod_cast this
    linarith
  have close {t : ℕ} (h : Nat.ble (10000*b) (t*2^g) = true) : |X| ≤ (t:ℝ)/10000 := by
    refine Xb.trans ?_
    rw [div_le_div_iff₀ G (by norm_num)]
    have := Nat.le_of_ble_eq_true h
    have : (10000:ℝ)*b ≤ t*2^g := by exact_mod_cast this
    linarith
  unfold Fit units
  by_cases m : X < 0
  · have ab := abs_of_neg m
    rw [ab] at far close
    rw [decide_eq_true m, cond_t]
    cases h1 : Nat.ble (48521*2^g) (10000*a)
    swap
    · left; have := far h1; exact ⟨by norm_num, by norm_num at this ⊢; linarith⟩
    cases h2 : Nat.ble (41589*2^g) (10000*a)
    swap
    · right; left; have := far h2; exact ⟨by norm_num, by norm_num at this ⊢; linarith⟩
    cases h3 : Nat.ble (34658*2^g) (10000*a)
    swap
    · right; right; left; have := far h3; exact ⟨by norm_num, by norm_num at this ⊢; linarith⟩
    cases h4 : Nat.ble (64*b) (2^g)
    swap
    · right; right; right; left
      refine ⟨by norm_num, ?_⟩
      have := Nat.le_of_ble_eq_true h4
      have : (64:ℝ)*b ≤ 2^g := by exact_mod_cast this
      have : (b:ℝ)/2^g ≤ 1/64 := by rw [div_le_div_iff₀ G (by norm_num)]; linarith
      rw [ab] at Xb; linarith
    cases h5 : Nat.ble (10000*b) (6931*2^g)
    swap
    · right; right; right; right; left; have := close h5; exact ⟨by norm_num, by norm_num at this ⊢; linarith⟩
    cases h6 : Nat.ble (10000*b) (13862*2^g)
    swap
    · right; right; right; right; right; left; have := close h6; exact ⟨by norm_num, by norm_num at this ⊢; linarith⟩
    cases h7 : Nat.ble (10000*b) (20794*2^g)
    swap
    · right; right; right; right; right; right; left; have := close h7
      exact ⟨by norm_num, by norm_num at this ⊢; linarith⟩
    cases h8 : Nat.ble (10000*b) (27725*2^g)
    swap
    · right; right; right; right; right; right; right; left; have := close h8
      exact ⟨by norm_num, by norm_num at this ⊢; linarith⟩
    right; right; right; right; right; right; right; right; left; norm_num
  · rw [decide_eq_false m, cond_f]
    right; right; right; right; right; right; right; right; right
    exact ⟨by norm_num, not_lt.mp m⟩

set_option maxHeartbeats 1000000 in
/-- **The general path.** -/
theorem outcome_value {x : W} (fx : finite x) (lo : -104 < real x) (hi : real x < 3) (sg : real x < 0 → 2^31 ≤ x.toNat) {c : ℝ}
    (h : Fit c (real x)) :
    ∃ V, Nearest V (outcome x) ∧ |V - cloglog (real x)| ≤ (c + 2.15*|real x|)/2^48*cloglog (real x) := by
  have A := abs_nonneg (real x)
  have c0 : 25.15 ≤ c := by
    unfold Fit at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> first | (exact h.1.ge) | (rw [h.1]; norm_num) | (rw [h]; norm_num)
  have I := core_word fx (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨w34, w16, -, -⟩ := words
  unfold outcome last
  generalize (asif_exp_df_scaled ⟨x, 0#32⟩).1 = v at *
  generalize (asif_exp_df_scaled ⟨x, 0#32⟩).2 = k at *
  rw [AsIf.Alg.sign_test, fle_real fx w34.1, w34.2]
  by_cases deep : real x ≤ -34
  · rw [decide_eq_true deep, decide_eq_true (sg (by linarith)), Bool.true_and, cond_t]
    obtain ⟨V, N, e⟩ := shallow_value I (by positivity) (by rw [abs_of_neg (by linarith)]; linarith)
      (exp_le_pow 49 (by norm_num; linarith))
    refine ⟨V, N, ?_⟩
    rw [cloglog_ratio]
    refine e.trans ?_
    have := mul_pos (exp_pos (real x)) (ratio_pos (-exp (real x)))
    gcongr ?_/2^48*_
    linarith
  have deep := not_le.mp deep
  rw [decide_eq_false (by linarith : ¬ real x ≤ -34), Bool.and_false, cond_f]
  have a34 : |real x| ≤ 34 := by rw [abs_le]; constructor <;> linarith
  have E0 : 1/2^50 ≤ exp (real x) := pow_le_exp 50 (by norm_num; linarith)
  have E3 : exp (real x) ≤ 20.1 := by
    calc exp (real x) ≤ exp 3 := exp_le_exp.mpr hi.le
      _ = exp 1^3 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ 2.7182818286^3 := by gcongr; exact exp_one_lt_d9.le
      _ ≤ _ := by norm_num
  obtain ⟨k1, k2⟩ := power_exponent I (n := 50) (by norm_num) E0 (E3.trans (by norm_num))
  have s := scaled_near I (by positivity) (by linarith) k1 k2
  have near := abs_le.mp (s.high_near (exp_pos _) (by norm_num [-abs_nonneg]; linarith))
  have Ep := exp_pos (real x)
  rw [flt_real s.ok.hi w16.1, w16.2]
  by_cases small : real (scaled v k).hi < 1/16
  · -- The series.
    rw [decide_eq_true small, cond_t]
    have E1 : exp (real x) ≤ 0.06250001 := by norm_num at near small ⊢; linarith [near.1]
    have x1 : real x < -2.7725 := by
      by_contra n
      have a := add_one_le_exp (real x + 0.6931471803*4)
      have b : exp (-(0.6931471803*4)) ≤ exp (real x)*exp (-(real x + 0.6931471803*4)) := by rw [← exp_add]; apply le_of_eq; congr 1; ring
      have c := pow_le_exp (X := -(0.6931471803*4)) 4 (by norm_num)
      have d : exp (real x) = exp (-(0.6931471803*4))*exp (real x + 0.6931471803*4) := by rw [← exp_add]; congr 1; ring
      have e : 1/2^4*(1 + 0.000088) ≤ exp (real x) := by
        rw [d]; gcongr
        exact le_trans (by norm_num at n ⊢; linarith) a
      norm_num at e; linarith
    have ab : |real x| = -real x := abs_of_neg (by linarith)
    rw [cloglog_ratio]
    have F0 := mul_pos (exp_pos (real x)) (ratio_pos (-exp (real x)))
    have B0 : 0 ≤ 17.001 + 2.15*|real x| := by positivity
    by_cases t1 : real x ≤ -4.8521
    · obtain ⟨V, N, e⟩ := low_value (D := 100) (M := 0.0078126) (δ3 := 122661) (δ2 := 324) (δ0 := 2.72) (ρ := 0.01) I B0
        (by norm_num [-abs_nonneg]; linarith) le_rfl E0 ((exp_le_pow 7 (by norm_num; linarith)).trans (by norm_num)) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      refine ⟨V, N, e.trans ?_⟩
      have c1 : 25.8 ≤ c := by
        unfold Fit at h
        rcases h with h | h | h | h | h | h | h | h | h | h <;> first | (exact h.1.ge) | (rw [h.1]; norm_num; done) | (rw [h]; norm_num) |
          (exfalso; have := h.2; norm_num at this t1; linarith)
      gcongr ?_/2^48*_
      norm_num at c1 ⊢; linarith
    by_cases t2 : real x ≤ -4.1589
    · obtain ⟨V, N, e⟩ := low_value (D := 27.5) (M := 0.015626) (δ3 := 245331) (δ2 := 1289) (δ0 := 11.45) (ρ := 0.01) I B0
        (by rw [ab]; norm_num at t1 ⊢; linarith) (by norm_num) E0 ((exp_le_pow 6 (by norm_num; linarith)).trans (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      refine ⟨V, N, e.trans ?_⟩
      have c1 : 34.6 ≤ c := by
        unfold Fit at h
        rcases h with h | h | h | h | h | h | h | h | h | h <;> first | (exact h.1.ge) | (rw [h.1]; norm_num; done) | (rw [h]; norm_num) |
          (exfalso; have := h.2; norm_num at this t1 t2; linarith)
      gcongr ?_/2^48*_
      norm_num at c1 ⊢; linarith
    by_cases t3 : real x ≤ -3.4658
    · obtain ⟨V, N, e⟩ := low_value (D := 26) (M := 0.03126) (δ3 := 490785) (δ2 := 5172) (δ0 := 83.7) (ρ := 0.43) I B0
        (by rw [ab]; norm_num at t2 ⊢; linarith) (by norm_num) E0 ((exp_le_pow 5 (by norm_num; linarith)).trans (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      refine ⟨V, N, e.trans ?_⟩
      have c1 : 107.6 ≤ c := by
        unfold Fit at h
        rcases h with h | h | h | h | h | h | h | h | h | h <;> first | (exact h.1.ge) | (rw [h.1]; norm_num; done) | (rw [h]; norm_num) |
          (exfalso; have := h.2; norm_num at this t1 t2 t3; linarith)
      gcongr ?_/2^48*_
      norm_num at c1 ⊢; linarith
    · obtain ⟨V, N, e⟩ := low_value (D := 24.5) (M := 0.0626) (δ3 := 982823) (δ2 := 20950) (δ0 := 679) (ρ := 54.9) I B0
        (by rw [ab]; norm_num at t3 ⊢; linarith) (by norm_num) E0 (E1.trans (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      refine ⟨V, N, e.trans ?_⟩
      have c1 : 758 ≤ c := by
        unfold Fit at h
        rcases h with h | h | h | h | h | h | h | h | h | h <;> first | (rw [h.1]; norm_num; done) | (rw [h]) |
          (exfalso; have := h.2; norm_num at this t1 t2 t3 x1; linarith)
      gcongr ?_/2^48*_
      norm_num at c1 ⊢; linarith
  · -- The second exponential.
    rw [decide_eq_false small, cond_f]
    have small := not_lt.mp small
    have E1 : 0.0624999 ≤ exp (real x) := by norm_num at near small ⊢; linarith [near.2]
    have x1 : -3.4658 < real x := by
      by_contra n
      have := exp_le_pow (X := real x) 5 (by norm_num at n ⊢; linarith)
      norm_num at this E1; linarith
    have a3 : |real x| ≤ 3.5 := by rw [abs_le]; constructor <;> norm_num at x1 ⊢ <;> linarith
    have x2 : |real x| ≤ 3 := by
      -- `e^x ≥ 0.0624999` gives `x > -2.78`.
      rw [abs_le]
      refine ⟨?_, hi.le⟩
      by_contra n
      have a := add_one_le_exp (-(real x + 0.6931471808*4))
      have d : exp (real x)*exp (-(real x + 0.6931471808*4)) = exp (-(0.6931471808*4)) := by rw [← exp_add]; congr 1; ring
      have c := exp_le_pow (X := -(0.6931471808*4)) 4 (by norm_num)
      have e : exp (real x)*1.2 ≤ 1/2^4 := by
        rw [← d] at c
        refine le_trans ?_ c
        gcongr
        exact le_trans (by norm_num at n ⊢; linarith) a
      norm_num at e E1; linarith
    have quad := quadratic_le_exp_of_nonneg Ep.le
    have one := add_one_le_exp (exp (real x))
    have lin : 2.718281828*exp (real x) ≤ exp (exp (real x)) := by
      have a := add_one_le_exp (exp (real x) - 1)
      have b : exp (exp (real x)) = exp 1*exp (exp (real x) - 1) := by rw [← exp_add]; congr 1; ring
      have c := exp_one_gt_d9
      rw [b]
      have : 2.718281828 ≤ exp 1 := by norm_num at c ⊢; linarith
      gcongr; linarith [add_one_le_exp (real x)]
    -- The bound from `L` and `κ`.
    have go {L κ : ℝ} (L0 : 0.05 ≤ L) (hL : L ≤ exp (exp (real x)) - 1) (κ0 : 0 ≤ κ) (hκ : exp (real x) ≤ κ*(exp (exp (real x)) - 1))
        (le : 18.02/L + 1.02 + 1.0001*(17.001 + 2.15*|real x| + 1/2^10 + 6.1)*κ ≤ c + 2.15*|real x|) :
        ∃ V, Nearest V (high (scaled v k)) ∧ |V - cloglog (real x)| ≤ (c + 2.15*|real x|)/2^48*cloglog (real x) := by
      obtain ⟨V, N, e⟩ := high_value s (by norm_num at E1 ⊢; linarith) E3 (by positivity) (by norm_num [-abs_nonneg]; linarith) L0 hL κ0 hκ
      refine ⟨V, N, e.trans ?_⟩
      have := cloglog_pos (real x)
      change _ ≤ (c + 2.15*|real x|)/2^48*cloglog (real x)
      change _/2^48*cloglog (real x) ≤ _
      gcongr
    have plain {m : ℝ} (m0 : 0 ≤ m) (hm : m ≤ exp (real x)) (L0 : 0.05 ≤ m + m^2/2)
        (le : 18.02/(m + m^2/2) + 1.02 + 1.0001*(17.001 + 2.15*|real x| + 1/2^10 + 6.1)*1 ≤ c + 2.15*|real x|) :
        ∃ V, Nearest V (high (scaled v k)) ∧ |V - cloglog (real x)| ≤ (c + 2.15*|real x|)/2^48*cloglog (real x) := by
      refine go L0 ?_ (by norm_num) (by linarith) le
      have : m^2 ≤ exp (real x)^2 := by gcongr
      linarith
    unfold Fit at h
    rcases h with h | h | h | h | h | h | h | h | h | h
    · exfalso; have := h.2; norm_num at this x1; linarith
    · exfalso; have := h.2; norm_num at this x1; linarith
    · exfalso; have := h.2; norm_num at this x1; linarith
    · have a := add_one_le_exp (real x)
      have b : 63/64 ≤ exp (real x) := by linarith [h.2]
      refine go (L := 1.675) (κ := 0.5875) (by norm_num) ?_ (by norm_num) ?_ ?_
      · norm_num at lin b ⊢; linarith
      · norm_num at lin b ⊢; linarith
      · rw [h.1]; norm_num [-abs_nonneg]; linarith
    · refine plain (m := 1/2) (by norm_num) ((le_of_eq (by norm_num)).trans (pow_le_exp 1 (by have := h.2; norm_num at this ⊢; linarith)))
        (by norm_num) ?_
      rw [h.1]; norm_num [-abs_nonneg]; linarith
    · refine plain (m := 1/4) (by norm_num) ((le_of_eq (by norm_num)).trans (pow_le_exp 2 (by have := h.2; norm_num at this ⊢; linarith)))
        (by norm_num) ?_
      rw [h.1]; norm_num [-abs_nonneg]; linarith
    · refine plain (m := 1/8) (by norm_num) ((le_of_eq (by norm_num)).trans (pow_le_exp 3 (by have := h.2; norm_num at this ⊢; linarith)))
        (by norm_num) ?_
      rw [h.1]; norm_num [-abs_nonneg]; linarith
    · refine plain (m := 1/16) (by norm_num) ((le_of_eq (by norm_num)).trans (pow_le_exp 4 (by have := h.2; norm_num at this ⊢; linarith)))
        (by norm_num) ?_
      rw [h.1]; norm_num [-abs_nonneg]; linarith
    · refine plain (m := 0.0624999) (by norm_num) E1 (by norm_num) ?_
      rw [h]; norm_num [-abs_nonneg]; linarith
    · have b : 1 ≤ exp (real x) := one_le_exp h.2
      refine go (L := 1.718) (κ := 0.582) (by norm_num) ?_ (by norm_num) ?_ ?_
      · norm_num at lin ⊢; linarith
      · norm_num at lin ⊢; linarith
      · rw [h.1]; norm_num [-abs_nonneg]; linarith

/-- **`2^-25 ≤ |x|`**, without the table. -/
theorem ordinary_rounds {x : W} (fx : finite x) (h1 : 0x33000000 ≤ x.toNat % 2^31) (low : -104 < real x) (top : real x < 3)
    (soft : x ∉ AsIf.Invcloglog.hardWords) : Nearest (cloglog (real x)) (outcome x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have code := Hypot1.abs_code x
  have below {c n : ℕ} (hc : value F.n c = n*2^149) (h : |real x| < n) : x.toNat % 2^31 < c := by
    by_contra m
    have a : value F.n c ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [hc] at a
    have : (n:ℝ) ≤ |real x| := by rw [code, le_div_iff₀ T]; exact_mod_cast a
    linarith
  have h2 : x.toNat % 2^31 < 0x42d00000 := below (n := 104) (by decide +kernel) (by
    rw [abs_lt]; constructor <;> push_cast <;> linarith)
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  have G : (0:ℝ) < 2^g := by positivity
  have sr := Expm1.sign_word hX
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ : ∃ r ∈ AsIf.Invcloglog.spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
    rcases lt_or_ge s 0 with n | n
    · exact coverOk_sound AsIf.Invcloglog.spans_cover.2 h1 h2 hg (by rw [cond_t]; omega)
    · have : 0 ≤ real x := by by_contra c; have := sr.mp (not_le.mp c); omega
      exact coverOk_sound AsIf.Invcloglog.spans_cover.1 h1 (below (n := 3) (by decide +kernel) (by
        rw [abs_of_nonneg this]; push_cast; exact top)) hg (by rw [cond_f]; omega)
  obtain ⟨swept, points⟩ := AsIf.Invcloglog.all_spans r mem
  have fit := List.all_eq_true.mp AsIf.Invcloglog.spans_fit r mem
  simp only [AsIf.Invcloglog.spanFits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨sound, g17⟩, sides⟩, hrel⟩ := fit
  subst rg
  have neg : r.lo < 0 ↔ real x < 0 := by
    rw [sr]
    constructor
    · intro h; have := sides.mp h; omega
    · intro h; omega
  have same : decide (r.lo < 0) = decide (real x < 0) := decide_eq_decide.mpr neg
  rw [same] at hrel
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => soft (List.contains_iff_mem.mp c))
    exact point_nearest (cloglog_makes 1 12 14) (AsIf.Invcloglog.ordinaryF_sound ok) hX trivial
  obtain ⟨-, apart⟩ := span_far (cloglog_makes r.n r.n 8) sound swept rlo rhi sk hX trivial
  -- The sizes.
  obtain ⟨a, ha⟩ : ∃ a, a = min r.lo.natAbs (r.hi-1).natAbs := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = max r.lo.natAbs (r.hi-1).natAbs := ⟨_, rfl⟩
  rw [← ha, ← hb] at hrel
  have mags : a ≤ s.natAbs ∧ s.natAbs ≤ b := by omega
  have size : |real x| *2^r.g = (s.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs, ← hX, abs_mul, abs_of_pos G]
  have Xa : (a:ℝ)/2^r.g ≤ |real x| := by rw [div_le_iff₀ G, size]; exact_mod_cast mags.1
  have Xb : |real x| ≤ (b:ℝ)/2^r.g := by rw [le_div_iff₀ G, size]; exact_mod_cast mags.2
  obtain ⟨V, N, near⟩ := outcome_value fx low top (fun n => by have := sr.mp n; omega) (units_fit Xa Xb)
  refine nearest_of_far N (near.trans ?_) apart
  have F0 := cloglog_pos (real x)
  refine mul_le_mul_of_nonneg_right ?_ F0.le
  unfold AsIf.Invcloglog.enough at hrel
  generalize units (decide (real x < 0)) r.g a b = U at *
  have h := Nat.le_of_ble_eq_true hrel
  have fl := floor_div (a := 215*b) (b := 2^r.g) (Nat.pow_pos (by decide))
  generalize 215*b/2^r.g = q at *
  have h : ((U:ℝ) + q + 1)*2^32 ≤ 100*r.rel := by exact_mod_cast h
  push_cast at fl
  have fl : 215*|real x| ≤ q + 1 := by
    refine le_trans ?_ fl
    calc 215*|real x| ≤ 215*(b/2^r.g) := by gcongr
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num [-abs_nonneg] at h ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ AsIf.Invcloglog.hardWords) : Nearest (cloglog (real x)) (as_if_invcloglogf_cr x) := by
  have ok := List.all_eq_true.mp AsIf.Invcloglog.entries_ok x h
  unfold AsIf.Sigmoid1.hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  exact point_nearest (cloglog_makes 1 12 14) ok.2 (word_real ok.1.2 ok.1.1) trivial

/-! ### The other inputs -/

theorem high_rounds {X : ℝ} (h : 3 ≤ X) : Nearest (cloglog X) 0x3f800000#32 := by
  have a : 20 ≤ exp X := by
    calc (20:ℝ) ≤ 2.7182818283^3 := by norm_num
      _ ≤ exp 1^3 := by gcongr; exact exp_one_gt_d9.le
      _ = exp 3 := by rw [← exp_natCast_mul]; norm_num
      _ ≤ _ := exp_le_exp.mpr h
  have b := exp_le_pow (X := -exp X) 26 (by norm_num; linarith)
  have c := exp_pos (-exp X)
  refine AsIfReal.nearest_one ?_ ?_ <;> unfold cloglog <;> norm_num at b ⊢ <;> linarith

theorem low_rounds {X : ℝ} (h : X ≤ -104) : Nearest (cloglog X) 0#32 := by
  have a := exp_le_pow (X := X) 150 (by norm_num; linarith)
  have b := add_one_le_exp (-exp X)
  refine AsIfReal.nearest_zero (le_trans ?_ a)
  unfold cloglog; linarith

/-- Next to 0 the value stays between two midpoints. -/
theorem tiny_rounds {x : W} (fx : finite x) (h : x.toNat % 2^31 < 0x33000000) (sg : real x < 0 → 2^31 ≤ x.toNat) :
    Nearest (cloglog (real x)) (outcome x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have s : |real x| ≤ 1/2^25 := by
    rw [Hypot1.abs_code, div_le_div_iff₀ T (by positivity)]
    have : value F.n (x.toNat % 2^31) ≤ value F.n 0x33000000 := value_le.mpr (by omega)
    rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at this
    have : (value F.n (x.toNat % 2^31) : ℝ) ≤ 2^124 := by exact_mod_cast this
    calc (value F.n (x.toNat % 2^31) : ℝ)*2^25 ≤ 2^124*2^25 := by gcongr
      _ = _ := by norm_num
  obtain ⟨s1, s2⟩ := abs_le.mp s
  obtain ⟨V, N, near⟩ := outcome_value fx (by norm_num at s1; linarith) (by norm_num at s2; linarith) sg
    (c := 53.35) (.inr (.inr (.inr (.inr (.inl ⟨rfl, by norm_num at s1 ⊢; linarith⟩)))))
  -- The value next to `1 - 1/e`.
  have sq : real x^2 ≤ 1/2^25*(1/2^25) := by rw [← sq_abs, pow_two]; gcongr
  have a : |exp (real x) - 1| ≤ 1.001/2^25 := by
    have a := abs_exp_sub_one_sub_id_le (x := real x) (s.trans (by norm_num))
    have b := abs_add_le (exp (real x) - 1 - real x) (real x)
    rw [sub_add_cancel] at b
    norm_num [-abs_nonneg] at a b sq s ⊢; linarith
  obtain ⟨u, hu⟩ : ∃ u, u = -(exp (real x) - 1) := ⟨_, rfl⟩
  have u1 : |u| ≤ 1.001/2^25 := by rw [hu, abs_neg]; exact a
  have sq : u^2 ≤ 1.001/2^25*(1.001/2^25) := by rw [← sq_abs, pow_two]; gcongr
  have b : |exp u - 1| ≤ 1.002/2^25 := by
    have a := abs_exp_sub_one_sub_id_le (x := u) (u1.trans (by norm_num))
    have b := abs_add_le (exp u - 1 - u) u
    rw [sub_add_cancel] at b
    norm_num [-abs_nonneg] at a b sq u1 ⊢; linarith
  obtain ⟨e1, e2⟩ : 0.36787944115 ≤ exp (-1) ∧ exp (-1) ≤ 0.3678794412 := by
    have l := exp_one_gt_d9
    have r := exp_one_lt_d9
    have p := exp_pos 1
    rw [exp_neg]
    constructor
    · rw [le_inv_comm₀ (by norm_num) p]; exact r.le.trans (by norm_num)
    · rw [inv_le_comm₀ p (by norm_num)]; exact le_trans (by norm_num) l.le
  have c : |cloglog (real x) - (1 - exp (-1))| ≤ 0.37/2^25 := by
    have : exp (-exp (real x)) = exp (-1)*exp u := by rw [← exp_add, hu]; congr 1; ring
    unfold cloglog
    rw [this, show 1 - exp (-1)*exp u - (1 - exp (-1)) = -(exp (-1)*(exp u - 1)) by ring, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-1)*|exp u - 1| ≤ 0.3678794412*(1.002/2^25) := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨c1, c2⟩ := abs_le.mp c
  have F1 : cloglog (real x) ≤ 1 := by unfold cloglog; linarith [exp_pos (-exp (real x))]
  have F0 := (cloglog_pos (real x)).le
  have small : |V - cloglog (real x)| ≤ 1/2^40 := by
    refine near.trans ?_
    calc (53.35 + 2.15*|real x|)/2^48*cloglog (real x) ≤ (53.35 + 2.15*(1/2^25))/2^48*1 := by gcongr
      _ ≤ _ := by norm_num
  -- The midpoints around it.
  have m1 : cut 0x3f21d2a6 = 21210445/2^25 := by
    unfold cut; rw [show mid 0x3f21d2a6 = 21210445*2^125 by decide +kernel]; push_cast; norm_num
  have m2 : cut 0x3f21d2a7 = 21210447/2^25 := by
    unfold cut; rw [show mid 0x3f21d2a7 = 21210447*2^125 by decide +kernel]; push_cast; norm_num
  have mono {a b : ℕ} (h : a ≤ b) : cut a ≤ cut b := by
    have : (mid a : ℝ) ≤ mid b := by exact_mod_cast mid_mono h
    unfold cut; gcongr
  refine nearest_of_far N small fun i => ?_
  rcases Nat.lt_or_ge i 0x3f21d2a7 with l | l
  · have := mono (show i ≤ 0x3f21d2a6 by omega)
    rw [m1] at this
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    norm_num at this c1 e2 ⊢; linarith
  · have := mono l
    rw [m2] at this
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    norm_num at this c2 e1 ⊢; linarith

end AsIfReal.Invcloglog

namespace AsIfReal
open AsIf AsIf.Invcloglog AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **`as_if_invcloglogf_cr` is correctly rounded.** For every finite input, subnormals and zeros included, the result is the
binary32 number nearest to `1 - e^(-e^x)`, ties to even, with gradual underflow. -/
theorem invcloglogf_correct {x : BitVec 32} (fx : finite x) :
    Nearest (1 - exp (-exp (real x))) (as_if_invcloglogf_cr x) := by
  change Nearest (AsIfReal.Invcloglog.cloglog (real x)) _
  have T : (0:ℝ) < 2^149 := by positivity
  have f := AsIf.Exp.fields fx
  obtain ⟨-, -, ⟨f1, r1⟩, f2, r2⟩ := AsIfReal.Invcloglog.words
  by_cases hard : x ∈ AsIf.Invcloglog.hardWords
  · exact AsIfReal.Invcloglog.hard_rounds hard
  rw [unfolded]
  -- A zero has no sign as a real number.
  have pos : x.toNat < 2^31 → 0 ≤ real x := fun h => by
    have : 0 ≤ val x := (val_code x).2.1 h
    unfold real; exact div_nonneg (by exact_mod_cast this) T.le
  have neg : 2^31 ≤ x.toNat → real x ≤ 0 := fun h => by
    have : val x ≤ 0 := (val_code x).2.2 h
    unfold real; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) T.le
  by_cases hi : 3 ≤ real x
  · rw [AsIf.Invcloglog.of_high f (by by_contra m; linarith [neg (by omega)])
      (by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_true hi)]
    exact AsIfReal.Invcloglog.high_rounds hi
  by_cases lo : real x ≤ -104
  · rw [AsIf.Invcloglog.of_low f (by by_contra m; linarith [pos (by omega)])
      (by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_true lo)]
    exact AsIfReal.Invcloglog.low_rounds lo
  rw [AsIf.Invcloglog.of_ordinary f (fun _ => by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_false hi)
    (fun _ => by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_false lo) hard]
  by_cases tiny : x.toNat % 2^31 < 0x33000000
  · exact AsIfReal.Invcloglog.tiny_rounds fx tiny fun n => by by_contra m; linarith [pos (by omega)]
  · exact AsIfReal.Invcloglog.ordinary_rounds fx (by omega) (not_le.mp lo) (not_le.mp hi) hard

/-- The remaining inputs: `+inf` gives 1, `-inf` gives 0, and a NaN gives a NaN. -/
theorem invcloglogf_special : as_if_invcloglogf_cr 0x7f800000#32 = 0x3f800000#32 ∧ as_if_invcloglogf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_invcloglogf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [unfolded, AsIf.Invcloglog.of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
