import AsIfReal.Asinh
import AsIfReal.Acos
import AsIf.MathCore.AcoshAll
import AsIf.MathCore.AcoshLow
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
`as_if_acoshf_cr` is correctly rounded. The logarithm of a pair and the walk over the midpoints are those of
`AsIfReal.Asinh`.
-/

namespace AsIfReal.Acosh
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg
open AsIfReal.Softsign AsIfReal.Hypot1 AsIfReal.Rsqrt1p AsIfReal.Expm1
open AsIfReal.Asin (of_val prod_ok word_pair)
open AsIfReal.Asinh (log_pair root_near root_sum large_real double_log logE quarter_word one_neg high_real bounds
  half_log sinh_near poly_pair within_real unit_real poly_ev Room walk loose_tol top_real spread spread_real between_real)
open AsIf.Asinh (Part farParts far_flat far_loose between)
open AsIf.Acosh
open Real (log)
open AsIf.Model (Within)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! Below 2: the argument of `log (1+u)`. -/

/-- `x - 1` is exact. -/
theorem one_less {x : W} (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x40000000) : finite x ∧
    finite (fsub x 0x3f800000#32) ∧ real (fsub x 0x3f800000#32) = real x - 1 ∧ 1/2^23 ≤ real x - 1 ∧ real x - 1 < 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m = x.toNat - 0x3f800000 := ⟨_, rfl⟩
  obtain ⟨v, r⟩ := high_real (h := x) (e := 0) (m := m) (by omega) (by omega) (by decide)
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have one : val 0x3f800000#32 = 2^149 := by decide +kernel
  have d : val x - val 0x3f800000#32 = ((m*2^126 : ℕ) : ℤ) := by
    rw [v, one]; push_cast; ring
  obtain ⟨f, e⟩ := fsub_exact fx real_one.1 (fits_of m 126 (by rw [d]; rfl) (by omega) (by decide))
  have T : real x - 1 = (m:ℝ)/2^23 := by rw [r]; ring
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have m2 : (m:ℝ) < 2^23 := by exact_mod_cast (show m < 2^23 by omega)
  refine ⟨fx, f, ?_, ?_, ?_⟩
  · unfold real at *
    rw [e, Int.cast_sub, sub_div, one, Int.cast_pow, Int.cast_ofNat, div_self (by positivity : (2:ℝ)^149 ≠ 0)]
  · rw [T]; gcongr
  · rw [T, div_lt_one (by positivity)]; exact m2

/-- `x - 1 + √(x^2 - 1)`. -/
theorem rest_real {x : W} (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x40000000) :
    let U := √(real x^2 - 1) + (real x - 1)
    Ok (rest x) ∧ |dv (rest x) - U| ≤ 103/10/2^48*U ∧ 1/2^12 ≤ U ∧ U ≤ 274/100 := by
  intro U
  obtain ⟨fx, ft, et, t0, t1⟩ := one_less lo hi
  obtain ⟨T, hT⟩ : ∃ T, T = real x - 1 := ⟨_, rfl⟩
  have eZ : real x^2 - 1 = T*(T+2) := by rw [hT]; ring
  have hU : U = √(T*(T+2)) + T := by change √_ + _ = _; rw [eZ, ← hT]
  have ex : real x = T + 1 := by rw [hT]; ring
  rw [hU]
  rw [← hT] at et t0 t1
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) t0
  obtain ⟨o1, e1⟩ := two_real fx real_one.1 (by
    rw [real_one.2, abs_one, ex, abs_of_pos (by linarith)]; norm_num at *; linarith)
  rw [real_one.2, ex, show T + 1 + 1 = T + 2 by ring] at e1
  have h1 := hi_pos o1 (by rw [e1]; linarith)
  have p1 := ok_parts o1
  rw [abs_of_pos h1, e1, abs_of_pos (by linarith : 0 < T+2)] at p1
  have m1 := mul_le_mul_of_nonneg_right p1.1 T0.le
  have m2 := mul_le_mul_of_nonneg_right p1.2.1 T0.le
  have Z0 : 0 < T*(T+2) := by positivity
  have Z1 : T*(T+2) ≤ 3 := by nlinarith
  have Z2 : 2*T ≤ T*(T+2) := by nlinarith
  have M0 : 0 < real (asif_df_2sum x 0x3f800000#32).hi * T := by positivity
  obtain ⟨⟨y, pr⟩, -, e2⟩ := mulf_real o1 ft (by rw [et, abs_of_pos M0]; norm_num at *; linarith)
    (by rw [et, abs_of_pos M0]; norm_num at *; linarith)
  have o2 := (ok_of_pair pr).1
  rw [et, abs_of_pos M0, e1, mul_comm (T+2)] at e2
  have near : |dv (asif_df_mul_f (asif_df_2sum x 0x3f800000#32) (fsub x 0x3f800000#32)) - T*(T+2)| ≤
      24/10/2^48*(T*(T+2)) := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨o, e⟩ := root_sum o2 (by norm_num at *; linarith) (by norm_num at *; linarith) near ft (by rw [et]; exact T0.le)
    (by rw [et]; norm_num at *; linarith)
  rw [et] at e
  refine ⟨o, e, ?_, ?_⟩
  · have : 1/2^12 ≤ √(T*(T+2)) := Real.le_sqrt_of_sq_le (by norm_num at *; linarith)
    linarith
  · have : √(T*(T+2)) ≤ 174/100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith⟩
    linarith

/-! The series. -/

/-- The polynomial `P` with `log (1+v)` near `v + v^2*P v` lies between -1/2 and -2/5. -/
theorem poly_value {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 63/1000) :
    2/5 ≤ -Log.poly polyCoeffs v ∧ -Log.poly polyCoeffs v ≤ 51/100 ∧
      |v + v^2*Log.poly polyCoeffs v - log (1+v)| ≤ v/2^51 + 107/100*v^9 := by
  -- The coefficients.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 422550200076076091865598787584/2^100 - 1/3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 253530120045645824004345298944/2^100 - 1/5 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -211275106334526877408977485824/2^100 + 1/6 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 181092950985232456561777967104/2^100 - 1/7 := ⟨_, rfl⟩
  have a1 : |a| ≤ 1/2^50 := by rw [ha, abs_le]; constructor <;> norm_num
  have b1 : |b| ≤ 1/2^50 := by rw [hb, abs_le]; constructor <;> norm_num
  have c1 : |c| ≤ 1/2^27 := by rw [hc, abs_le]; constructor <;> norm_num
  have d1 : |d| ≤ 1/2^27 := by rw [hd, abs_le]; constructor <;> norm_num
  have eP : Log.poly polyCoeffs v = -1/2 + v*(1/3 + a) - v^2/4 + v^3*(1/5 + b) + v^4*(-1/6 + c) + v^5*(1/7 + d) -
      v^6/8 := by
    rw [ha, hb, hc, hd]; simp only [polyCoeffs, Log.poly]; push_cast; ring
  have pw (n : ℕ) : 0 ≤ v^n := pow_nonneg v0 n
  have p2 : v^2 ≤ 4/1000 := by nlinarith
  have p3 : v^3 ≤ 4/1000*v := by rw [show v^3 = v^2*v by ring]; exact mul_le_mul_of_nonneg_right p2 v0
  have p4 : v^4 ≤ 4/1000*v^2 := by rw [show v^4 = v^2*v^2 by ring]; exact mul_le_mul_of_nonneg_right p2 (pw 2)
  have p5 : v^5 ≤ 4/1000*v^3 := by rw [show v^5 = v^2*v^3 by ring]; exact mul_le_mul_of_nonneg_right p2 (pw 3)
  have p6 : v^6 ≤ 4/1000*v^4 := by rw [show v^6 = v^2*v^4 by ring]; exact mul_le_mul_of_nonneg_right p2 (pw 4)
  have p7 : v^7 ≤ 63/1000*v^6 := by rw [show v^7 = v*v^6 by ring]; exact mul_le_mul_of_nonneg_right v1 (pw 6)
  have t (n : ℕ) {k K : ℝ} (h : |k| ≤ K) : |v^n*k| ≤ v^n*K := by
    rw [abs_mul, abs_of_nonneg (pw n)]; exact mul_le_mul_of_nonneg_left h (pw n)
  have q1 := abs_le.mp (t 1 a1)
  have q3 := abs_le.mp (t 3 b1)
  have q4 := abs_le.mp (t 4 c1)
  have q5 := abs_le.mp (t 5 d1)
  rw [pow_one] at q1
  refine ⟨?_, ?_, ?_⟩
  · rw [eP]; norm_num at *; linarith [pw 2, pw 3, pw 4, pw 5, pw 6]
  · rw [eP]; norm_num at *; linarith [pw 2, pw 3, pw 4, pw 5, pw 6]
  -- The series of the logarithm.
  have s := Real.abs_log_sub_add_sum_range_le (show |-v| < 1 by rw [abs_neg, abs_of_nonneg v0]; linarith) 8
  rw [abs_neg, abs_of_nonneg v0, sub_neg_eq_add] at s
  have e : ∑ i ∈ Finset.range 8, (-v)^(i+1)/((i:ℝ)+1) =
      -(v - v^2/2 + v^3/3 - v^4/4 + v^5/5 - v^6/6 + v^7/7 - v^8/8) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at s
  have s : |-(v - v^2/2 + v^3/3 - v^4/4 + v^5/5 - v^6/6 + v^7/7 - v^8/8) + log (1+v)| ≤ v^9/(1-v) := s
  have r : v^9/(1-v) ≤ 10673/10000*v^9 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 10673/10000*(1-v) by linarith) (pw 9)
    linarith
  have s := s.trans r
  have k : v + v^2*Log.poly polyCoeffs v - log (1+v) = -(-(v - v^2/2 + v^3/3 - v^4/4 + v^5/5 - v^6/6 + v^7/7 - v^8/8) +
      log (1+v)) + (v^3*a + v^5*b + (v^6*c + v^7*d)) := by rw [eP]; ring
  have q3 := t 3 a1
  have q5 := t 5 b1
  have q6 := t 6 c1
  have q7 := t 7 d1
  have low : v^3*(1/2^50) + v^5*(1/2^50) + v^7*(1/2^27) + v^6*(1/2^27) ≤ v/2^51 + 27/10000*v^9 := by
    have six : v^6/2^27 ≤ v/2^52 + v^9/2^12 := by
      rcases le_total v (1/2^5) with h | h
      · have : v^5 ≤ (1/2^5)^5 := by gcongr
        have := mul_le_mul_of_nonneg_left this v0
        rw [show v*v^5 = v^6 by ring] at this
        norm_num at *; linarith [pw 9]
      · have : (1/2^5)^3 ≤ v^3 := by gcongr
        have := mul_le_mul_of_nonneg_left this (pw 6)
        rw [show v^6*v^3 = v^9 by ring] at this
        norm_num at *; linarith
    norm_num at *; linarith [pw 9]
  have g1 := abs_add_le (-(-(v - v^2/2 + v^3/3 - v^4/4 + v^5/5 - v^6/6 + v^7/7 - v^8/8) + log (1+v)))
    (v^3*a + v^5*b + (v^6*c + v^7*d))
  have g2 := abs_add_le (v^3*a + v^5*b) (v^6*c + v^7*d)
  have g3 := abs_add_le (v^3*a) (v^5*b)
  have g4 := abs_add_le (v^6*c) (v^7*d)
  rw [abs_neg] at g1
  rw [k]
  linarith

/-- The pair polynomial. -/
theorem poly_real {u : DF} (o : Ok u) (h0 : 1/2^14 ≤ real u.hi) (h1 : real u.hi ≤ 1/16) :
    Ok (AsIf.Acosh.poly u) ∧ |dv (AsIf.Acosh.poly u) - Log.poly polyCoeffs (dv u)| ≤ 2027/16/2^48 ∧
      (real u.hi ≤ 1/32 → |dv (AsIf.Acosh.poly u) - Log.poly polyCoeffs (dv u)| ≤ 145/16/2^48) := by
  have l := o.small
  rw [abs_of_nonneg (show 0 ≤ real u.hi by linarith)] at l
  have l' := abs_le.mp l
  have D : dv u = real u.hi + real u.lo := rfl
  obtain ⟨s1, s2, -⟩ := poly_value (v := dv u) (by rw [D]; norm_num at *; linarith) (by rw [D]; norm_num at *; linarith)
  have big : 1/10 ≤ |Log.poly polyCoeffs (dv u)| := by rw [abs_of_neg (by linarith)]; linarith
  have low (h : real u.hi ≤ 1/32) := poly_pair (L := 2^144) (T := 2^154) (G := 145) (AsIf.Acosh.poly_near (by decide +kernel)) o
    (by norm_num) (by norm_num) (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big
    (by norm_num)
  obtain ⟨ok, near⟩ := poly_pair (L := 2^144) (T := 2^155 + 2^133) (G := 2027) (AsIf.Acosh.poly_near (by decide +kernel)) o
    (by norm_num) (by norm_num) (by push_cast; norm_num at *; linarith) (by push_cast; norm_num at *; linarith) big
    (by norm_num)
  exact ⟨ok, near.trans (by norm_num), fun h => (low h).2.trans (by norm_num)⟩

set_option maxHeartbeats 1000000 in
/-- The series on pairs, for a polynomial with the error `F/2^48`. -/
theorem series_core {u : DF} {F : ℝ} (o : Ok u) (d0 : 1/2^13 ≤ dv u) (h1 : real u.hi ≤ 1/16) (op : Ok (AsIf.Acosh.poly u))
    (ep : |dv (AsIf.Acosh.poly u) - Log.poly polyCoeffs (dv u)| ≤ F/2^48) (F0 : 0 ≤ F) (F1 : F ≤ 2^8) :
    Ok (asif_df_add u (asif_df_mul (AsIf.Acosh.poly u) (asif_df_mul u u))) ∧
      |dv (asif_df_add u (asif_df_mul (AsIf.Acosh.poly u) (asif_df_mul u u))) - log (1 + dv u)| ≤
        (314/100*dv u + (8+F)*dv u^2)/2^48 + 107/100*dv u^9 := by
  have v0 : 0 < dv u := lt_of_lt_of_le (by positivity) d0
  have h0 := hi_pos o v0
  have pu := ok_parts o
  rw [abs_of_pos h0, abs_of_pos v0] at pu
  have v1 : dv u ≤ 63/1000 := by norm_num at *; linarith
  obtain ⟨s1, s2, near⟩ := poly_value v0.le v1
  obtain ⟨v, hv⟩ : ∃ v, v = dv u := ⟨_, rfl⟩
  rw [← hv] at d0 v0 pu v1 ep s1 s2 near ⊢
  generalize Log.poly polyCoeffs v = P at *
  have aP : |P| = -P := abs_of_neg (by linarith)
  have b1 := abs_near ep
  have b2 := abs_near (x := P) (y := dv (AsIf.Acosh.poly u)) (d := F/2^48) (by rwa [abs_sub_comm])
  rw [aP] at b1 b2
  have pp := ok_parts op
  have ph1 : |real (AsIf.Acosh.poly u).hi| ≤ 511/1000 := by norm_num [-abs_nonneg] at *; linarith
  have ph0 : 39/100 ≤ |real (AsIf.Acosh.poly u).hi| := by norm_num [-abs_nonneg] at *; linarith
  have pv : |dv (AsIf.Acosh.poly u)| ≤ 511/1000 := by norm_num [-abs_nonneg] at *; linarith
  clear pp b1 b2
  -- The square.
  obtain ⟨V, hV⟩ : ∃ V, V = v^2 := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have V1 : 1/2^26 ≤ V := by rw [hV]; exact le_trans (le_of_eq (by norm_num)) (pow_le_pow_left₀ (by positivity) d0 2)
  have V2 : V ≤ 63/1000*v := by rw [hV, pow_two]; exact mul_le_mul_of_nonneg_right v1 v0.le
  -- The part of the error that comes from the polynomial.
  obtain ⟨W, hW⟩ : ∃ W, W = F*V := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have W1 : W ≤ 2^8*V := by rw [hW]; exact mul_le_mul_of_nonneg_right F1 V0.le
  have sq1 : real u.hi*real u.hi ≤ (1+1/2^21)*V := by
    calc _ ≤ ((1+1/2^23)*v)*((1+1/2^23)*v) := mul_le_mul pu.1 pu.1 h0.le (by positivity)
      _ = (1+1/2^23)^2*V := by rw [hV]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) V0.le
  have sq0 : (1-1/2^21)*V ≤ real u.hi*real u.hi := by
    calc (1-1/2^21)*V ≤ (1-1/2^23)^2*V := mul_le_mul_of_nonneg_right (by norm_num) V0.le
      _ = ((1-1/2^23)*v)*((1-1/2^23)*v) := by rw [hV]; ring
      _ ≤ _ := mul_le_mul pu.2.1 pu.2.1 (mul_nonneg (by norm_num) v0.le) h0.le
  have M0 : 0 < real u.hi*real u.hi := by positivity
  have ul := o.small.trans (mul_le_mul_of_nonneg_right (show (1:ℝ)/2^24 ≤ 1/2^24*(1+1/2^20) by norm_num) (abs_nonneg _))
  obtain ⟨oq, eq⟩ := df_mul_real o.hi o.lo o.hi o.lo ul ul (by rw [abs_of_pos M0]; norm_num at *; linarith)
    (by rw [abs_of_pos M0]; norm_num at *; linarith)
  rw [abs_of_pos M0, ← hv, ← pow_two, ← hV] at eq
  generalize asif_df_mul u u = q at *
  have eq : |dv q - V| ≤ 601/100/2^48*V := by norm_num [-abs_nonneg] at *; linarith
  clear sq1 sq0 M0 ul
  have eq' := abs_le.mp eq
  have q0 : 0 < dv q := by norm_num at *; linarith
  have pq := ok_parts oq
  have hq := hi_pos oq q0
  rw [abs_of_pos hq, abs_of_pos q0] at pq
  have qh1 : real q.hi ≤ (1+1/2^20)*V := by norm_num at *; linarith
  have qh0 : (1-1/2^20)*V ≤ real q.hi := by norm_num at *; linarith
  clear pq
  -- The product.
  have cp1 : |real (AsIf.Acosh.poly u).hi * real q.hi| ≤ 512/1000*V := by
    rw [abs_mul, abs_of_pos hq]
    calc _ ≤ 511/1000*((1+1/2^20)*V) := mul_le_mul ph1 qh1 hq.le (by norm_num)
      _ ≤ _ := by norm_num; linarith
  have cp0 : 1/2^60 ≤ |real (AsIf.Acosh.poly u).hi * real q.hi| := by
    rw [abs_mul, abs_of_pos hq]
    calc (1:ℝ)/2^60 ≤ 39/100*((1-1/2^20)*V) := by norm_num at *; linarith
      _ ≤ _ := mul_le_mul ph0 qh0 (mul_nonneg (by norm_num) V0.le) (abs_nonneg _)
  obtain ⟨om, em⟩ := df_mul_real op.hi op.lo oq.hi oq.lo
    (op.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (oq.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (cp1.trans (by norm_num at *; linarith)) cp0
  clear cp0
  generalize asif_df_mul (AsIf.Acosh.poly u) q = m at *
  have e1 : |dv (AsIf.Acosh.poly u)*dv q - P*V| ≤ (308/100*V + W)/2^48 := by
    have a := abs_add_le (dv (AsIf.Acosh.poly u)*(dv q - V)) ((dv (AsIf.Acosh.poly u) - P)*V)
    rw [show dv (AsIf.Acosh.poly u)*(dv q - V) + (dv (AsIf.Acosh.poly u) - P)*V = dv (AsIf.Acosh.poly u)*dv q - P*V by ring, abs_mul, abs_mul,
      abs_of_pos V0] at a
    have b1 := mul_le_mul pv eq (abs_nonneg _) (by norm_num)
    have b2 : |dv (AsIf.Acosh.poly u) - P| * V ≤ W/2^48 := by
      rw [hW]; exact (mul_le_mul_of_nonneg_right ep V0.le).trans (le_of_eq (by ring))
    norm_num [-abs_nonneg] at *; linarith
  have e2 := abs_add_le (dv m - dv (AsIf.Acosh.poly u)*dv q) (dv (AsIf.Acosh.poly u)*dv q - P*V)
  rw [sub_add_sub_cancel] at e2
  have e3 : |dv m - P*V| ≤ (62/10*V + W)/2^48 := by norm_num [-abs_nonneg] at *; linarith
  clear cp1 em e1 e2 eq eq' qh1 qh0 ph1 ph0 pv ep
  have PV : |P*V| ≤ 51/100*V := by
    rw [abs_mul, abs_of_pos V0, aP]; exact mul_le_mul_of_nonneg_right s2 V0.le
  have mz := abs_near e3
  have pm := ok_parts om
  have M1 : |real m.hi| ≤ 511/1000*V := by norm_num [-abs_nonneg] at *; linarith
  have M2 := abs_le.mp M1
  -- The sum.
  have ul := o.small
  rw [abs_of_pos h0] at ul
  have small : |real u.lo| + |real m.lo| ≤ 1/2^24*((1+1/2^23)*v + 511/1000*V) := by
    have := om.small
    norm_num [-abs_nonneg] at *; linarith
  have H0 : 9/10*v ≤ real u.hi + real m.hi := by norm_num at *; linarith
  have H1 : |real u.hi + real m.hi| ≤ (1+1/2^23)*v + 511/1000*V := by
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have Hp : |real u.hi + real m.hi| = real u.hi + real m.hi := abs_of_pos (by linarith)
  obtain ⟨oa, ea⟩ := Asin.df_add_real (r := u) (s := m) o.hi o.lo om.hi om.lo small (by rw [Hp]; norm_num at *; linarith)
    (by rw [abs_of_pos h0]; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨oa, ?_⟩
  rw [← hv] at ea
  generalize asif_df_add u m = R at *
  have t1 := abs_add_le (dv R - (v + dv m)) (dv m - P*V)
  rw [show dv R - (v + dv m) + (dv m - P*V) = dv R - (v + v^2*P) by rw [hV]; ring] at t1
  have t2 := abs_add_le (dv R - (v + v^2*P)) (v + v^2*P - log (1+v))
  rw [sub_add_sub_cancel] at t2
  have v9 : 0 ≤ v^9 := by positivity
  rw [show (314/100*v + (8+F)*v^2)/2^48 = (314/100*v + 8*V + W)/2^48 by rw [hW, hV]; ring]
  clear mz PV F0 F1
  norm_num [-abs_nonneg] at *; linarith

/-- **The series on pairs.** The polynomial is less exact above 1/32. -/
theorem series_real {u : DF} (o : Ok u) (d0 : 1/2^13 ≤ dv u) (h1 : real u.hi ≤ 1/16) :
    Ok (asif_df_add u (asif_df_mul (AsIf.Acosh.poly u) (asif_df_mul u u))) ∧
      (|dv (asif_df_add u (asif_df_mul (AsIf.Acosh.poly u) (asif_df_mul u u))) - log (1 + dv u)| ≤
          389/100/2^48*dv u + 107/100*dv u^9 ∨
        (312/10000 ≤ dv u ∧ |dv (asif_df_add u (asif_df_mul (AsIf.Acosh.poly u) (asif_df_mul u u))) - log (1 + dv u)| ≤
          12/2^48*dv u + 107/100*dv u^9)) := by
  have v0 : 0 < dv u := lt_of_lt_of_le (by positivity) d0
  have h0 := hi_pos o v0
  have pu := ok_parts o
  rw [abs_of_pos h0, abs_of_pos v0] at pu
  obtain ⟨op, ep, ep'⟩ := poly_real o (by norm_num at *; linarith) h1
  obtain ⟨oa, e⟩ := series_core o d0 h1 op ep (by norm_num) (by norm_num)
  refine ⟨oa, ?_⟩
  have square {r : ℝ} (h : dv u ≤ r) : dv u^2 ≤ r*dv u := by rw [pow_two]; exact mul_le_mul_of_nonneg_right h v0.le
  rcases le_total (real u.hi) (1/32) with h | h
  · left
    refine (series_core o d0 h1 op (ep' h) (by norm_num) (by norm_num)).2.trans ?_
    have sq := square (r := 313/10000) (by norm_num at *; linarith)
    clear e ep ep'
    norm_num at *; linarith
  · right
    refine ⟨by clear e ep ep'; norm_num at *; linarith, e.trans ?_⟩
    have sq := square (r := 626/10000) (by clear e ep ep'; norm_num at *; linarith)
    clear e ep ep'
    norm_num at *; linarith

/-! All branches. -/

/-- The error before the last rounding. -/
noncomputable def nearE (θ : ℝ) : ℝ := if θ < 1/16 then 15*θ/2^48 + 3/2*θ^9 else logE θ

/-- `e^t` up to the second order. -/
theorem exp_near {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1/16) : 1 + t + t^2/2 ≤ Real.exp t ∧ Real.exp t ≤ 1 + 1033/1000*t := by
  refine ⟨Real.quadratic_le_exp_of_nonneg t0, ?_⟩
  have b : |Real.exp t - (1 + t + t^2/2)| ≤ t^3*(2/9) := by
    have b := Real.exp_bound (x := t) (by rw [abs_of_nonneg t0]; linarith) (show 0 < 3 by norm_num)
    rw [abs_of_nonneg t0] at b
    refine le_trans (le_of_eq (congrArg abs ?_)) (b.trans (le_of_eq ?_))
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
    · rw [show Nat.factorial 3 = 6 from rfl]; norm_num
  have b := (abs_le.mp b).2
  have t2 : t^2 ≤ 1/16*t := by rw [pow_two]; exact mul_le_mul_of_nonneg_right t1 t0
  have t3 : t^3 ≤ 1/256*t := by
    rw [show t^3 = t^2*t by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) t0
  norm_num at *; linarith

theorem near_real {x : W} (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x40000000) :
    Ok (near (rest x)) ∧ |dv (near (rest x)) - Real.arcosh (real x)| ≤ nearE (Real.arcosh (real x)) - 1/2^88 := by
  obtain ⟨o, e, U0, U1⟩ := rest_real lo hi
  have θ : Real.arcosh (real x) = log (1 + (√(real x^2 - 1) + (real x - 1))) := by
    unfold Real.arcosh; congr 1; ring
  rw [θ]
  generalize √(real x^2 - 1) + (real x - 1) = U at *
  generalize rest x = u at *
  have Up : 0 < U := lt_of_lt_of_le (by positivity) U0
  have n := abs_le.mp e
  have v0 : 1/2^13 ≤ dv u := by norm_num at *; linarith
  have vp : 0 < dv u := lt_of_lt_of_le (by positivity) v0
  have h0 := hi_pos o vp
  have pu := ok_parts o
  rw [abs_of_pos h0, abs_of_pos vp] at pu
  have cmp : flt u.hi 0x3d800000#32 = decide (real u.hi < 1/16) := by
    have s : finite 0x3d800000#32 := by unfold finite; decide +kernel
    have v : real 0x3d800000#32 = 1/16 := of_val (k := 2^145) (by decide +kernel) (by push_cast; norm_num)
    rw [Bool.eq_iff_iff, Exp.flt_iff o.hi s, decide_eq_true_eq, ← v]
    unfold real
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    exact Int.cast_lt.symm
  have L0 : 0 ≤ log (1+U) := Real.log_nonneg (by linarith)
  have eL : Real.exp (log (1+U)) = 1+U := Real.exp_log (by linarith)
  unfold near
  rw [cmp]
  by_cases h : real u.hi < 1/16
  · rw [decide_eq_true h, cond_t]
    obtain ⟨oa, ea⟩ := series_real o v0 h.le
    refine ⟨oa, ?_⟩
    have small : log (1+U) < 1/16 := by
      by_contra m
      have a := (exp_near (t := 1/16) (by norm_num) le_rfl).1
      have b := Real.exp_le_exp.mpr (not_lt.mp m)
      rw [eL] at b
      norm_num at *; linarith
    have grow := (exp_near L0 small.le).2
    rw [eL] at grow
    have c := Log.log_close (a := 1 + dv u) (b := 1 + U) (B := 1) (d := 103/10/2^48*U) (by norm_num) (by linarith)
      (by linarith) (by rw [add_sub_add_left_eq_sub]; exact e)
    rw [div_one] at c
    have t := abs_add_le (dv (asif_df_add u (asif_df_mul (AsIf.Acosh.poly u) (asif_df_mul u u))) - log (1 + dv u))
      (log (1 + dv u) - log (1+U))
    rw [sub_add_sub_cancel] at t
    unfold nearE
    rw [ite_eq_left small]
    have L1 : 1/2^13 ≤ log (1+U) := by linarith
    generalize log (1+U) = L at *
    have vL : dv u ≤ 10331/10000*L := by norm_num at *; linarith
    have p9 : dv u^9 ≤ 1345/1000*L^9 := by
      calc dv u^9 ≤ (10331/10000*L)^9 := by gcongr
        _ = (10331/10000)^9*L^9 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have q9 : 0 ≤ L^9 := by positivity
    rcases ea with ea | ⟨v3, ea⟩ <;> refine t.trans ((add_le_add ea c).trans ?_)
    · norm_num at *; linarith
    · have L3 : 302/10000 ≤ L := by linarith
      have p9' : (302/10000)^8*L ≤ L^9 := by
        rw [show L^9 = L^8*L by ring]; exact mul_le_mul_of_nonneg_right (by gcongr) L0
      norm_num at *; linarith
  · rw [decide_eq_false h, cond_f]
    have h := not_lt.mp h
    have sm := o.small
    rw [abs_of_pos h0] at sm
    obtain ⟨oa, t, t1, -, t2, ea⟩ := addf_real o.hi o.lo (sm.trans (by rw [abs_of_pos h0]; norm_num at *; linarith))
      real_one.1 (by rw [abs_of_pos h0, real_one.2, abs_one]; norm_num at *; linarith)
      (by rw [abs_of_pos h0, real_one.2, abs_of_pos (by linarith)]; norm_num at *; linarith)
    rw [real_one.2, abs_of_pos (by linarith : 0 < real u.hi + 1)] at t2
    rw [real_one.2] at ea
    have near : |dv (asif_df_add_f u 0x3f800000#32) - (1+U)| ≤ 103/10/2^48*(1+U) := by
      have s := abs_add_le (dv (asif_df_add_f u 0x3f800000#32) - (dv u + 1)) (dv u - U)
      rw [show dv (asif_df_add_f u 0x3f800000#32) - (dv u + 1) + (dv u - U) =
        dv (asif_df_add_f u 0x3f800000#32) - (1+U) by ring] at s
      norm_num [-abs_nonneg] at *; linarith
    obtain ⟨ol, el⟩ := log_pair oa (by norm_num at *; linarith) (by norm_num at *; linarith) near
    refine ⟨ol, el.trans (sub_le_sub_right ?_ _)⟩
    unfold nearE
    split
    · next small =>
      have grow := (exp_near L0 small.le).2
      rw [eL] at grow
      have L1 : 6/100 ≤ log (1+U) := by norm_num at *; linarith
      generalize log (1+U) = L at *
      have p9 : (6/100)^9 ≤ L^9 := by gcongr
      unfold logE
      norm_num at *; linarith
    · exact le_rfl

/-- The asymptote of the inverse hyperbolic cosine. -/
theorem arcosh_large {X : ℝ} (h : 2^16 ≤ X) : |Real.arcosh X - (log (2*X) + -1/(4*X^2))| ≤ 1/2^62 := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) h
  have X2 : (2:ℝ)^32 ≤ X^2 := by
    calc (2:ℝ)^32 = (2^16)^2 := by norm_num
      _ ≤ _ := by gcongr
  have p : 0 ≤ X^2 - 1 := by linarith [(by norm_num : (1:ℝ) ≤ 2^32)]
  have b := half_log (u := -1/X^2) (r := √(X^2-1)/X) (by
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < X^2)]
      exact one_div_le_one_div_of_le (by positivity) X2)
    (by positivity) (by
      rw [div_pow, Real.sq_sqrt p]; linear_combination mul_inv_cancel₀ (by positivity : X^2 ≠ 0))
  have e : Real.arcosh X = log (2*X) + log ((1 + √(X^2-1)/X)/2) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have c : X*(√(X^2-1)/X) = √(X^2-1) := by rw [mul_div_assoc', mul_div_cancel_left₀ _ X0.ne']
    unfold Real.arcosh; congr 1; linear_combination (-1)*c
  rw [e, show log (2*X) + log ((1 + √(X^2-1)/X)/2) - (log (2*X) + -1/(4*X^2)) =
    log ((1 + √(X^2-1)/X)/2) - -1/X^2/4 by ring]
  exact b

/-- **The pair before the last rounding.** -/
theorem core_real {x : W} (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x7f800000) :
    Ok (core x) ∧ |dv (core x) - Real.arcosh (real x)| ≤ nearE (Real.arcosh (real x)) - 1/2^88 := by
  by_cases h1 : x.toNat < 0x47800000
  · have c1 : BitVec.ule 0x47800000#32 x = false := by
      rw [BitVec.ule_eq_decide_le, decide_eq_false_iff_not]; exact not_le.mpr h1
    by_cases h2 : x.toNat < 0x40000000
    · have c : core x = near (rest x) := by
        unfold core
        rw [c1, cond_f, show BitVec.ult x 0x40000000#32 = true by
          rw [BitVec.ult_eq_decide_lt, decide_eq_true_eq]; exact h2, cond_t]
      rw [c]; exact near_real lo h2
    -- From 2 on.
    obtain ⟨fx, x0, x1⟩ := bounds (a := x) (u := 2) (v := 2^16) (i := 0x40000000) (j := 0x47800000) (by omega) (by omega) (by decide)
      (by rw [show value F.n 0x40000000 = 2^150 by decide +kernel]; push_cast; norm_num)
      (by rw [show value F.n 0x47800000 = 2^165 by decide +kernel]; push_cast; norm_num)
    have c : core x = asif_log_df (sum x) 0#32 := by
      unfold core
      rw [c1, cond_f, show BitVec.ult x 0x40000000#32 = false by
        rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not]; exact h2, cond_f]
    rw [c]
    have X0 : 0 < real x := by linarith
    have sq0 : 4 ≤ real x^2 := by nlinarith
    have sq1 : real x^2 ≤ 2^32 := by
      calc real x^2 ≤ (2^16)^2 := by gcongr
        _ = _ := by norm_num
    obtain ⟨f2, -⟩ := mul_real fx fx (by rw [abs_of_pos (by positivity), ← pow_two]; norm_num at *; linarith)
    obtain ⟨o, e⟩ := prod_ok fx fx f2 (le_trans (by norm_num) x0) (le_trans (by norm_num) x0)
    rw [← pow_two] at e
    have h := hi_pos o (by rw [e]; positivity)
    have pr := ok_parts o
    rw [abs_of_pos h, e, abs_of_pos (by positivity : 0 < real x^2)] at pr
    have sm := o.small
    obtain ⟨fo, eo⟩ := one_neg
    obtain ⟨or, t, -, -, t1, er⟩ := addf_real o.hi o.lo
      (sm.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) fo
      (by rw [abs_of_pos h, eo, abs_neg, abs_one]; norm_num at *; linarith)
      (by rw [abs_of_pos h, eo, abs_of_pos (by norm_num at *; linarith)]; norm_num at *; linarith)
    rw [eo, abs_of_pos (by norm_num at *; linarith : 0 < real (asif_df_2prod x x).hi + -1)] at t1
    rw [abs_of_pos h] at sm
    rw [eo, e] at er
    have near : |dv (asif_df_add_f (asif_df_2prod x x) (fneg 0x3f800000#32)) - (real x^2 - 1)| ≤
        24/10/2^48*(real x^2 - 1) := by
      rw [sub_eq_add_neg (real x^2)]
      refine er.trans ?_
      norm_num [-abs_nonneg] at *; linarith
    obtain ⟨os, es⟩ := root_sum or (by norm_num at *; linarith) (by norm_num at *; linarith) near fx X0.le
      (x1.trans (by norm_num))
    have q0 := Real.sqrt_nonneg (real x^2 - 1)
    have q1 : √(real x^2 - 1) ≤ 2^16 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num at *; linarith⟩
    obtain ⟨ol, el⟩ := log_pair os (by linarith) (by norm_num at *; linarith) es
    have θ : Real.arcosh (real x) = log (√(real x^2 - 1) + real x) := by
      unfold Real.arcosh; rw [add_comm]
    refine ⟨ol, ?_⟩
    change |dv (asif_log_df (sum x) 0#32) - _| ≤ _ at el
    rw [θ]
    refine el.trans (sub_le_sub_right (le_of_eq ?_) _)
    unfold nearE
    rw [ite_eq_right]
    have a : 1 - (√(real x^2 - 1) + real x)⁻¹ ≤ log (√(real x^2 - 1) + real x) :=
      Real.one_sub_inv_le_log_of_pos (by linarith)
    have b : (√(real x^2 - 1) + real x)⁻¹ ≤ 1/2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    linarith
  -- Large inputs.
  obtain ⟨fx, x0, x1⟩ := bounds (a := x) (u := 2^16) (v := 2^128 - 2^104) (i := 0x47800000) (j := 0x7f7fffff) (by omega) (by omega) (by decide)
    (by rw [show value F.n 0x47800000 = 2^165 by decide +kernel]; push_cast; norm_num)
    (by rw [show value F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)
  have X0 : 0 < real x := lt_of_lt_of_le (by positivity) x0
  have big := arcosh_large x0
  have c : core x = large x := by
    unfold core
    rw [show BitVec.ule 0x47800000#32 x = true by rw [BitVec.ule_eq_decide_le, decide_eq_true_eq]; exact not_lt.mp h1, cond_t]
  obtain ⟨od, ed, d0, d1⟩ := double_log fx x0
  have pos : 0 ≤ 1/(4*real x^2) := by positivity
  have small : 1/(4*real x^2) ≤ 1/2^34 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (2:ℝ)^34 = 4*(2^16)^2 := by norm_num
      _ ≤ _ := by gcongr
  have neg : -1/(4*real x^2) = -(1/(4*real x^2)) := by ring
  have b := abs_le.mp big
  rw [neg] at b
  have E : nearE (Real.arcosh (real x)) = logE (Real.arcosh (real x)) := by
    unfold nearE; rw [ite_eq_right]
    exact not_lt.mpr (by linarith [b.1, (by norm_num : (1:ℝ)/2^62 + 1/2^34 ≤ 1)])
  rw [c, E]
  unfold large
  by_cases h3 : x.toNat < 0x4c800000
  · rw [show BitVec.ult x 0x4c800000#32 = true by rw [BitVec.ult_eq_decide_lt, decide_eq_true_eq]; exact h3, cond_t]
    obtain ⟨-, -, x2⟩ := bounds (a := x) (u := 2^16) (v := 2^26) (i := 0x47800000) (j := 0x4c800000) (by omega) (by omega) (by decide)
      (by rw [show value F.n 0x47800000 = 2^165 by decide +kernel]; push_cast; norm_num)
      (by rw [show value F.n 0x4c800000 = 2^175 by decide +kernel]; push_cast; norm_num)
    exact large_real fx x0 (x2.trans (by norm_num)) (s := -1) (finite_neg quarter_word.1)
      (by change real (fneg 0x3e800000#32) = _; rw [real_neg, quarter_word.2]; norm_num) (by norm_num)
      (big.trans (by norm_num))
  · rw [show BitVec.ult x 0x4c800000#32 = false by
      rw [BitVec.ult_eq_decide_lt, decide_eq_false_iff_not]; exact h3, cond_f]
    obtain ⟨-, x2, -⟩ := bounds (a := x) (u := 2^26) (v := 2^128 - 2^104) (i := 0x4c800000) (j := 0x7f7fffff) (by omega) (by omega) (by decide)
      (by rw [show value F.n 0x4c800000 = 2^175 by decide +kernel]; push_cast; norm_num)
      (by rw [show value F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)
    refine ⟨od, ?_⟩
    have small : 1/(4*real x^2) ≤ 1/2^54 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (2:ℝ)^54 = 4*(2^26)^2 := by norm_num
        _ ≤ _ := by gcongr
    have t := abs_add_le (dv (asif_log_df ⟨x, 0#32⟩ 1#32) - log (2*real x)) (log (2*real x) - Real.arcosh (real x))
    rw [sub_add_sub_cancel] at t
    have t2 : |log (2*real x) - Real.arcosh (real x)| ≤ 1/2^53 := by
      have c : (1:ℝ)/2^62 + 1/2^54 ≤ 1/2^53 := by norm_num
      rw [abs_le]; constructor <;> linarith [b.1, b.2]
    refine t.trans ((add_le_add ed t2).trans ?_)
    have t3 := abs_le.mp t2
    unfold logE; norm_num at t3 ⊢; linarith

/-! The tolerance of the patches. -/

theorem cosh_near {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : Real.cosh t ≤ 1 + t^2/2 + 5/96*t^4 := by
  have b1 : |Real.exp t - (1 + t + t^2/2 + t^3/6)| ≤ t^4*(5/96) := by
    have b := Real.exp_bound (x := t) (by rwa [abs_of_nonneg t0]) (show 0 < 4 by norm_num)
    rw [abs_of_nonneg t0] at b
    refine le_trans (le_of_eq (congrArg abs ?_)) (b.trans (le_of_eq ?_))
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
    · rw [show Nat.factorial 4 = 24 from rfl]; norm_num
  have b2 : |Real.exp (-t) - (1 - t + t^2/2 - t^3/6)| ≤ t^4*(5/96) := by
    have b := Real.exp_bound (x := -t) (by rwa [abs_neg, abs_of_nonneg t0]) (show 0 < 4 by norm_num)
    rw [abs_neg, abs_of_nonneg t0] at b
    refine le_trans (le_of_eq (congrArg abs ?_)) (b.trans (le_of_eq ?_))
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
    · rw [show Nat.factorial 4 = 24 from rfl]; norm_num
  have b1 := (abs_le.mp b1).2
  have b2 := (abs_le.mp b2).2
  rw [Real.cosh_eq]
  linarith

/-- The hyperbolic cosine at two close arguments. -/
theorem cosh_close {t θ E : ℝ} (θ0 : 0 < θ) (θ1 : θ ≤ 1/4) (small : E ≤ θ/2^30) (near : |t - θ| ≤ E) :
    |Real.exp t + ((1 : ℤ) : ℝ)*Real.exp (-t) - 2*Real.cosh θ| ≤ 20253/10000*θ*E := by
  obtain ⟨a, ha⟩ : ∃ a, a = (t+θ)/2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (t-θ)/2 := ⟨_, rfl⟩
  have n := abs_le.mp near
  have E0 : 0 ≤ E := (abs_nonneg _).trans near
  have a0 : 0 < a := by rw [ha]; norm_num at *; linarith
  have a1 : a ≤ θ*(1+1/2^30) := by rw [ha]; norm_num at *; linarith
  have b1 : |b| ≤ E/2 := by rw [hb, abs_div, abs_two]; linarith
  have b2 : |b| ≤ 1/2^30 := by norm_num at *; linarith
  have e : Real.exp t + ((1 : ℤ) : ℝ)*Real.exp (-t) - 2*Real.cosh θ = 4*(Real.sinh a*Real.sinh b) := by
    have c1 := Real.cosh_add a b
    have c2 := Real.cosh_sub a b
    rw [show a + b = t by rw [ha, hb]; ring, Real.cosh_eq t] at c1
    rw [show a - b = θ by rw [ha, hb]; ring] at c2
    push_cast; linarith
  have sa : |Real.sinh a| ≤ 10126/10000*a := by
    have s := abs_near (sinh_near (X := a) (by rw [abs_of_pos a0]; norm_num at *; linarith))
    rw [abs_of_pos a0] at s
    have : a^2 ≤ 6251/100000 := by
      have : a ≤ 25001/100000 := by norm_num at *; linarith
      calc a^2 ≤ (25001/100000)^2 := by gcongr
        _ ≤ _ := by norm_num
    have : a^3 ≤ 6251/100000*a := by
      rw [show a^3 = a^2*a by ring]; exact mul_le_mul_of_nonneg_right this a0.le
    linarith
  have sb : |Real.sinh b| ≤ (1+1/2^30)*|b| := by
    have s := abs_near (sinh_near (X := b) (b2.trans (by norm_num)))
    have : |b|^3 ≤ 1/2^30*|b| := by
      rw [show |b|^3 = |b|^2*|b| by ring]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |b|^2 ≤ (1/2^30)^2 := by gcongr
        _ ≤ _ := by norm_num
    norm_num [-abs_nonneg] at *; linarith [abs_nonneg b]
  rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc 4*(|Real.sinh a| * |Real.sinh b|) ≤ 4*((10126/10000*(θ*(1+1/2^30)))*((1+1/2^30)*(E/2))) := by
        gcongr
        · exact sa.trans (mul_le_mul_of_nonneg_left a1 (by norm_num))
        · exact sb.trans (mul_le_mul_of_nonneg_left b1 (by norm_num))
    _ = 4*(10126/10000)*(1+1/2^30)^2/2*(θ*E) := by ring
    _ ≤ 20253/10000*(θ*E) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- The checks on a patch allow the error. -/
theorem patch_tol {p : Part} {r : Hyp.Patch} (hp : p.sweep = .inl r) (tol : tolerant p = true) (h35 : p.h ≤ 35)
    {t θ : ℝ} (θ0 : 1/2^12 ≤ θ) (s0 : 2^24 ≤ θ*2^p.g) (s1 : θ*2^p.g < 2^25) (near : |t - θ| ≤ nearE θ) :
    nearE θ ≤ θ/2^30 ∧ 2^p.h*(20253/10000*θ*nearE θ) ≤ 2^p.w/4 ∧ Room p t (20253/10000*θ*nearE θ) := by
  have g : p.g = r.g := by unfold Part.g; rw [hp]
  unfold tolerant at tol
  rw [hp] at tol
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at tol
  obtain ⟨⟨⟨⟨rate, d2⟩, -⟩, g27⟩, -⟩ := tol
  have G0 : (0:ℝ) < 2^r.g := by positivity
  have θp : 0 < θ := lt_of_lt_of_le (by positivity) θ0
  rw [g] at s0 s1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2^24/2^r.g := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; positivity
  have θX : θ ≤ 2*X := by rw [hX, ← mul_div_assoc, le_div_iff₀ G0]; norm_num at *; linarith
  have Xθ : X ≤ θ := by rw [hX, div_le_iff₀ G0]; exact s0
  have θX2 : θ^2 ≤ 4*X^2 := by
    calc θ^2 ≤ (2*X)^2 := by gcongr
      _ = _ := by ring
  have rate : ((rateOf r.g : ℕ) : ℝ) ≤ p.rate := by exact_mod_cast rate
  have X2 : 0 < X^2 := by positivity
  have rate := mul_le_mul_of_nonneg_right rate X2.le
  obtain ⟨E, hE⟩ : ∃ E, E = nearE θ*2^50 := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; unfold nearE logE; split <;> positivity
  -- What each binade needs.
  have key : E ≤ θ*2^19 ∧ θ*E ≤ 2000 ∧ 20253/10000*(θ*E) + θ^2/2^10 < rateOf r.g*X^2 := by
    have eight {k : ℝ} (h : θ ≤ k) : θ^9 ≤ k^8*θ := by
      rw [show θ^9 = θ^8*θ by ring]; gcongr
    have quarter {n : ℕ} (h : r.g = n) : X = 2^24/2^n := by rw [hX, h]
    by_cases h1 : r.g = 27
    · have x := quarter h1
      norm_num at x
      have big : ¬ θ < 1/16 := not_lt.mpr (by linarith)
      have e : E = 48*θ + 135 := by rw [hE]; unfold nearE logE; rw [ite_eq_right big]; ring
      have m : θ*E ≤ 1/4*147 := mul_le_mul (by linarith) (by rw [e]; linarith) E0.le (by norm_num)
      have m2 : θ^2 ≤ 1/16 := by rw [x] at θX2; norm_num at *; linarith
      rw [show rateOf r.g = 4850 by rw [h1]; rfl, x]
      refine ⟨by rw [e]; norm_num at *; linarith, m.trans (by norm_num), ?_⟩
      norm_num at *; linarith
    by_cases h2 : r.g = 28
    · have x := quarter h2
      norm_num at x
      have big : ¬ θ < 1/16 := not_lt.mpr (by linarith)
      have e : E = 48*θ + 135 := by rw [hE]; unfold nearE logE; rw [ite_eq_right big]; ring
      have m : θ*E ≤ 1/8*141 := mul_le_mul (by linarith) (by rw [e]; linarith) E0.le (by norm_num)
      have m2 : θ^2 ≤ 1/64 := by rw [x] at θX2; norm_num at *; linarith
      rw [show rateOf r.g = 9400 by rw [h2]; rfl, x]
      refine ⟨by rw [e]; norm_num at *; linarith, m.trans (by norm_num), ?_⟩
      norm_num at *; linarith
    -- Below 1/16.
    have low : θ < 1/16 := by
      have : (2:ℝ)^29 ≤ 2^r.g := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_left this θp.le
      norm_num at *; linarith
    have e : E = 60*θ + 3/2*2^50*θ^9 := by
      rw [hE]; unfold nearE; rw [ite_eq_left low]; ring
    have go {c k : ℝ} (ck : 60 + 3/2*2^50*k^8 ≤ c) (h : θ ≤ k) :
        E ≤ c*θ ∧ θ*E ≤ c*k^2 ∧ θ*E ≤ c*(4*X^2) := by
      have b : E ≤ c*θ := by
        have := mul_le_mul_of_nonneg_right ck θp.le
        rw [e]; linarith [mul_le_mul_of_nonneg_left (eight h) (show (0:ℝ) ≤ 3/2*2^50 by positivity)]
      have c0 : 0 ≤ c := by
        have : 0 < c*θ := lt_of_lt_of_le E0 b
        exact (pos_of_mul_pos_left this θp.le).le
      have sq : θ*E ≤ c*θ^2 := (mul_le_mul_of_nonneg_left b θp.le).trans (le_of_eq (by ring))
      exact ⟨b, sq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ θp.le h 2) c0),
        sq.trans (mul_le_mul_of_nonneg_left θX2 c0)⟩
    by_cases h3 : r.g = 29
    · obtain ⟨b1, b3, b2⟩ := go (c := 393276) (k := 1/16) (by norm_num) low.le
      rw [show rateOf r.g = 3300000 by rw [h3]; rfl]
      refine ⟨by norm_num at *; linarith, b3.trans (by norm_num), ?_⟩
      norm_num at *; linarith [pow_pos X0 2]
    by_cases h4 : r.g = 30
    · have x := quarter h4
      norm_num at x
      obtain ⟨b1, b3, b2⟩ := go (c := 1596) (k := 1/32) (by norm_num) (by linarith)
      rw [show rateOf r.g = 13200 by rw [h4]; rfl]
      refine ⟨by norm_num at *; linarith, b3.trans (by norm_num), ?_⟩
      norm_num at *; linarith [pow_pos X0 2]
    · have lower : θ ≤ 1/64 := by
        have : (2:ℝ)^31 ≤ 2^r.g := pow_le_pow_right₀ (by norm_num) (by omega)
        have := mul_le_mul_of_nonneg_left this θp.le
        norm_num at *; linarith
      obtain ⟨b1, b3, b2⟩ := go (c := 66) (k := 1/64) (by norm_num) lower
      rw [show rateOf r.g = 560 by unfold rateOf; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]]
      refine ⟨by norm_num at *; linarith, b3.trans (by norm_num), ?_⟩
      norm_num at *; linarith [pow_pos X0 2]
  obtain ⟨k1, k2, k3⟩ := key
  have back : nearE θ = E/2^50 := by rw [hE]; ring
  have small : nearE θ ≤ θ/2^30 := by rw [back]; norm_num at *; linarith
  have θ4 : θ ≤ 1/4 := by
    have : (2:ℝ)^27 ≤ 2^r.g := pow_le_pow_right₀ (by norm_num) g27
    have := mul_le_mul_of_nonneg_left this θp.le
    norm_num at *; linarith
  refine ⟨small, ?_, ?_⟩
  · have H1 : (2:ℝ)^p.h ≤ 2^35 := pow_le_pow_right₀ (by norm_num) h35
    have W0 : (1:ℝ) ≤ 2^p.w := one_le_pow₀ (by norm_num)
    have T0 : 0 ≤ 20253/10000*θ*nearE θ := by rw [back]; positivity
    calc _ ≤ 2^35*(20253/10000*θ*nearE θ) := mul_le_mul_of_nonneg_right H1 T0
      _ = 20253/10000*(θ*E)/2^15 := by rw [back]; ring
      _ ≤ 1/4 := by norm_num at *; linarith
      _ ≤ _ := by linarith
  · unfold Room
    rw [hp]
    dsimp only
    rw [d2, ← hX, back]
    have n := abs_le.mp near
    have t0 : 0 < t := by norm_num at *; linarith
    have t1 : t ≤ 101/100*θ := by norm_num at *; linarith
    have cube : t^3 ≤ 2*θ^2 := by
      calc t^3 ≤ (101/100*θ)^3 := by gcongr
        _ = (101/100)^3*(θ*θ^2) := by ring
        _ ≤ (101/100)^3*(1/4*θ^2) := by gcongr
        _ ≤ _ := by norm_num; linarith [sq_nonneg θ]
    rw [show 20253/10000*θ*(E/2^50) + t^3/2^62 = (20253/10000*(θ*E) + t^3/2^12)/2^50 by ring,
      div_lt_div_iff_of_pos_right (by positivity)]
    norm_num at *; linarith [sq_nonneg θ]

/-! All inputs above 1. -/

theorem double_cosh {X : ℝ} (h : 1 ≤ X) :
    Real.exp (Real.arcosh X) + ((1 : ℤ) : ℝ)*Real.exp (-Real.arcosh X) = 2*X := by
  have := Real.cosh_eq (Real.arcosh X)
  rw [Real.cosh_arcosh h] at this
  push_cast; linarith

/-- A tested input. -/
theorem point_real {x : W} (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x7f800000) (x1 : 1 ≤ real x)
    (h : good x = true) : Nearest (Real.arcosh (real x)) (as_if_acoshf_cr x) := by
  unfold good at h
  rw [forceWord_eq, fast_eq lo hi] at h
  exact between_real (by decide) h (Real.arcosh_nonneg x1) (double_cosh x1)

/-- The smallest result lies closely below `2^-11`. -/
theorem least {X : ℝ} (h : 1 + 1/2^23 ≤ X) : 1/2^11*(1 - 1/2^26) ≤ Real.arcosh X := by
  have X1 : 1 ≤ X := le_trans (by norm_num) h
  by_contra m
  have m := not_le.mp m
  have t0 := Real.arcosh_nonneg X1
  have c := cosh_near t0 (m.le.trans (by norm_num))
  rw [Real.cosh_arcosh X1] at c
  have t2 : Real.arcosh X^2 ≤ (1/2^11*(1 - 1/2^26))^2 := pow_le_pow_left₀ t0 m.le 2
  have t4 : Real.arcosh X^4 ≤ (1/2^11*(1 - 1/2^26))^4 := pow_le_pow_left₀ t0 m.le 4
  norm_num at *; linarith

/-- **An input above 1.** -/
theorem above_one {x : W} (lo : 0x3f800000 < x.toNat) (hi : x.toNat < 0x7f800000) :
    Nearest (Real.arcosh (real x)) (as_if_acoshf_cr x) := by
  obtain ⟨fx, x0, x1⟩ := bounds (a := x) (u := 1 + 1/2^23) (v := 2^128 - 2^104) (i := 0x3f800001) (by omega)
    (show x.toNat ≤ 0x7f7fffff by omega) (by decide)
    (by rw [show value F.n 0x3f800001 = 2^149 + 2^126 by decide +kernel]; push_cast; norm_num)
    (by rw [show value F.n 0x7f7fffff = 2^277 - 2^253 by decide +kernel, Nat.cast_sub (by decide)]; push_cast; norm_num)
  have X1 : 1 ≤ real x := le_trans (by norm_num) x0
  have v0 : val x ≠ 0 := by
    intro z
    have : (0:ℝ) < real x := by linarith
    unfold real at this; rw [z] at this; simp at this
  obtain ⟨o, e⟩ := core_real lo hi
  have θ0 := least x0
  have θ1 : Real.arcosh (real x) ≤ 129*log 2 := by
    have l : Real.arcosh (real x) ≤ log (2*(2^128)) := by
      unfold Real.arcosh
      refine Real.log_le_log (by linarith [Real.sqrt_nonneg (real x^2 - 1)]) ?_
      have : √(real x^2 - 1) ≤ real x := Real.sqrt_le_iff.mpr ⟨by linarith, by linarith⟩
      norm_num at *; linarith
    rw [← pow_succ', Real.log_pow, show ((128+1 : ℕ) : ℝ) = 129 by norm_num] at l
    exact l
  have hX := double_cosh X1
  have cosh := Real.cosh_arcosh X1
  have point := point_real lo hi X1
  have l1 := Real.log_two_lt_d9
  generalize Real.arcosh (real x) = θ at *
  have θ90 : θ ≤ 90 := by linarith
  have θ12 : 1/2^12 ≤ θ := by norm_num at *; linarith
  have θp : 0 < θ := lt_of_lt_of_le (by positivity) θ12
  obtain ⟨g, g0, g1, s0, s1⟩ := Asinh.scale_of (n := 12) (by linarith : θ < 128) θ12
  have G0 : (0:ℝ) < 2^g := by positivity
  have big : 1/16 ≤ θ → nearE θ = logE θ ∧ g ≤ 28 := by
    intro q
    refine ⟨by unfold nearE; rw [ite_eq_right (not_lt.mpr q)], ?_⟩
    by_contra m
    have : (2:ℝ)^29 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul q this (by positivity) (by linarith)
    norm_num at *; linarith
  have ninth : θ < 1/16 → θ^9 ≤ (1/16)^8*θ := by
    intro q
    rw [show θ^9 = θ^8*θ by ring]; gcongr
  have E0 : 0 < nearE θ := by unfold nearE logE; split <;> positivity
  have E1 : nearE θ ≤ θ/2^30 ∧ nearE θ*2^g ≤ 1/4 := by
    by_cases q : θ < 1/16
    · have n := ninth q
      have e : nearE θ = 15*θ/2^48 + 3/2*θ^9 := by unfold nearE; rw [ite_eq_left q]
      have b : nearE θ ≤ θ/2^30 := by rw [e]; norm_num at *; linarith
      refine ⟨b, (mul_le_mul_of_nonneg_right b G0.le).trans ?_⟩
      rw [div_mul_eq_mul_div]; norm_num at *; linarith
    · obtain ⟨e, g28⟩ := big (not_lt.mp q)
      have b : (2:ℝ)^g ≤ 2^28 := pow_le_pow_right₀ (by norm_num) g28
      have q := not_lt.mp q
      rw [e] at E0 ⊢
      refine ⟨by unfold logE; norm_num; linarith, (mul_le_mul_of_nonneg_left b E0.le).trans ?_⟩
      unfold logE; norm_num; linarith
  have fam : ∀ p ∈ AsIf.Acosh.parts, p.σ = 1 ∨ p.σ = 0 := by
    intro p mem
    rcases List.mem_append.mp mem with h | h
    · exact .inl (of_decide_eq_true (List.all_eq_true.mp near_sign p h))
    · exact .inr (of_decide_eq_true (List.all_eq_true.mp far_flat p h))
  have done := walk parts_ok fx v0 (by omega) (cover_ok g (by omega) g0) s0 s1.le E1.2 (fun z zo zn => ?_)
    (fun p mem pg t tn tl th => ?_)
  · rcases done with far | good
    · by_cases hard : x ∈ hardWords
      · exact point (List.all_eq_true.mp entries_ok x hard)
      · rw [ordinary lo hi hard]
        refine Acos.sum_far o e θp ?_ (fun i => by rw [sub_add_cancel]; exact far i)
        rw [sub_add_cancel]; linarith [E1.1]
    · exact point good
  · -- The midpoints around the result are in the table.
    have zn := abs_lt.mp zn
    unfold first last
    constructor
    · split
      · next h =>
        rw [h] at zn
        have : (2:ℝ)^25 - 1 < z := by norm_num at *; linarith
        have : (2:ℤ)^25 - 1 < z := by exact_mod_cast this
        omega
      · have : (2:ℝ)^24 - 1 < z := by linarith
        have : (2:ℤ)^24 - 1 < z := by exact_mod_cast this
        omega
    · split
      · next h =>
        rw [h] at zn
        have : (z:ℝ) < 23439865 := by norm_num at *; linarith
        exact_mod_cast this
      · have : (z:ℝ) < 2^25 + 1 := by linarith
        have : z < (2:ℤ)^25 + 1 := by exact_mod_cast this
        omega
  · -- The tolerance.
    have tol := List.all_eq_true.mp tolerant_ok p mem
    have ok := (parts_ok p mem).1
    rw [← pg] at s0 s1
    have h35 : p.h ≤ 35 := by
      unfold Part.ok at ok
      simp only [Bool.and_eq_true, Nat.ble_eq] at ok
      exact ok.1.1.1.1.1.1.2
    rw [← pg] at tl th
    rcases hp : p.sweep with r | r
    · have mem' : p ∈ nearParts := by
        rcases List.mem_append.mp mem with h | h
        · exact h
        · have l := List.all_eq_true.mp far_loose p h
          unfold Part.loose at l; rw [hp] at l; cases l
      have sign : p.σ = 1 := of_decide_eq_true (List.all_eq_true.mp near_sign p mem')
      obtain ⟨small, t1, t2⟩ := patch_tol hp tol h35 θ12 s0 s1 tn.le
      refine ⟨_, ?_, t1, t2⟩
      rw [sign, ← cosh]
      refine cosh_close θp ?_ small tn.le
      have g27 : 27 ≤ p.g := by
        have pg' : p.g = r.g := by unfold Part.g; rw [hp]
        unfold tolerant at tol
        rw [hp] at tol
        simp only [Bool.and_eq_true, Nat.ble_eq] at tol
        rw [pg']; exact tol.1.2
      have : (2:ℝ)^27 ≤ 2^p.g := pow_le_pow_right₀ (by norm_num) g27
      have := mul_le_mul_of_nonneg_left this θp.le
      norm_num at *; linarith
    · have pg' : p.g = r.g := by unfold Part.g; rw [hp]
      unfold tolerant at tol
      rw [hp] at tol
      simp only [Bool.and_eq_true, Nat.ble_eq] at tol
      obtain ⟨loose, g26⟩ := tol
      have q : 1/4 ≤ θ := by
        by_contra m
        have : (2:ℝ)^p.g ≤ 2^26 := pow_le_pow_right₀ (by norm_num) (by omega)
        have := mul_lt_mul (not_le.mp m) this (by positivity) (by norm_num)
        norm_num at *; linarith
      have eE := (big (by linarith)).1
      have small := E1.1
      rw [eE] at tn small
      have n := abs_lt.mp tn
      refine ⟨_, spread_real (σ := 1) (by decide) (fam p mem) tn.le (small.trans (by norm_num at *; linarith)) hX,
        loose_tol ok loose (fam p mem) (by norm_num at *; linarith) θp.le θ90 tn th tl⟩

/-- Numbers below 1 are words below that of 1 or with a sign. -/
theorem below_one {x : W} (h : real x < 1) : x.toNat < 0x3f800000 ∨ 2^31 ≤ x.toNat := by
  by_contra m
  have b := (abs_between (x := x) (i := 0x3f800000) (by omega) le_rfl).1
  rw [show value F.n 0x3f800000 = 2^149 by decide +kernel, ← (Sqrt1pm1.real_code x).1 (by omega)] at b
  push_cast at b; norm_num at *; linarith

end AsIfReal.Acosh

set_option maxRecDepth 10000

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Acosh

/-- **`as_if_acoshf_cr` is correctly rounded** (to nearest, ties to even) on its domain, from 1 on. At 1 the result
is +0. -/
theorem acoshf_correct {x : BitVec 32} (fx : finite x) (dom : 1 ≤ real x) :
    (real x = 1 ∧ as_if_acoshf_cr x = 0#32) ∨ Nearest (Real.arcosh (real x)) (as_if_acoshf_cr x) := by
  have pos : x.toNat < 2^31 := by
    by_contra n
    have := (Sqrt1pm1.real_code x).2 (not_lt.mp n)
    linarith [abs_nonneg (real x)]
  have hi : x.toNat < 0x7f800000 := by
    unfold finite at fx; rw [F_sign, F_inf, Nat.mod_eq_of_lt pos] at fx; exact fx
  have lo : 0x3f800000 ≤ x.toNat := by
    by_contra n
    have x0 : 0 < real x := by linarith
    have b := (Hypot1.abs_between (x := x) (i := 0) (j := 0x3f7fffff) (by omega) (by omega)).2
    rw [show value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, abs_of_pos x0] at b
    have b := dom.trans b
    rw [Nat.cast_sub (by decide)] at b
    push_cast at b; norm_num at b
  rcases Nat.eq_or_lt_of_le lo with e | l
  · left
    have e : x = 0x3f800000#32 := BitVec.eq_of_toNat_eq e.symm
    rw [e]
    exact ⟨Hypot1.real_one.2, AsIf.Acosh.of_one⟩
  · exact .inr (above_one l hi)

/-- The remaining inputs: a number below 1 or -∞ gives the quiet NaN, +∞ gives itself, and a NaN gives a NaN. -/
theorem acoshf_special : (∀ x : BitVec 32, finite x → real x < 1 → as_if_acoshf_cr x = 0x7fc00000#32) ∧
    as_if_acoshf_cr 0xff800000#32 = 0x7fc00000#32 ∧ as_if_acoshf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_acoshf_cr x).toNat % 2^31 := by
  refine ⟨fun x fx h => ?_, AsIf.Acosh.of_outside (by decide) (by decide), AsIf.Acosh.of_inf, fun x h => ?_⟩
  · unfold finite at fx; rw [F_sign, F_inf] at fx
    exact AsIf.Acosh.of_outside (by omega) (below_one h)
  rw [AsIf.Acosh.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
