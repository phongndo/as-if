import AsIfReal.E1Gt
import AsIfReal.Exp
import AsIfReal.Sigmoid1

/-!
`as_if_e1f_cr` above 5/4: the product of the continued fraction and `e^-x`, and the rounding of the scaled product.
-/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The exponent field of a normalized pair. -/
theorem field_wide {h l : W} (p : Exp.Pair h l) (lo : 2^100 ≤ val h + val l) (hi : val h + val l ≤ 2^160) :
    h.toNat < 2^31 ∧ 50 ≤ h.toNat % 2^31 / 2^23 ∧ h.toNat % 2^31 / 2^23 ≤ 253 := by
  have code : h.toNat = round F 1 (val h + val l).natAbs := by
    have := congrArg BitVec.toNat p.sum
    rw [show fadd h l = add h l from rfl, add_val p.hi p.lo, stored] at this
    rw [← this]
    have ng (z : Bool) : Fused.negative (val h + val l) z = false := by
      simp only [Fused.negative, decide_eq_false (show ¬(val h + val l < 0) by omega),
        decide_eq_false (show ¬(val h + val l = 0) by omega), Bool.false_or, Bool.false_and]
    simp only [ng, Format.pack, Bool.false_eq_true, ↓reduceIte]
  have := round_between (T := (val h + val l).natAbs) (b := 78*2^23) (c := 138*2^23)
    (by rw [value_fields (by decide)]; simp; omega) (by rw [value_fields (by decide)]; simp; omega)
    (by decide)
  rw [← code] at this
  omega

/-- The last step rounds `(h + l)*2^k`, also for small pairs. -/
theorem scaled_wide {h l k : W} (p : Exp.Pair h l) (lo : 2^100 ≤ val h + val l)
    (hi : val h + val l ≤ 2^160) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    Nearest (realPair ⟨h, l⟩*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 ⟨h, l⟩ k) := by
  obtain ⟨f0, f1, f2⟩ := field_wide p lo hi
  have y := scale_spec (p := k.toInt.toNat) (q := (-k.toInt).toNat) p.hi p.lo p.sum f1 f2 (by omega) k1 k2
  rw [Nat.div_eq_of_lt f0, Nat.zero_mul, Nat.zero_add] at y
  have N : (((val h + val l).natAbs : ℕ) : ℝ) = val h + val l := by
    have : (((val h + val l).natAbs : ℕ) : ℤ) = val h + val l := by omega
    have := congrArg (Int.cast (R := ℝ)) this
    rw [Int.cast_natCast, Int.cast_add] at this
    exact this
  have e : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  refine ⟨?_, fun i hi => ?_⟩
  · rw [y, ← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1
  · rw [round_cut (g := 0) y hi, e]
    generalize k.toInt.toNat = p
    generalize (-k.toInt).toNat = q
    have S : (0:ℝ) < 2^200*2^q := by positivity
    have a : cut i = ((mid i*2^(q+50+8*0) : ℕ) : ℝ)/(2^200*2^q) := by
      unfold cut; push_cast
      rw [show q+50+8*0 = q+50 by omega, pow_add, show (2:ℝ)^200 = 2^150*2^50 by norm_num]
      field_simp
    have b : realPair ⟨h, l⟩*(2^p/2^q) = (((val h + val l).natAbs*2^(51+8*0)*2^p : ℕ) : ℝ)/(2^200*2^q) := by
      rw [Nat.cast_mul, Nat.cast_mul, N]
      unfold realPair real; push_cast
      rw [show (2:ℝ)^200 = 2^149*2251799813685248 by norm_num]
      field_simp
    rw [a, b, div_lt_div_iff_of_pos_right S, div_left_inj₀ S.ne', Nat.cast_lt, Nat.cast_inj]

/-- The errors of the factors and of the product. -/
theorem product_error {g W r w P R S ε T : ℝ} (g0 : 0 < g) (W0 : 0 < W) (T0 : 0 ≤ T) (T1 : T ≤ 1/2^30)
    (ε1 : ε ≤ 1/2^38) (hr : |r - g| ≤ T*g) (hw : |w - W| ≤ ε*W) (hR : |R| ≤ (1+1/2^23)*|r|) (hS : |S| ≤ (1+1/2^23)*|w|)
    (hP : |P - r*w| ≤ (6/2^48 + 1/2^64)*|R*S|) : |P - g*W| ≤ (T + ε + 7/2^48)*(g*W) := by
  have gW : 0 < g*W := mul_pos g0 W0
  have r1 := abs_le.mp (hr.trans (mul_le_mul_of_nonneg_right T1 g0.le))
  have w1 := abs_le.mp (hw.trans (mul_le_mul_of_nonneg_right ε1 W0.le))
  have r2 : |r| ≤ (1+1/2^30)*g := by rw [abs_le]; constructor <;> linarith [r1.1, r1.2]
  have w2 : |w| ≤ (1+1/2^38)*W := by rw [abs_le]; constructor <;> linarith [w1.1, w1.2]
  have a : |R*S| ≤ (1+1/2^20)*(g*W) := by
    rw [abs_mul]
    calc |R| * |S| ≤ ((1+1/2^23)*((1+1/2^30)*g))*((1+1/2^23)*((1+1/2^38)*W)) := by gcongr <;> (first | exact hR.trans (by gcongr) | exact hS.trans (by gcongr))
      _ = (1+1/2^23)*(1+1/2^30)*((1+1/2^23)*(1+1/2^38))*(g*W) := by ring
      _ ≤ _ := by gcongr; norm_num
  have b : |(r - g)*w| ≤ T*(1+1/2^38)*(g*W) := by
    rw [abs_mul]
    calc |r-g| * |w| ≤ (T*g)*((1+1/2^38)*W) := by gcongr
      _ = _ := by ring
  have c : |g*(w - W)| ≤ ε*(g*W) := by
    rw [abs_mul, abs_of_pos g0]
    calc g*|w - W| ≤ g*(ε*W) := by gcongr
      _ = _ := by ring
  have t := (abs_add_le (P - r*w) ((r-g)*w + g*(w-W))).trans (add_le_add hP (abs_add_le _ _))
  rw [show P - r*w + ((r-g)*w + g*(w-W)) = P - g*W by ring] at t
  have d : T*(1+1/2^38)*(g*W) ≤ T*(g*W) + 1/2^68*(g*W) := by
    calc T*(1+1/2^38)*(g*W) = T*(g*W) + T*(1/2^38*(g*W)) := by ring
      _ ≤ T*(g*W) + 1/2^30*(1/2^38*(g*W)) := by gcongr
      _ = _ := by ring
  have e : (6/2^48 + 1/2^64)*|R*S| ≤ (6/2^48 + 1/2^64)*((1+1/2^20)*(g*W)) := by gcongr
  calc _ ≤ (6/2^48 + 1/2^64)*((1+1/2^20)*(g*W)) + ((T*(g*W) + 1/2^68*(g*W)) + ε*(g*W)) := by linarith
    _ = ((6/2^48 + 1/2^64)*(1+1/2^20) + 1/2^68 + T + ε)*(g*W) := by ring
    _ ≤ _ := by gcongr ?_*(g*W); norm_num; linarith

/-- The fraction times `e^-x`, scaled and rounded. -/
theorem big_near {x : W} {e T : ℕ} (fx : finite x) (x1 : 5/4 ≤ real x) (he : e ≤ 7) (xe : real x ≤ 2^e) {r : DF}
    (hr : Ok r) (hT : T ≤ 2^20) (h : |dv r - G (real x)| ≤ T/2^52*G (real x)) :
    ∃ V, Nearest V (asif_mc_scale_df_pow2 (asif_df_mul r (asif_exp_df_scaled ⟨fneg x, 0#32⟩).1)
        (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2) ∧
      |V - E1 (real x)| ≤ ((T + 384 + 80*2^e : ℕ) : ℝ)/2^52*E1 (real x) := by
  have fn : finite (fneg x) := finite_neg fx
  have x0 : 0 < real x := by linarith
  have size : (val (fneg x)).natAbs ≤ 2^(149+e) := by
    rw [show val (fneg x) = -val x from neg_val x, Int.natAbs_neg]
    have : |(val x : ℝ)| ≤ 2^(149+e) := by
      have r : (val x : ℝ) = real x*2^149 := by unfold real; field_simp
      rw [r, abs_mul, abs_of_pos x0, abs_of_pos (by positivity), pow_add, mul_comm ((2:ℝ)^149)]; gcongr
    rw [abs_int] at this
    exact_mod_cast this
  have C := computed fn he size
  rw [real_neg] at C
  generalize asif_exp_df_scaled ⟨fneg x, 0#32⟩ = c at *
  obtain ⟨w, k⟩ := c
  dsimp only at C ⊢
  obtain ⟨pw, k1, -, ew, w0, w1⟩ := C
  change |dv w - _| ≤ _ at ew
  have ow : Ok w := by
    refine ⟨pw.hi, pw.lo, ?_⟩
    rcases pw.gap with z | ⟨s, -, g1, g2⟩
    · unfold real; rw [z]; simp only [Int.cast_zero, zero_div, abs_zero]; positivity
    · exact natAbs_real (by omega)
  have g0 := G_pos x0
  have gl := G_lower x0
  have gu := G_upper x0
  have x7 : real x ≤ 128 := xe.trans ((pow_le_pow_right₀ (by norm_num) he).trans (by norm_num))
  have g1 : 1/129 ≤ G (real x) := le_trans (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith) gl
  have g2 : G (real x) ≤ 4/5 := gu.trans (by rw [div_le_div_iff₀ x0 (by norm_num)]; linarith)
  have T0 : (0:ℝ) ≤ T/2^52 := by positivity
  have T1 : (T:ℝ)/2^52 ≤ 1/2^32 := by
    have : (T:ℝ) ≤ 2^20 := by exact_mod_cast hT
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (T:ℝ)*2^32 ≤ 2^20*2^32 := by gcongr
      _ = 1*2^52 := by norm_num
  have ε1 := tiny_error he
  have eE : E1 (real x) = G (real x)*exp (-real x) := G_eq _
  obtain ⟨W, hW⟩ : ∃ W, W = exp (-real x)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  have back : W*(2:ℝ)^k.toInt = exp (-real x) := by
    rw [hW, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  rw [← hW] at ew w0 w1
  have W0 : 0 < W := by linarith
  -- Sizes of the factors.
  generalize G (real x) = g at *
  have r1 := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right T1 g0.le))
  have s1 := abs_le.mp (ew.trans (mul_le_mul_of_nonneg_right ε1 W0.le))
  have rpos : 1/130 ≤ dv r := by norm_num at r1 g1 ⊢; linarith
  have rtop : dv r ≤ 1 := by norm_num at r1 g2 ⊢; linarith
  have spos : 0.97 ≤ dv w := by norm_num at s1 w0 ⊢; linarith
  have stop : dv w ≤ 2.1 := by norm_num at s1 w1 ⊢; linarith
  obtain ⟨tr, tr', tr2⟩ := LambertW.top_of hr
  obtain ⟨tw, tw', tw2⟩ := LambertW.top_of ow
  have ar : |dv r| = dv r := abs_of_pos (by linarith)
  have aw : |dv w| = dv w := abs_of_pos (by linarith)
  have rl : 1/131 ≤ |real r.hi| := by rw [ar] at tr2; norm_num [-abs_nonneg] at tr2 rpos ⊢; linarith
  have ru : |real r.hi| ≤ 2 := by rw [ar] at tr; norm_num [-abs_nonneg] at tr ⊢; linarith
  have wl : 0.96 ≤ |real w.hi| := by rw [aw] at tw2; norm_num [-abs_nonneg] at tw2 spos ⊢; linarith
  have wu : |real w.hi| ≤ 3 := by rw [aw] at tw; norm_num [-abs_nonneg] at tw stop ⊢; linarith
  have hi : |real r.hi*real w.hi| ≤ 6 := by
    rw [abs_mul]
    calc |real r.hi| * |real w.hi| ≤ 2*3 := by gcongr
      _ = 6 := by norm_num
  have low : 1/137 ≤ |real r.hi*real w.hi| := by
    rw [abs_mul]
    calc (1:ℝ)/137 ≤ 1/131*0.96 := by norm_num
      _ ≤ _ := by gcongr
  have hi' : |real r.hi*real w.hi| ≤ 2^90 := hi.trans (by norm_num)
  have low' : 1/2^60 ≤ |real r.hi*real w.hi| := le_trans (by norm_num) low
  have MP := LambertW.mul_pair hr ow hi' low'
  have wide {s : DF} (o : Ok s) : |real s.lo| ≤ 1/2^24*(1+1/2^20)*|real s.hi| := o.small.trans (by gcongr; norm_num)
  obtain ⟨oP, eP⟩ := Hypot1.df_mul_real hr.hi hr.lo ow.hi ow.lo (wide hr) (wide ow) hi' low'
  have E := product_error g0 W0 T0 (T1.trans (by norm_num)) ε1 h ew tr tw eP
  generalize asif_df_mul r w = P at *
  -- The product is between 1/200 and 3.
  have gW1 : 1/129*0.98 ≤ g*W := by gcongr
  have gW2 : g*W ≤ 4/5*2.02 := by gcongr
  have gW : 0 < g*W := mul_pos g0 W0
  have q1 : (T:ℝ)/2^52 + (17+5*2^e)/2^48 + 7/2^48 ≤ 1/2^30 := by norm_num at T1 ε1 ⊢; linarith
  have E' := abs_le.mp (E.trans (mul_le_mul_of_nonneg_right q1 gW.le))
  have P0 : 1/200 ≤ dv P := by norm_num at E' gW1 ⊢; linarith
  have P1 : dv P ≤ 3 := by norm_num at E' gW2 ⊢; linarith
  obtain ⟨tP, tP', tP2⟩ := LambertW.top_of oP
  have aP : |dv P| = dv P := abs_of_pos (by linarith)
  rw [aP] at tP tP2
  have EP : Exp.Pair P.hi P.lo := Sigmoid1.to_pair MP (fun z => by rw [z] at tP2; norm_num at tP2; linarith) (tP.trans (by norm_num; linarith))
  have S : ((val P.hi + val P.lo : ℤ) : ℝ) = dv P*2^149 := by
    unfold dv real; push_cast; field_simp
  have N := scaled_wide (k := k) EP
    (by
      have : ((2^100 : ℤ) : ℝ) ≤ ((val P.hi + val P.lo : ℤ) : ℝ) := by
        rw [S]
        calc ((2^100 : ℤ) : ℝ) ≤ 1/200*2^149 := by norm_num
          _ ≤ _ := by gcongr
      exact_mod_cast this)
    (by
      have : ((val P.hi + val P.lo : ℤ) : ℝ) ≤ ((2^160 : ℤ) : ℝ) := by
        rw [S]
        calc dv P*2^149 ≤ 3*2^149 := by gcongr
          _ ≤ _ := by norm_num
      exact_mod_cast this) (by omega) (by omega)
  refine ⟨_, N, ?_⟩
  change |dv P*2^k.toInt - _| ≤ _
  rw [eE, ← back, show dv P*2^k.toInt - g*(W*2^k.toInt) = (dv P - g*W)*2^k.toInt by ring, abs_mul, abs_of_pos K0]
  calc |dv P - g*W| * 2^k.toInt ≤ ((T:ℝ)/2^52 + (17+5*2^e)/2^48 + 7/2^48)*(g*W)*2^k.toInt := by gcongr
    _ = ((T + 384 + 80*2^e : ℕ) : ℝ)/2^52*(g*(W*2^k.toInt)) := by push_cast; ring

end AsIfReal.E1
