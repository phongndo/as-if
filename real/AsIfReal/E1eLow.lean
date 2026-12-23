import AsIfReal.E1Last
import AsIf.MathCore.E1eCover

/-!
`as_if_e1ef_cr` up to 5/4: the product of the series and `e^x`, and its tolerance for ranges of results.
-/

namespace AsIfReal.E1e
open AsIf AsIf.E1e AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign AsIfReal.E1 Real Set

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The series times `e^x`, scaled and rounded. -/
theorem low_near {x : W} {e T : ℕ} (fx : finite x) (x0 : 0 < real x) (he : e ≤ 7) (xe : real x ≤ 2^e)
    (hr : Ok (asif_e1_le_df x)) (hT : T ≤ 2^20) (g1 : 0.145 ≤ E1 (real x)) (g2 : E1 (real x) ≤ 102.8)
    (h : |dv (asif_e1_le_df x) - E1 (real x)| ≤ T/2^52*E1 (real x)) :
    ∃ V, Nearest V (AsIf.E1e.low x) ∧ |V - G (real x)| ≤ ((T + 384 + 80*2^e : ℕ) : ℝ)/2^52*G (real x) := by
  have form : AsIf.E1e.low x = asif_mc_scale_df_pow2 (asif_df_mul (asif_e1_le_df x) (asif_exp_df_scaled ⟨x, 0#32⟩).1)
    (asif_exp_df_scaled ⟨x, 0#32⟩).2 := rfl
  rw [form]
  generalize asif_e1_le_df x = r at *
  have size : (val x).natAbs ≤ 2^(149+e) := by
    have : |(val x : ℝ)| ≤ 2^(149+e) := by
      have r : (val x : ℝ) = real x*2^149 := by unfold real; field_simp
      rw [r, abs_mul, abs_of_pos x0, abs_of_pos (by positivity), pow_add, mul_comm ((2:ℝ)^149)]; gcongr
    rw [abs_int] at this
    exact_mod_cast this
  have C := AsIfReal.computed fx he size
  generalize asif_exp_df_scaled ⟨x, 0#32⟩ = c at *
  obtain ⟨w, k⟩ := c
  dsimp only at C ⊢
  obtain ⟨pw, k1, -, ew, w0, w1⟩ := C
  change |dv w - _| ≤ _ at ew
  have ow : Ok w := by
    refine ⟨pw.hi, pw.lo, ?_⟩
    rcases pw.gap with z | ⟨s, -, g1, g2⟩
    · unfold real; rw [z]; simp only [Int.cast_zero, zero_div, abs_zero]; positivity
    · exact natAbs_real (by omega)
  have g0 : 0 < E1 (real x) := by linarith
  have T0 : (0:ℝ) ≤ T/2^52 := by positivity
  have T1 : (T:ℝ)/2^52 ≤ 1/2^32 := by
    have : (T:ℝ) ≤ 2^20 := by exact_mod_cast hT
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (2:ℝ)^20*2^32 = 1*2^52 by norm_num]
  have ε1 := AsIfReal.tiny_error he
  have eE : G (real x) = E1 (real x)*exp (real x) := by unfold G; ring
  obtain ⟨W, hW⟩ : ∃ W, W = exp (real x)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  have back : W*(2:ℝ)^k.toInt = exp (real x) := by
    rw [hW, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  rw [← hW] at ew w0 w1
  have W0 : 0 < W := by linarith
  have ε0 : (0:ℝ) ≤ (17 + 5*2^e)/2^48 := by positivity
  -- Sizes of the factors.
  generalize E1 (real x) = g at *
  have r1 := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right T1 g0.le))
  have s1 := abs_le.mp (ew.trans (mul_le_mul_of_nonneg_right ε1 W0.le))
  have rpos : 0.144 ≤ dv r := by norm_num at r1 g1 ⊢; linarith
  have rtop : dv r ≤ 103 := by norm_num at r1 g2 ⊢; linarith
  have spos : 0.97 ≤ dv w := by norm_num at s1 w0 ⊢; linarith
  have stop : dv w ≤ 2.1 := by norm_num at s1 w1 ⊢; linarith
  obtain ⟨tr, tr', tr2⟩ := LambertW.top_of hr
  obtain ⟨tw, tw', tw2⟩ := LambertW.top_of ow
  have ar : |dv r| = dv r := abs_of_pos (by linarith)
  have aw : |dv w| = dv w := abs_of_pos (by linarith)
  have rl : 0.143 ≤ |real r.hi| := by rw [ar] at tr2; norm_num [-abs_nonneg] at tr2 rpos ⊢; linarith
  have ru : |real r.hi| ≤ 104 := by rw [ar] at tr; norm_num [-abs_nonneg] at tr rtop ⊢; linarith
  have wl : 0.96 ≤ |real w.hi| := by rw [aw] at tw2; norm_num [-abs_nonneg] at tw2 spos ⊢; linarith
  have wu : |real w.hi| ≤ 3 := by rw [aw] at tw; norm_num [-abs_nonneg] at tw stop ⊢; linarith
  have hi : |real r.hi*real w.hi| ≤ 312 := by
    rw [abs_mul]
    calc |real r.hi| * |real w.hi| ≤ 104*3 := by gcongr
      _ = 312 := by norm_num
  have low : 0.137 ≤ |real r.hi*real w.hi| := by
    rw [abs_mul]
    calc (0.137:ℝ) ≤ 0.143*0.96 := by norm_num
      _ ≤ _ := by gcongr
  have hi' : |real r.hi*real w.hi| ≤ 2^90 := hi.trans (by norm_num)
  have low' : 1/2^60 ≤ |real r.hi*real w.hi| := le_trans (by norm_num) low
  have MP := LambertW.mul_pair hr ow hi' low'
  have wide {s : DF} (o : Ok s) : |real s.lo| ≤ 1/2^24*(1+1/2^20)*|real s.hi| := o.small.trans (by gcongr; norm_num)
  obtain ⟨oP, eP⟩ := Hypot1.df_mul_real hr.hi hr.lo ow.hi ow.lo (wide hr) (wide ow) hi' low'
  have E := product_error g0 W0 T0 (T1.trans (by norm_num)) ε1 h ew tr tw eP
  generalize asif_df_mul r w = P at *
  have gW1 : 0.145*0.98 ≤ g*W := by gcongr
  have gW2 : g*W ≤ 102.8*2.02 := by gcongr
  have gW : 0 < g*W := mul_pos g0 W0
  have q1 : (T:ℝ)/2^52 + (17+5*2^e)/2^48 + 7/2^48 ≤ 1/2^30 := by
    linarith [show (1:ℝ)/2^32 + 1/2^38 + 7/2^48 ≤ 1/2^30 by norm_num]
  have E' := abs_le.mp (E.trans (mul_le_mul_of_nonneg_right q1 gW.le))
  have P0 : 0.14 ≤ dv P := by norm_num at E' gW1 ⊢; linarith
  have P1 : dv P ≤ 210 := by norm_num at E' gW2 ⊢; linarith
  obtain ⟨tP, tP', tP2⟩ := LambertW.top_of oP
  have aP : |dv P| = dv P := abs_of_pos (by linarith)
  rw [aP] at tP tP2
  have EP : Exp.Pair P.hi P.lo := Sigmoid1.to_pair MP (fun z => by rw [z] at tP2; norm_num at tP2 P0; linarith)
    (tP.trans (by norm_num at P1 ⊢; linarith))
  have S : ((val P.hi + val P.lo : ℤ) : ℝ) = dv P*2^149 := by unfold dv real; push_cast; field_simp
  have N := scaled_wide (k := k) EP
    (by
      have : ((2^100 : ℤ) : ℝ) ≤ ((val P.hi + val P.lo : ℤ) : ℝ) := by
        rw [S]
        calc ((2^100 : ℤ) : ℝ) ≤ 0.14*2^149 := by norm_num
          _ ≤ _ := by gcongr
      exact_mod_cast this)
    (by
      have : ((val P.hi + val P.lo : ℤ) : ℝ) ≤ ((2^160 : ℤ) : ℝ) := by
        rw [S]
        calc dv P*2^149 ≤ 210*2^149 := by gcongr
          _ ≤ _ := by norm_num
      exact_mod_cast this) (by omega) (by omega)
  refine ⟨_, N, ?_⟩
  change |dv P*2^k.toInt - _| ≤ _
  rw [eE, ← back, show dv P*2^k.toInt - g*(W*2^k.toInt) = (dv P - g*W)*2^k.toInt by ring, abs_mul, abs_of_pos K0]
  calc |dv P - g*W| * 2^k.toInt ≤ ((T:ℝ)/2^52 + (17+5*2^e)/2^48 + 7/2^48)*(g*W)*2^k.toInt := by gcongr
    _ = ((T + 384 + 80*2^e : ℕ) : ℝ)/2^52*(g*(W*2^k.toInt)) := by push_cast; ring

/-! ### Ranges of results -/

theorem exp_power {u : ℝ} (k : ℕ) (u0 : 0 ≤ u) (h : 2.7182818286 ≤ u^(2^k)) : exp (1/2^k) ≤ u := by
  have e : exp (1/2^k)^(2^k) = exp 1 := by rw [← exp_natCast_mul]; congr 1; push_cast; field_simp
  refine le_of_pow_le_pow_left₀ (n := 2^k) (by positivity) u0 ?_
  rw [e]
  exact exp_one_lt_d9.le.trans h

theorem exp_small {y : ℝ} (h : y < 1) : exp y ≤ 1/(1-y) := by
  have a := one_sub_le_exp_neg y
  rw [exp_neg] at a
  rw [one_div]
  exact (le_inv_comm₀ (by linarith) (exp_pos _)).mp a

theorem G_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : G y ≤ G x := by
  rcases eq_or_lt_of_le h with e | l
  · rw [e]
  · exact (anti_G (show x ∈ Ioi (0:ℝ) from hx) (show y ∈ Ioi (0:ℝ) from hx.trans l) l).le

/-- `E_1` at a power of 2, from below. -/
theorem low_power (k : ℕ) : -0.577217 + k*0.6931471803 + pt 17 (1/2^k) - 1/2^40 ≤ E1 (1/2^k) := by
  have p : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have le : (1:ℝ)/2^k ≤ 5/4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have s := abs_le.mp (E1.series_near (x := 1/2^k) (by positivity) le)
  have l : log (1/2^k) = -(k*log 2) := by rw [one_div, log_inv, log_pow]
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have b : k*0.6931471803 ≤ k*log 2 := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) k0
  have n : (1.1:ℝ)/2^50 ≤ 1/2^40 := by norm_num
  have c := c0_bounds
  rw [l] at s
  linarith [s.1, c.1]

/-- Where `G` is above its value at `2^-k`, the input is below `2^-k` and `E_1` is above its value there. -/
theorem from_power {x a u b : ℝ} (hx : 0 < x) (k : ℕ) (h : a*(1-1/2^20) ≤ G x) (hu : exp (1/2^k) ≤ u)
    (b0 : 0 ≤ -0.577215 + k*0.6931471809 + pt 17 (1/2^k) + 1/2^40)
    (n : (-0.577215 + k*0.6931471809 + pt 17 (1/2^k) + 1/2^40)*u < a*(1-1/2^20))
    (hb : b ≤ -0.577217 + k*0.6931471803 + pt 17 (1/2^k) - 1/2^40) : x ≤ 1/2^k ∧ b ≤ E1 x := by
  have le : x ≤ 1/2^k := by
    by_contra c
    have m := G_mono (by positivity) (not_le.mp c).le
    have t : G (1/2^k) ≤ (-0.577215 + k*0.6931471809 + pt 17 (1/2^k) + 1/2^40)*u := by
      unfold G
      rw [mul_comm]
      exact mul_le_mul (at_power k) hu (exp_pos _).le b0
    linarith
  exact ⟨le, hb.trans ((low_power k).trans (E1_mono hx le))⟩

theorem one_range {x e b s T : ℝ} {k : ℕ} (hx : 0 < x) (k1 : 1 ≤ k) (r : x ≤ 1/2^k ∧ b ≤ E1 x)
    (h : x ≤ 1/2 → e ≤ (13.4*|log x| + 5.3 + 65*x)/2^48) (s0 : 0 ≤ s) (hs : 13.04 + 65*(1/2^k) ≤ s*b)
    (hT : (13.4 + s)*16 ≤ T) : e ≤ T/2^52*E1 x := by
  obtain ⟨small, m⟩ := r
  have half : x ≤ 1/2 := small.trans (by
    have : (2:ℝ)^1 ≤ 2^k := pow_le_pow_right₀ (by norm_num) k1
    rw [pow_one] at this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have l := log_value hx (by linarith)
  have p : 0 < E1 x := pos hx
  have b := mul_le_mul_of_nonneg_left m s0
  have c := mul_le_mul_of_nonneg_right hT p.le
  refine (h half).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have m : (13.4*|log x| + 5.3 + 65*x)*16 ≤ T*E1 x := by linarith
  calc _ = (13.4*|log x| + 5.3 + 65*x)*16*2^48 := by ring
    _ ≤ _ := by gcongr

/-- **The tolerance for each range of results.** -/
theorem low_zone {x e : ℝ} (hx : 0 < x) (x1 : x ≤ 5/4) (h1 : e ≤ (22.5*|log x| + 15.6 + 65*x)/2^48)
    (h2 : x ≤ 1/2 → e ≤ (13.4*|log x| + 5.3 + 65*x)/2^48) {z : ℕ × ℕ} (hz : z ∈ AsIf.E1e.lowZones)
    (lo : (z.1:ℝ)/64*(1-1/2^20) ≤ G x) (E0 : 0.145 ≤ E1 x) :
    ∃ k T : ℕ, k ≤ 7 ∧ T ≤ 2^20 ∧ x ≤ 2^k ∧ e ≤ (T:ℝ)/2^52*E1 x ∧ T + 384 + 80*2^k ≤ z.2 := by
  have p : 0 < E1 x := pos hx
  have wrap {T n k : ℕ} (k1 : 1 ≤ k) {b s : ℝ} (r : x ≤ 1/2^k ∧ b ≤ E1 x) (s0 : 0 ≤ s) (hs : 13.04 + 65*(1/2^k) ≤ s*b)
      (hT : (13.4 + s)*16 ≤ (T:ℝ)) (T1 : T ≤ 2^20) (hn : T + 464 ≤ n) :
      ∃ k T : ℕ, k ≤ 7 ∧ T ≤ 2^20 ∧ x ≤ 2^k ∧ e ≤ (T:ℝ)/2^52*E1 x ∧ T + 384 + 80*2^k ≤ n := by
    refine ⟨0, T, by norm_num, T1, ?_, one_range hx k1 r h2 s0 hs hT, by omega⟩
    refine r.1.trans ?_
    rw [pow_zero, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  simp only [AsIf.E1e.lowZones, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at lo ⊢
  · refine ⟨1, 11680, by norm_num, by norm_num, by linarith, ?_, by norm_num⟩
    have := le_zone hx x1 h1 h2 (z := (9/64, 11680)) (by simp [zones]) (by push_cast; norm_num at E0 ⊢; linarith)
    push_cast at this ⊢; exact this
  · obtain ⟨c, m⟩ := from_power (u := 2.7182819) (b := 0.2193) hx 0 lo (exp_power 0 (by norm_num) (by norm_num))
      (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
    have c : x ≤ 1 := by simpa using c
    refine ⟨0, 7190, by norm_num, by norm_num, by simpa using c, h1.trans ?_, by norm_num⟩
    have l := log_value hx c
    have m' : 22.5*|log x| + 15.6 + 65*x ≤ 7190/16*E1 x := by norm_num at m l ⊢; linarith
    push_cast
    calc _ ≤ 7190/16*E1 x/2^48 := by gcongr
      _ = _ := by ring
  · exact wrap (T := 1520) (k := 1) (b := 0.5597) (s := 81.4) le_rfl (from_power (u := 1.64873) hx 1 lo
      (exp_power 1 (by norm_num) (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 665) (k := 2) (b := 1.0441) (s := 28.1) (by norm_num) (from_power (u := 1.28403) hx 2 lo
      (exp_power 2 (by norm_num) (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 425) (k := 3) (b := 1.6233) (s := 13.1) (by norm_num) (from_power (u := 1.13315) hx 3 lo
      (exp_power 3 (by norm_num) (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 337) (k := 4) (b := 2.2568) (s := 7.6) (by norm_num) (from_power (u := 1.0645) hx 4 lo
      (exp_power 4 (by norm_num) (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 298) (k := 5) (b := 2.919) (s := 5.2) (by norm_num) (from_power (u := 1.03175) hx 5 lo
      (exp_power 5 (by norm_num) (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 266) (k := 7) (b := 4.282) (s := 3.2) (by norm_num) (from_power (u := 128/127) hx 7 lo
      ((exp_small (by norm_num)).trans (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 248) (k := 10) (b := 6.355) (s := 2.07) (by norm_num) (from_power (u := 1024/1023) hx 10 lo
      ((exp_small (by norm_num)).trans (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 235) (k := 16) (b := 10.51) (s := 1.25) (by norm_num) (from_power (u := 65536/65535) hx 16 lo
      ((exp_small (by norm_num)).trans (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 228) (k := 24) (b := 16.05) (s := 0.82) (by norm_num) (from_power (u := 65536/65535) hx 24 lo
      ((exp_small (by norm_num)).trans (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wrap (T := 221) (k := 48) (b := 32.69) (s := 0.4) (by norm_num) (from_power (u := 65536/65535) hx 48 lo
      ((exp_small (by norm_num)).trans (by norm_num)) (by simp only [pt, tm]; norm_num) (by simp only [pt, tm]; norm_num)
      (by simp only [pt, tm]; norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AsIfReal.E1e
