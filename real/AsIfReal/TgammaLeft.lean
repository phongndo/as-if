import AsIfReal.TgammaPlus
import AsIfReal.TgammaSine
import AsIf.MathCore.TgammaMain

/-!
The reflection for `x <= -1/2`: the reduction, the sign, the products, the quotient and the last scaling.
-/

namespace AsIfReal.Tgamma
open Real
open AsIf AsIf.Tgamma AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Alg Softsign AsIfReal.Erf
open AsIfReal.Softplus (Rel rel_word)
open AsIfReal.Sigmoid1 (one_word zero_word)

set_option maxRecDepth 10000
set_option exponentiation.threshold 500

/-! ### Words -/

/-- A pair that is the rounding of its value is normalized, also below zero. -/
theorem own_pair {x : ℤ} {r : DF} (p : Pair x r) (x0 : x ≠ 0) : Exp.Pair r.hi r.lo := by
  refine ⟨p.hi, p.lo, ?_⟩
  have c := (LogTools.sum_code p.hi p.lo (by rw [p.sum]; exact x0)).1
  rw [p.sum] at c
  have m := p.near.mag
  have s := val_signed r.hi
  have h0 : val r.hi ≠ 0 := by have := p.small; have := p.sum; omega
  have b := r.hi.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rw [c]
  by_cases n : x < 0
  · have := p.near.neg n.le
    have g : 2^31 ≤ r.hi.toNat := by by_contra h; rw [ite_eq_right h] at s; omega
    rw [ite_eq_left g] at s
    rw [ite_eq_left n, Atanpi.value_inj (i := Grid.round F 1 x.natAbs) (j := r.hi.toNat % 2^31) (by rw [m, s]; omega)]
    omega
  · have := p.near.pos (by omega)
    have g : ¬ 2^31 ≤ r.hi.toNat := by intro h; rw [ite_eq_left h] at s; omega
    rw [ite_eq_right g] at s
    rw [ite_eq_right n, Atanpi.value_inj (i := Grid.round F 1 x.natAbs) (j := r.hi.toNat % 2^31) (by rw [m, s]; omega)]
    omega

theorem neg_floors : ((List.range 64).all fun j => [false, true].all fun s =>
    decide (finite (ofInteger (-(j:Int)) s)) && decide (val (ofInteger (-(j:Int)) s) = -(j:Int)*2^149) &&
      decide (((toInt (ofInteger (-(j:Int)) s) &&& 1#32) != 0) = (j % 2 == 1))) = true := by decide +kernel

/-- `floorf` of a word in `[-j, -j+1)`. -/
theorem floor_neg {w : W} (f : finite w) {j : ℕ} (hj : j < 64) (lo : -(j:ℤ)*2^149 ≤ val w) (hi : val w < (-(j:ℤ)+1)*2^149) :
    finite (floorf w) ∧ val (floorf w) = -(j:Int)*2^149 ∧ ((toInt (floorf w) &&& 1#32) != 0) = (j % 2 == 1) := by
  have e : val w / 2^149 = -(j:Int) := by
    rw [Int.ediv_eq_iff_of_pos (by norm_num)]; constructor <;> linarith
  have s : floorf w = ofInteger (-(j:Int)) (decide (F.sign ≤ w.toNat)) := by
    unfold floorf integral
    rw [ite_eq_left (show w.toNat % F.sign < F.inf from f)]
    dsimp only
    rw [e]
  rw [s]
  have := List.all_eq_true.mp (List.all_eq_true.mp neg_floors j (List.mem_range.mpr hj)) (decide (F.sign ≤ w.toNat)) (by
    cases decide (F.sign ≤ w.toNat) <;> simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- `x + 1/2`, its floor `-k` and `x + k`, for a number `x` within 1/2 of `-k`. -/
theorem reduced {x : W} (fx : finite x) {k : ℕ} (k42 : k ≤ 42) {m : ℤ} (vx : val x = -(k:ℤ)*2^149 + m) (hm : -2^148 ≤ m ∧ m < 2^148) (top : val x ≤ -2^148) :
    finite (fsub x (floorf (fadd x 0x3f000000#32))) ∧ val (fsub x (floorf (fadd x 0x3f000000#32))) = m ∧
      ((toInt (floorf (fadd x 0x3f000000#32)) &&& 1#32) != 0) = (k % 2 == 1) := by
  have h : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 := ⟨by unfold finite; decide, by decide +kernel⟩
  have k42' : (k:ℤ) ≤ 42 := by exact_mod_cast k42
  have f1 := fits_step fx (c := 2^148) (j := 148) (by norm_num) dvd_rfl (by norm_num at *; omega) (by norm_num at *; omega)
  obtain ⟨a1, a2⟩ := fadd_exact fx h.1 (by rw [h.2]; exact f1)
  rw [h.2] at a2
  obtain ⟨b1, b2, b3⟩ := floor_neg a1 (j := k) (by omega) (by rw [a2, vx]; norm_num at *; omega) (by rw [a2, vx]; norm_num at *; omega)
  have f2 := fits_step fx (c := (k:ℤ)*2^149) (j := 149) (by norm_num) (Dvd.intro_left _ rfl) (by rw [vx]; norm_num at *; omega) (by rw [vx]; norm_num at *; omega)
  have e : val x + (k:ℤ)*2^149 = val x - val (floorf (fadd x 0x3f000000#32)) := by rw [b2]; ring
  obtain ⟨c1, c2⟩ := fsub_exact fx b1 (by rw [← e]; exact f2)
  exact ⟨c1, by rw [c2, ← e, vx]; ring, b3⟩

/-- `1 - x` as a pair, unless it rounds to the next integer. -/
theorem minus_whole {x : W} (fx : finite x) {n : ℕ} (n1 : 1 ≤ n) (n43 : n < 44) (lo : (n:ℤ)*2^149 ≤ 2^149 - val x) {a : ℤ} (fa : Fits F a)
    (ha : 2^149 - val x ≤ a) (at1 : a < ((n:ℤ)+1)*2^149) :
    Whole (asif_df_2sum 0x3f800000#32 (fneg x)) n ∧ dv (asif_df_2sum 0x3f800000#32 (fneg x)) = 1 - real x := by
  have T : (0:ℝ) < 2^149 := by positivity
  have n43' : (n:ℤ) ≤ 43 := by exact_mod_cast (by omega : n ≤ 43)
  have n1' : (1:ℤ) ≤ n := by exact_mod_cast n1
  have one : val 0x3f800000#32 = 2^149 := by decide +kernel
  have nx : val (fneg x) = -val x := neg_val _
  have rx : |real x| ≤ 2^10 := by
    unfold real
    rw [abs_div, abs_of_pos T, div_le_iff₀ T]
    have : |val x| ≤ 2^159 := by rw [abs_le]; norm_num at *; constructor <;> omega
    have : ((|val x| : ℤ) : ℝ) ≤ ((2^159 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this
    refine this.trans (le_of_eq ?_); norm_num
  have p := two_pair (a := 0x3f800000#32) (b := fneg x) one_word.1 (finite_neg fx) (by
    rw [one_word.2, show real (fneg x) = -real x by unfold real; rw [nx]; push_cast; ring, abs_neg]; norm_num at *; linarith)
  rw [one, nx, ← sub_eq_add_neg] at p
  obtain ⟨o, e⟩ := ok_of_pair p
  have e : dv (asif_df_2sum 0x3f800000#32 (fneg x)) = 1 - real x := by
    rw [e]; unfold real; rw [Int.cast_sub, sub_div]; congr 1; push_cast; norm_num
  have b1 := p.near.best (fits_of n 149 (by rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl) (by omega) (by norm_num) : Fits F ((n:ℤ)*2^149))
  have b2 := p.near.best fa
  have up : (n:ℤ)*2^149 ≤ val (asif_df_2sum 0x3f800000#32 (fneg x)).hi := by omega
  have dn : val (asif_df_2sum 0x3f800000#32 (fneg x)).hi < ((n:ℤ)+1)*2^149 := by omega
  have up' : (n:ℝ)*2^149 ≤ val (asif_df_2sum 0x3f800000#32 (fneg x)).hi := by exact_mod_cast up
  have dn' : (val (asif_df_2sum 0x3f800000#32 (fneg x)).hi : ℝ) < ((n:ℝ)+1)*2^149 := by exact_mod_cast dn
  have lo' : (n:ℝ)*2^149 ≤ 2^149 - val x := by exact_mod_cast lo
  have hi' : 2^149 - (val x : ℝ) ≤ ((n:ℝ)+1)*2^149 := by exact_mod_cast ha.trans at1.le
  refine ⟨⟨o, ?_, ?_, fun j j1 jn => ?_, ?_, ?_⟩, e⟩
  · unfold real; rwa [le_div_iff₀ T]
  · unfold real; rwa [div_lt_iff₀ T]
  · rw [p.sum]
    have j1' : (1:ℤ) ≤ j := by exact_mod_cast j1
    have jn' : (j:ℤ) ≤ n := by exact_mod_cast jn
    have f := fits_step fx (c := ((j:ℤ)-1)*2^149) (j := 149) (by norm_num) (Dvd.intro_left _ rfl) (by norm_num at *; omega) (by norm_num at *; omega)
    obtain ⟨i, i1, i2⟩ := f
    refine ⟨i, i1, i2.trans ?_⟩
    rw [← Int.natAbs_neg]; congr 1; ring
  · rw [e]; unfold real
    rw [← div_self T.ne', ← sub_div, le_div_iff₀ T]; exact lo'
  · rw [e]; unfold real
    rw [show (n:ℝ)+1 = ((n:ℝ)+1)*2^149/2^149 by field_simp, show (1:ℝ) - val x/2^149 = (2^149 - val x)/2^149 by rw [sub_div, div_self T.ne']]
    exact div_le_div_of_nonneg_right hi' T.le

/-! ### The branch -/

/-- The error of `asif_tgamma_pos_df` for `1 - x` in `[n, n+1]`. -/
noncomputable def leftError : ℕ → ℝ
  | 0 => 0
  | 1 => 20.98
  | n+2 => 10.9 + 2.002*n

theorem leftError_bound {n : ℕ} (h : n ≤ 42) : 0 ≤ leftError n ∧ leftError n ≤ 100 := by
  match n with
  | 0 => simp [leftError]
  | 1 => norm_num [leftError]
  | n+2 =>
    have : (n:ℝ) ≤ 40 := by exact_mod_cast (by omega : n ≤ 40)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg _
    simp only [leftError]
    constructor <;> linarith

/-- **The computed value before the last rounding.** -/
theorem minus_near {x : W} (fx : finite x) {k : ℕ} (k42 : k ≤ 42) {m : ℤ} (vx : val x = -(k:ℤ)*2^149 + m) (m0 : 2^125 ≤ |m|) (hm : |m| < 2^148)
    (top : val x ≤ -2^148) {n : ℕ} (n1 : 1 ≤ n) (n42 : n ≤ 42) (lo : (n:ℤ)*2^149 ≤ 2^149 - val x) {a : ℤ} (fa : Fits F a)
    (ha : 2^149 - val x ≤ a) (at1 : a < ((n:ℤ)+1)*2^149) {E : ℝ} (E1 : E ≤ 300)
    (turn : ∀ r, finite r → real r = m/2^149 → Rel (asif_tgamma_sinpi_half_df r) (Real.sin (π*real r)) E) :
    ∃ U, Rounds U (minus x) ∧ |U - Gamma (real x)| ≤ (E + leftError n + 13.412)/2^48*|Gamma (real x)| := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨r1, r2, r3⟩ := reduced fx k42 vx ⟨(abs_lt.mp hm).1.le, (abs_lt.mp hm).2⟩ top
  obtain ⟨w, e⟩ := minus_whole fx n1 (by omega) lo fa ha at1
  have C : Computes (asif_df_2sum 0x3f800000#32 (fneg x)) (leftError n) := by
    match n with
    | 0 => omega
    | 1 => exact (pos_one w).1
    | n+2 =>
      obtain ⟨m, m3, a, b, c, d, e⟩ := pos_high w (by omega) n42
      refine ⟨m, m3, a, b.mono (le_of_eq ?_), c, by linarith, e⟩
      simp only [leftError]; push_cast; ring
  obtain ⟨L0, L1⟩ := leftError_bound n42
  obtain ⟨M, M3, c1, c2, -, c4, c5⟩ := C
  rw [e] at c2 c4 c5
  unfold minus
  dsimp only
  generalize fsub x (floorf (fadd x 0x3f000000#32)) = r at *
  have rr : real r = m/2^149 := by unfold real; rw [r2]
  have S := turn r r1 rr
  rw [r3, c1]
  -- the sine of `π*x`
  have rx : π*real x = π*real r - k*π := by rw [rr]; unfold real; rw [vx]; push_cast; field_simp; ring
  have sx : Real.sin (π*real x) = (-1)^k*Real.sin (π*real r) := by rw [rx, Real.sin_sub_nat_mul_pi]
  have S' : Rel (cond (k % 2 == 1) ⟨fneg (asif_tgamma_sinpi_half_df r).hi, fneg (asif_tgamma_sinpi_half_df r).lo⟩ (asif_tgamma_sinpi_half_df r))
      (Real.sin (π*real x)) E := by
    rw [sx]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h, (Nat.even_iff.mpr h).neg_one_pow, one_mul]; exact S
    · rw [h, (Nat.odd_iff.mpr h).neg_one_pow, neg_one_mul]; exact Rel.neg S
  generalize cond (k % 2 == 1) _ (asif_tgamma_sinpi_half_df r) = s at S' ⊢
  -- the size of the sine
  have ar : |real r| = (|m| : ℤ)/2^149 := by rw [rr, abs_div, abs_of_pos T]; push_cast; rfl
  have r24 : 1/2^24 ≤ |real r| := by
    rw [ar, le_div_iff₀ T]
    have : ((2^125 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast m0
    refine le_trans (le_of_eq ?_) this; push_cast; norm_num
  have r2' : |real r| ≤ 1/2 := by
    rw [ar, div_le_iff₀ T]
    have : ((|m| : ℤ) : ℝ) ≤ ((2^148 : ℤ) : ℝ) := by exact_mod_cast hm.le
    refine this.trans (le_of_eq ?_); push_cast; norm_num
  have s0 : 2/2^24 ≤ |Real.sin (π*real x)| := by
    rw [sx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have b := Real.mul_abs_le_abs_sin (x := π*real r) (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at b
    refine le_trans ?_ b
    calc (2/2^24 : ℝ) = 2*(1/2^24) := by ring
      _ ≤ _ := by gcongr
  have s1 := Real.abs_sin_le_one (π*real x)
  -- the product and the quotient
  have product := Real.Gamma_mul_Gamma_one_sub (real x)
  set S := Real.sin (π*real x) with hS
  set G := Gamma (1 - real x)/2^(64*M) with hG
  have G0 : 0 < G := lt_of_lt_of_le (by norm_num) c4
  have p1 : 1/2^24 ≤ |S*G| := by
    rw [abs_mul, abs_of_pos G0]
    calc (1/2^24 : ℝ) = 2/2^24*(1/2) := by ring
      _ ≤ _ := mul_le_mul s0 c4 (by norm_num) (abs_nonneg _)
  have p2 : |S*G| ≤ 2^65 := by
    rw [abs_mul, abs_of_pos G0]
    calc |S| * G ≤ 1*(2^64*(1+1/2^20)) := mul_le_mul s1 c5 G0.le zero_le_one
      _ ≤ _ := by norm_num
  have P := S'.mul c2 (by linarith [show (300:ℝ) ≤ 2^24 by norm_num]) (by linarith [show (300:ℝ) ≤ 2^24 by norm_num])
    ((mul_le_mul E1 L1 L0 (by norm_num)).trans (by norm_num)) (le_trans (by norm_num) p1) (p2.trans (by norm_num)) (τ := E + leftError n + 6.002) le_rfl
  have pa : |π| = π := abs_of_pos Real.pi_pos
  obtain ⟨Q, X, PX⟩ := quot_rel pi_rel P (by norm_num) (by linarith [show (500:ℝ) ≤ 2^12 by norm_num]) (le_trans (by norm_num) p1) (p2.trans (by norm_num))
    (by rw [pa]; linarith [Real.pi_gt_three]) (by rw [pa]; linarith [Real.pi_lt_four, show (4:ℝ) ≤ 2^49 by norm_num]) (τ := E + leftError n + 13.412) (by linarith)
  generalize asif_df_div _ _ = R at Q PX ⊢
  have SG0 : S*G ≠ 0 := by intro h; rw [h, abs_zero] at p1; norm_num at p1
  have S0 : S ≠ 0 := left_ne_zero_of_mul SG0
  have value : π/(S*G)*(1/2^(64*M)) = Gamma (real x) := by
    have g1 : Gamma (1 - real x) = G*2^(64*M) := by rw [hG]; field_simp
    rw [g1] at product
    rw [show π/(S*G) = π/S/G by rw [div_div], ← product]; field_simp
  -- the size of the quotient
  have q1 : 1/2^64 ≤ |π/(S*G)| := by
    rw [abs_div, pa, le_div_iff₀ (lt_of_lt_of_le (by positivity) p1)]
    calc 1/2^64*|S*G| ≤ 1/2^64*2^65 := by gcongr
      _ ≤ _ := by linarith [Real.pi_gt_three, show (1/2^64*2^65 : ℝ) = 2 by norm_num]
  have q2 : |π/(S*G)| ≤ 2^26 := by
    rw [abs_div, pa, div_le_iff₀ (lt_of_lt_of_le (by positivity) p1)]
    calc π ≤ 4 := Real.pi_lt_four.le
      _ = 2^26*(1/2^24) := by norm_num
      _ ≤ _ := by gcongr
  have small : (E + leftError n + 13.412)/2^48 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  have d := Q.err
  have d' : |dv R - π/(S*G)| ≤ 1/2*|π/(S*G)| := d.trans (mul_le_mul_of_nonneg_right small (abs_nonneg _))
  have b1 := abs_sub_abs_le_abs_sub (π/(S*G)) (dv R)
  rw [abs_sub_comm] at b1
  have b2 := abs_sub_abs_le_abs_sub (dv R) (π/(S*G))
  have lo1 : 1/2^65 ≤ |dv R| := by rw [show (1/2^65 : ℝ) = 1/2*(1/2^64) by norm_num]; linarith
  have X0 : X ≠ 0 := by
    intro h
    have := (ok_of_pair PX).2
    rw [this, h] at lo1; norm_num at lo1
  have R' := scaled_rounds (own_pair PX X0) (k := -BitVec.ofNat 32 (64*M)) (p := 0) (q := 64*M) (le_trans (by norm_num) lo1)
    (by linarith [show (3/2*2^26 : ℝ) ≤ 2^81 by norm_num]) (by rw [(shift_words M (by omega)).2]; push_cast; ring) (by norm_num) (by omega)
  rw [pow_zero] at R'
  refine ⟨_, R', ?_⟩
  rw [← value, ← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right d (abs_nonneg _)

end AsIfReal.Tgamma
