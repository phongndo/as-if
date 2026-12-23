import AsIfReal.LgammaPos
import AsIfReal.DigammaNeg
import AsIfReal.LgammaLow
import AsIfReal.LgammaLowB
import AsIf.MathCore.LgammaRun

/-! The error of the code below `-1/2`: the reflection. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg AsIf.Lgamma AsIfReal.Softsign AsIfReal.Stirling
open AsIfReal.Digamma (Arg sinLoss cosLoss angle pi_bounds sin_low sum_near mag_real mag_finite)
open Real (log)
open scoped Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x w : AsIf.MathCore.W} {t s : ℝ}

/-! ### The distance from the next integer -/

theorem root_size' : 91893/10^5 ≤ log (2*π)/2 ∧ log (2*π)/2 ≤ 91894/10^5 := by
  have a := abs_le.mp root_near
  have b : (91893:ℚ)/10^5 + 1/2^139 ≤ AsIf.Lgamma.root/2^140 ∧ AsIf.Lgamma.root/2^140 + 1/2^139 ≤ (91894:ℚ)/10^5 := by decide +kernel
  have b1 := (Rat.cast_le (K := ℝ)).mpr b.1
  have b2 := (Rat.cast_le (K := ℝ)).mpr b.2
  push_cast at b1 b2
  constructor <;> linarith [a.1, a.2]

theorem gap_int (r : ℝ) (n : ℤ) : gap (r + n) = gap r := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · push_cast; rw [add_comm]; exact gap_add r m
  · have := gap_add (r + ((-m : ℤ) : ℝ)) m
    push_cast at this ⊢
    rw [show (m:ℝ) + (r + -m) = r by ring] at this
    exact this.symm

theorem gap_abs (r : ℝ) : gap |r| = gap r := by
  rcases abs_choice r with e | e <;> rw [e]
  exact gap_neg r

theorem part_word (f : finite x) (a0 : 1/2 ≤ -real x) (a1 : -real x < 2^23) (ni : ∀ n : ℤ, -real x ≠ n) :
    finite (AsIf.Lgamma.frac x) ∧ 1/2^24 ≤ real (AsIf.Lgamma.frac x) ∧ real (AsIf.Lgamma.frac x) ≤ 1/2 ∧ gap (real (AsIf.Lgamma.frac x)) = gap (-real x) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v1 : -val x < 2^172 := by
    have : -(val x : ℝ) < 2^172 := by
      unfold real at a1; rw [← neg_div, div_lt_iff₀ T] at a1; exact a1.trans_le (by norm_num)
    exact_mod_cast this
  have v0 : 2^148 ≤ -val x := by
    have : (2^148 : ℝ) ≤ -(val x : ℝ) := by
      unfold real at a0; rw [← neg_div, le_div_iff₀ T] at a0; exact le_trans (by norm_num) a0
    exact_mod_cast this
  -- The grid of `x`.
  obtain ⟨m, e, hm, m1, m2, -⟩ := mantissa f
  have e0 : 125 ≤ e := by
    by_contra c
    have : m*2^e ≤ 2^24*2^124 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    rcases Nat.lt_or_ge m (2^24) with q | q
    · have : m*2^e < 2^24*2^124 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right q (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
    · omega
  have e1 : e ≤ 148 := by
    by_contra c
    have m2 : 2^23 ≤ m := by rcases m2 with q | q <;> omega
    have : 2^23*2^149 ≤ m*2^e := Nat.mul_le_mul m2 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hx : val x = -(m:ℤ)*2^e := by
    have : ((val x).natAbs : ℤ) = (m:ℤ)*2^e := by rw [hm]; push_cast; ring
    rw [Int.neg_mul, ← this]; omega
  have he : (2:ℤ)^148 = 2^(148-e)*2^e := by rw [← pow_add]; congr 1; omega
  have half : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel
  have p0 : (0:ℤ) < 2^e := by positivity
  have p1 : (0:ℤ) < 2^(148-e) := by positivity
  have k : (2:ℤ)^(148-e) ≤ m := by
    have : (2:ℤ)^(148-e)*2^e ≤ m*2^e := by rw [← he]; rw [hx] at v0; linarith
    exact le_of_mul_le_mul_right this p0
  obtain ⟨fs, es⟩ := fadd_exact f half.1 (by
    rw [half.2, hx, he, ← add_mul]
    exact fits_of (-(m:ℤ) + 2^(148-e)).natAbs e (by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl) (by omega) (by omega))
  rw [half.2] at es
  obtain ⟨fl, el, -⟩ := floor_word fs (by rw [es]; omega)
  obtain ⟨n, hn⟩ : ∃ n, n = val (fadd x 0x3f000000#32)/2^149 := ⟨_, rfl⟩
  rw [← hn] at el
  have b1 : n*2^149 ≤ val x + 2^148 ∧ val x + 2^148 < n*2^149 + 2^149 := by rw [es] at hn; omega
  have nz : val x - n*2^149 ≠ 0 := by
    intro z
    refine ni (-n) ?_
    have : val x = n*2^149 := by omega
    unfold real; rw [this, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc, div_self T.ne', mul_one, Int.cast_neg]
  obtain ⟨j, hj⟩ : ∃ j : ℤ, val x - n*2^149 = j*2^125 := by
    refine ⟨-(m:ℤ)*2^(e-125) - n*2^24, ?_⟩
    rw [hx, Int.sub_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add, show e - 125 + 125 = e by omega]
  obtain ⟨fr, er⟩ := fsub_exact (b := floorf (fadd x 0x3f000000#32)) f fl (by
    rw [el, hj]; exact fits_of j.natAbs 125 (by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl) (by omega) (by norm_num))
  rw [el] at er
  have rr : real (fsub x (floorf (fadd x 0x3f000000#32))) = real x + ((-n : ℤ) : ℝ) := by
    unfold real; rw [er]; push_cast; field_simp; ring
  unfold AsIf.Lgamma.frac
  rw [mag_real]
  refine ⟨mag_finite fr, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((Digamma.le_nat (n := 2^125)).mpr (by rw [er]; omega)); push_cast; norm_num
  · refine ((Digamma.nat_le (n := 2^148)).mpr (by rw [er]; omega)).trans (le_of_eq ?_); push_cast; norm_num
  · rw [gap_abs, rr, gap_int, gap_neg]

/-! ### The logarithm of the sine -/

/-- The sine is a pair with a small relative error `δ/2^48`. -/
theorem sine_near (f : finite w) (r0 : 1/2^24 ≤ real w) (r1 : real w ≤ 1/2) :
    ∃ s δ, s = Real.sin (π*real w) ∧ 0 ≤ δ ∧ Softplus.Rel (asif_lgamma_sinpi_half_df w) s δ ∧ 1/2^23 ≤ s ∧ s ≤ 1 ∧
      (7/10 ≤ s ∧ δ*s ≤ 3052/100 ∨ 10/411 ≤ s ∧ s ≤ 71/100 ∧ δ*s ≤ 3281/100*s + 3377/1000 ∨ s ≤ 1/40 ∧ δ ≤ 8247/100) := by
  obtain ⟨p0, p1⟩ := pi_bounds
  have T : (0:ℝ) < 2^149 := by positivity
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  have w0 : 0 < real w := lt_of_lt_of_le (by positivity) r0
  refine ⟨Real.sin (π*real w), ?_⟩
  by_cases c : val w ≤ 2^147
  · have h1 : real w ≤ 1/4 := by
      unfold real; rw [div_le_iff₀ T]
      have : (val w : ℝ) ≤ 2^147 := by exact_mod_cast c
      exact this.trans (by norm_num)
    have le : fle w 0x3e800000#32 = true := by rw [AsIf.MathCore.fle_iff f q.1, q.2]; exact c
    have q0 : 31415/10000*real w ≤ π*real w := by gcongr
    have q1 : π*real w ≤ 31416/10000*real w := by gcongr
    obtain ⟨i, -⟩ := AsIfReal.Digamma.fraction_near (angle f (le_trans (by norm_num) r0) h1) (by norm_num at *; linarith) (by norm_num at *; linarith)
    unfold asif_lgamma_sinpi_half_df
    rw [le, Bool.cond_true]
    dsimp only
    generalize asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ w) = t at *
    obtain ⟨φ, e⟩ : ∃ φ, φ = π*real w := ⟨_, rfl⟩
    rw [← e] at i q0 q1 ⊢
    have φ0 : 1/2^23 ≤ φ*(9/10) := by norm_num at *; linarith
    have φ1 : φ ≤ 7854/10000 := by norm_num at *; linarith
    have φp : 0 < φ := by linarith [show (0:ℝ) < 1/2^23 by positivity]
    have s := sin_low φp
    have s2 := Real.sin_le φp.le
    have sq : φ^2 ≤ (7854/10000)^2 := by gcongr
    have s1 : φ*(897/1000) ≤ Real.sin φ := by
      refine le_trans ?_ s; gcongr; norm_num at *; linarith
    have sp : 0 < Real.sin φ := lt_of_lt_of_le (by positivity) s1
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = sinLoss φ/Real.sin φ := ⟨_, rfl⟩
    have ds : δ*Real.sin φ = sinLoss φ := by rw [hδ]; field_simp
    have l0 : 0 ≤ sinLoss φ := by unfold sinLoss; split <;> positivity
    refine ⟨δ, rfl, by rw [hδ]; positivity, ⟨i.1, i.2.trans (le_of_eq ?_)⟩, by linarith, Real.sin_le_one φ, .inr ?_⟩
    · rw [abs_of_pos sp, div_mul_eq_mul_div, ds]
    · by_cases small : φ*(1+1/2^20) ≤ 1/41
      · refine .inr ⟨by norm_num at *; linarith, ?_⟩
        have sq : φ^2 ≤ (1/41)^2 := by gcongr; linarith [mul_nonneg φp.le (by positivity : (0:ℝ) ≤ 1/2^20)]
        have : φ*(9999/10000) ≤ Real.sin φ := by
          refine le_trans ?_ s; gcongr; norm_num at *; linarith
        rw [hδ, div_le_iff₀ sp]
        unfold sinLoss; rw [ite_eq_left small]; linarith
      · refine .inl ⟨?_, ?_, ?_⟩
        · by_cases k : φ ≤ 1/40
          · have sq : φ^2 ≤ (1/40)^2 := by gcongr
            have : φ*(9998/10000) ≤ Real.sin φ := by
              refine le_trans ?_ s; gcongr; norm_num at *; linarith
            have := not_le.mp small
            norm_num at *; linarith
          · have k := not_le.mp k
            rcases le_total φ (1/10) with u | u
            · have sq : φ^2 ≤ (1/10)^2 := by gcongr
              have : φ*(99/100) ≤ Real.sin φ := by
                refine le_trans ?_ s; gcongr; norm_num at *; linarith
              norm_num at *; linarith
            · norm_num at *; linarith
        · have : Real.sin φ ≤ Real.sin (π/4) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by rw [e]; nlinarith)
          rw [Real.sin_pi_div_four] at this
          have h : √2 ≤ 142/100 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith
        · rw [ds]; unfold sinLoss; rw [ite_eq_right small]; linarith
  · have g : (2^147:ℤ) < val w := not_le.mp c
    have g1 : val w ≤ 2^148 := by
      have h1 := r1
      unfold real at h1; rw [div_le_iff₀ T] at h1
      have : (val w : ℝ) ≤ 2^148 := h1.trans (by norm_num)
      exact_mod_cast this
    have gt : fle w 0x3e800000#32 = false := by
      rw [Bool.eq_false_iff, ne_eq, AsIf.MathCore.fle_iff f q.1, q.2]; exact not_le.mpr g
    have word_half : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel
    obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (by simpa using AsIf.Exp2.grain f (e := 124) (by omega) : 2^124 ∣ (val w).natAbs)
    have diff : val 0x3f000000#32 - val w = (2^24 - k)*2^124 := by rw [word_half.2, hk]; push_cast; ring
    obtain ⟨fd, ed⟩ := fsub_exact word_half.1 f (fits_of (2^24 - k).natAbs 124 (by rw [diff, Int.natAbs_mul, Int.natAbs_pow]; rfl)
      (by push_cast at hk; omega) (by norm_num))
    have rd : real (fsub 0x3f000000#32 w) = 1/2 - real w := by
      unfold real; rw [ed, word_half.2]; push_cast; ring
    by_cases half : k = 2^24
    · have e0 : real w = 1/2 := by unfold real; rw [hk, half]; push_cast; norm_num
      have ew : w = 0x3f000000#32 := word_eq f word_half.1 (by rw [word_half.2, hk, half]; norm_num) (by omega)
      have z : asif_lgamma_sinpi_half_df 0x3f000000#32 = ⟨0x3f800000#32, 0x00000000#32⟩ := by decide +kernel
      rw [e0, ew, z, show π*(1/2) = π/2 by ring, Real.sin_pi_div_two]
      have o := Trigamma.pair_one
      exact ⟨0, rfl, le_rfl, ⟨o.1, o.2.trans (by norm_num)⟩, by norm_num, le_rfl, .inl ⟨by norm_num, by norm_num⟩⟩
    unfold asif_lgamma_sinpi_half_df
    rw [gt, Bool.cond_false]
    dsimp only
    have b0 : 1/2^25 ≤ real (fsub 0x3f000000#32 w) := by
      unfold real; rw [ed, diff, le_div_iff₀ T]
      have : (1:ℤ) ≤ 2^24 - k := by push_cast at hk; omega
      have : (1:ℝ) ≤ 2^24 - k := by exact_mod_cast this
      push_cast; norm_num at *; linarith
    have h0 : 1/4 ≤ real w := by
      unfold real; rw [le_div_iff₀ T]
      have : (2^147:ℝ) ≤ val w := by exact_mod_cast g.le
      exact le_trans (by norm_num) this
    have b1 : real (fsub 0x3f000000#32 w) ≤ 1/4 := by rw [rd]; linarith
    have w0 : 0 < real (fsub 0x3f000000#32 w) := lt_of_lt_of_le (by positivity) b0
    have q0 : 31415/10000*real (fsub 0x3f000000#32 w) ≤ π*real (fsub 0x3f000000#32 w) := by gcongr
    have q1 : π*real (fsub 0x3f000000#32 w) ≤ 31416/10000*real (fsub 0x3f000000#32 w) := by gcongr
    obtain ⟨-, i⟩ := AsIfReal.Digamma.fraction_near (angle fd (le_trans (by norm_num) b0) b1) (by norm_num at *; linarith) (by norm_num at *; linarith)
    generalize asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ (fsub 0x3f000000#32 w)) = t at *
    rw [rd] at i q0 q1 b0 b1
    obtain ⟨φ, e⟩ : ∃ φ, φ = π*(1/2 - real w) := ⟨_, rfl⟩
    rw [← e] at i q0 q1
    rw [show π*real w = π/2 - φ by rw [e]; ring, Real.sin_pi_div_two_sub]
    have φ1 : φ ≤ 7854/10000 := by norm_num at *; linarith
    have φp : 0 < φ := by norm_num at *; linarith
    have c := Real.one_sub_sq_div_two_le_cos (x := φ)
    have sq : φ^2 ≤ (7854/10000)^2 := by gcongr
    have cl : 7/10 ≤ Real.cos φ := by
      have : Real.cos (π/4) ≤ Real.cos φ := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by rw [e]; nlinarith)
      rw [Real.cos_pi_div_four] at this
      have h : 1412/1000 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have cp : 0 < Real.cos φ := by linarith
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = cosLoss φ/Real.cos φ := ⟨_, rfl⟩
    have ds : δ*Real.cos φ = cosLoss φ := by rw [hδ]; field_simp
    have l0 : 0 ≤ cosLoss φ := by unfold cosLoss; positivity
    refine ⟨δ, rfl, by rw [hδ]; positivity, ⟨i.1, i.2.trans (le_of_eq ?_)⟩, by linarith, Real.cos_le_one φ, .inl ⟨cl, ?_⟩⟩
    · rw [abs_of_pos cp, div_mul_eq_mul_div, ds]
    · rw [ds]; unfold cosLoss; norm_num at *; linarith

theorem log_pi_size : 11447/10000 ≤ log π ∧ log π ≤ 11448/10000 := by
  have a := root_size'
  have b := Real.log_two_gt_d9
  have c := Real.log_two_lt_d9
  have e : log π = 2*(log (2*π)/2) - log 2 := by rw [Real.log_mul (by norm_num) Real.pi_pos.ne']; ring
  rw [e]; constructor <;> norm_num at * <;> linarith [a.1, a.2]

theorem ln_low {y : DF} {s δ : ℝ} (R : Softplus.Rel y s δ) (δ1 : δ ≤ 10^4) (s0 : 1/2^23 ≤ s) (s1 : s ≤ 1) :
    |real (asif_lgamma_log_df_pos y).lo| ≤ 1/2^22*(|dv (asif_lgamma_log_df_pos y)| + 1/2^8) := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  obtain ⟨h1, h2⟩ := R.hi (δ1.trans (by norm_num))
  have er := R.err
  have sm := R.ok.small
  rw [abs_of_pos sp] at h1 h2 er
  have t1 : δ/2^48*s ≤ 1/2^34*s :=
    mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; norm_num at δ1 ⊢; linarith) sp.le
  have hp : 0 < real y.hi := by
    by_contra n
    have n := not_lt.mp n
    rw [abs_of_nonpos n] at sm
    have a := (abs_le.mp sm).2
    have b := (abs_le.mp er).1
    unfold dv at b
    norm_num at t1 a b; linarith
  rw [abs_of_pos hp] at h1 h2
  by_cases one : real y.hi < 1
  · refine low_below R.ok hp one fun n => ?_
    exfalso
    have T : (0:ℝ) < 2^149 := by positivity
    have a : AsIf.Grid.value AsIf.EFT.Lane.F.n y.hi.toNat ≤ AsIf.Grid.value AsIf.EFT.Lane.F.n (2^23) := value_le.mpr (by omega)
    rw [show AsIf.Grid.value AsIf.EFT.Lane.F.n (2^23) = 2^23 by decide +kernel] at a
    have a : (AsIf.Grid.value AsIf.EFT.Lane.F.n y.hi.toNat : ℝ) ≤ 2^23 := by exact_mod_cast a
    have c : 1/2^24 ≤ real y.hi := by norm_num at h1 s0 ⊢; linarith
    rw [Invsoftplus.real_value ((AsIfReal.Softsign.real_sign y.hi).1 hp), le_div_iff₀ T] at c
    norm_num at a c; linarith
  · exact low_above R.ok (not_lt.mp one) (by norm_num at h2; linarith)

/-- The error of the logarithm of the sine in units of `2^-48`. -/
theorem sine_ln (f : finite w) (r0 : 1/2^24 ≤ real w) (r1 : real w ≤ 1/2) :
    finite (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w)).hi ∧ finite (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w)).lo ∧
      (1/2^8 ≤ |dv (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w))| → Ok (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w))) ∧
      |dv (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w)) - log (Real.sin (π*real w))| ≤ 51*gap (real w)/2^48 ∧
      1144/1000 ≤ gap (real w) ∧ gap (real w) ≤ 20 ∧ log (Real.sin (π*real w)) = log π - gap (real w) ∧ log π ≤ gap (real w) ∧
      |real (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w)).lo| ≤ 1/2^24*(1001/1000 * |dv (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w))| + 1/32) := by
  obtain ⟨s, δ, hs, δ0, R, s0, s1, H⟩ := sine_near f r0 r1
  have sp : 0 < s := lt_of_lt_of_le (by positivity) s0
  have G : gap (real w) = log π - log s := by unfold gap; rw [← hs, abs_of_pos sp]
  rw [← hs, G]
  obtain ⟨P0, P1⟩ := log_pi_size
  have L0 : log s ≤ 0 := Real.log_nonpos sp.le s1
  have L1 : -(23*log 2) ≤ log s := by
    have := Real.log_le_log (by positivity) s0
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith
  have two := Real.log_two_lt_d9
  have two' := Real.log_two_gt_d9
  -- The binade of the sine.
  obtain ⟨n, n0, n1⟩ := exists_nat_pow_near (x := 1.001/s) (y := 2) (by rw [le_div_iff₀ sp]; linarith) (by norm_num)
  have N0 : (0:ℝ) < 2^n := by positivity
  rw [le_div_iff₀ sp] at n0
  rw [div_lt_iff₀ sp, pow_succ] at n1
  have n24 : n ≤ 24 := by
    by_contra k
    have : (2:ℝ)^25 ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul this s0 (by positivity) N0.le
    norm_num at *; linarith
  have ln : log s ≤ 1/1000 - n*log 2 := by
    have a := Real.log_le_log (by positivity) n0
    rw [Real.log_mul N0.ne' sp.ne', Real.log_pow] at a
    have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.001 by norm_num)
    norm_num at *; linarith
  have δ1 : δ ≤ 10^4 := by
    rcases H with ⟨a, b⟩ | ⟨a, -, b⟩ | ⟨-, b⟩
    · by_contra k
      have := mul_le_mul (not_le.mp k).le a (by norm_num) δ0
      norm_num at *; linarith
    · by_contra k
      have := mul_le_mul_of_nonneg_right (not_le.mp k).le sp.le
      norm_num at *; linarith
    · linarith
  obtain ⟨g1, g2, g3, g4⟩ := Cloglog.ln_any R δ0 δ1 (k := n+1) (j := 1) (n := n+2) (by omega)
    (by rw [pow_succ, div_le_iff₀ (by positivity)]; linarith) (by norm_num; linarith) (by norm_num) (by omega) (by omega)
  have g5 := ln_low R δ1 s0 s1
  refine ⟨g1, g2, g3, g4.trans ?_, by linarith, by linarith, by ring, by linarith, ?_⟩
  rotate_left
  · rcases le_total (1/2^8) |dv (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df w))| with c | c
    · have o := g3 c
      have a := (Rsqrt1p.ok_parts o).1
      have b := o.small
      norm_num [-abs_nonneg] at *; linarith
    · norm_num [-abs_nonneg] at *; linarith
  gcongr ?_/2^48
  push_cast
  have nn : (0:ℝ) ≤ n := by positivity
  have nl : (n:ℝ)*0.6931 ≤ n*log 2 := by gcongr; linarith
  rcases H with ⟨a, b⟩ | ⟨a, a1, b⟩ | ⟨a, b⟩
  · -- Next to 1.
    have n' : n = 0 := by
      by_contra k
      have : (2:ℝ)^1 ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul this a (by norm_num) N0.le
      norm_num at *; linarith
    subst n'
    have l := Real.log_le_sub_one_of_pos sp
    have : δ ≤ 3052/100 + 436/10*(1-s) := by
      by_contra k
      have k := mul_lt_mul_of_pos_right (not_le.mp k) sp
      have : 0 ≤ (1-s)*(s-7/10) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    push_cast; norm_num at *; linarith
  · have n5 : n ≤ 5 := by
      by_contra k
      have : (2:ℝ)^6 ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul this a (by norm_num) N0.le
      norm_num at *; linarith
    have d1 : δ ≤ 3281/100 + 3377/1000*(1/s) := by
      have : δ = δ*s*(1/s) := by field_simp
      have e : 3281/100 + 3377/1000*(1/s) = (3281/100*s + 3377/1000)*(1/s) := by field_simp
      rw [this, e]; gcongr
    have d2 : 1/s ≤ 411/10 := by rw [div_le_iff₀ sp]; linarith
    have d3 : 1/s ≤ 2*2^n := by rw [div_le_iff₀ sp]; linarith
    have l := Real.log_le_sub_one_of_pos sp
    generalize 1/s = u at *
    interval_cases n <;> norm_num at * <;> linarith
  · have n5 : 5 ≤ n := by
      by_contra k
      have : (2:ℝ)^n ≤ 2^4 := pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul this a sp.le (by norm_num)
      norm_num at *; linarith
    have n6 : (5:ℝ) ≤ n := by exact_mod_cast n5
    generalize (n:ℝ) = N at *
    norm_num at *; linarith

/-! ### The sum -/

theorem pi_word : Is ⟨0x3f928682#32, 0x330e7a1c#32⟩ (log π) (1/2^48) := by
  have c := Trigamma.pair_const (h := 0x3f928682#32) (l := 0x330e7a1c#32) (y := 2*(AsIf.Lgamma.root/2^140) - Log.ln2/2^100) (e := 9/10/2^48)
    (by unfold finite; decide +kernel) (by unfold finite; decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨c.1, ?_⟩
  have a := abs_le.mp c.2
  push_cast at a
  have b := abs_le.mp root_near
  have d := abs_le.mp Log.ln2_near
  have e : log π = 2*(log (2*π)/2) - log 2 := by rw [Real.log_mul (by norm_num) Real.pi_pos.ne']; ring
  rw [e, abs_le]
  constructor <;> norm_num at * <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]

/-- **Below `-1/2`.** `B` is the error of the second part. -/
theorem left_near (f : finite x) (a0 : 1/2 ≤ -real x) (a1 : -real x < 2^23) (ni : ∀ n : ℤ, -real x ≠ n) {B : ℝ}
    (h : Is (asif_lgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x))) (lgam (1 + -real x)) (B/2^48))
    (hB : B ≤ 2^20 * |lgam (1 + -real x)|) (top : |lgam (1 + -real x)| ≤ 2^40) :
    finite (AsIf.Lgamma.left x).hi ∧ finite (AsIf.Lgamma.left x).lo ∧
      |dv (AsIf.Lgamma.left x) - lgam (real x)| ≤ (58*gap (-real x) + 1 + B + 31/10 * |lgam (1 + -real x)|)/2^48 := by
  obtain ⟨fp, p0, p1, pg⟩ := part_word f a0 a1 ni
  obtain ⟨l1, l2, l3, l4, g0, g1, lg, g0', l5⟩ := sine_ln fp p0 p1
  have st : lgam (real x) = gap (-real x) + -lgam (1 + -real x) := by
    have := lgam_left (a := -real x) (by linarith) ni
    rw [neg_neg] at this; linarith
  rw [pg] at l4 g0 g1 lg
  rw [st]
  unfold AsIf.Lgamma.left
  generalize asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df (AsIf.Lgamma.frac x)) = l at *
  generalize gap (-real x) = G at *
  generalize lgam (1 + -real x) = Q at *
  rw [lg] at l4
  have ip := pi_word
  have lp := log_pi_size
  -- The first sum.
  have i : Is (asif_df_add ⟨0x3f928682#32, 0x330e7a1c#32⟩ (minus l)) G ((542/10*G + 1)/2^48) := by
    have L : |dv l| ≤ G - 1144/1000 + 1/2^30 := by
      have a := abs_le.mp l4
      rw [abs_le]; constructor <;> norm_num at * <;> linarith [a.1, a.2, lp.1, lp.2]
    have := (Loose.of ip (by rw [abs_of_pos (by linarith [lp.1])]; norm_num at *; linarith [lp.1])).add (E := (542/10*G + 1)/2^48)
      (Loose.minus ⟨l1, l2, l4, l5⟩) ?_ ?_ ?_
    · rwa [show log π + -(log π - G) = G by ring] at this
    all_goals rw [abs_of_pos (by linarith [lp.1] : 0 < log π)]
    all_goals try rw [show log π + -(log π - G) = G by ring, abs_of_pos (by linarith : 0 < G)]
    · norm_num at *; linarith [lp.1, lp.2]
    · rw [abs_neg, abs_of_nonpos (by linarith [lp.2, g0'])]; norm_num at *; linarith [lp.1, lp.2]
    · norm_num at *; linarith [lp.1, lp.2]
  have Q0 := abs_nonneg Q
  have := sum_near i h.neg (by rw [abs_of_pos (by linarith)]; norm_num at *; linarith)
    (by rw [abs_neg]; norm_num [-abs_nonneg] at *; linarith) (by rw [abs_neg, abs_of_pos (by linarith)]; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
  rw [abs_neg, abs_of_pos (by linarith)]
  rw [show (58*G + 1 + B + 31/10 * |Q|)/2^48 = B/2^48 + (58*G + 1 + 31/10 * |Q|)/2^48 by ring]
  norm_num [-abs_nonneg] at *; linarith

end AsIfReal.Lgamma
