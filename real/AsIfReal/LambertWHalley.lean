import AsIfReal.LambertWPass

/-! The error of one pass of `lambert_w0f`: the cube of the error before it, and the roundings. -/

namespace AsIfReal.LambertW
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The input is scaled by a power of two without an error. -/
theorem scaled_input {x k : W} (fx : finite x) (hk : k.toInt.natAbs ≤ 125)
    (lo : (2:ℝ)^k.toInt ≤ 2^100*|real x|) (hi : |real x| ≤ 2^100*(2:ℝ)^k.toInt) :
    finite (fmul x ((127#32 - k) <<< 23)) ∧
      real (fmul x ((127#32 - k) <<< 23)) = real x*(2:ℝ)^(-k.toInt) := by
  obtain ⟨fp, vp⟩ := Lam.power_val hk
  generalize (127#32 - k) <<< 23 = p at *
  generalize k.toInt = K at *
  obtain ⟨c, hc, ec⟩ := fits fx
  -- Significand and exponent of `x`.
  obtain ⟨m, s, hm, e⟩ : ∃ m s, m < 2^24 ∧ (val x).natAbs = m*2^s := by
    refine ⟨_, _, ?_, ec.symm⟩
    have := Nat.mod_lt c (show 0 < F.n by decide)
    rw [F_n] at *
    split <;> omega
  have T : (0:ℝ) < 2^149 := by positivity
  have ex : |real x| = m*2^s/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, abs_int, e]; push_cast; rfl
  have m0 : (m:ℝ) < 2^24 := by exact_mod_cast hm
  have two (a b : ℤ) (h : (2:ℝ)^a < 2^b) : a < b := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp h
  have K0 : (0:ℝ) < 2^K := by positivity
  have M0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with z | z
    · rw [ex, z] at lo; norm_num at lo; linarith
    · exact z
  have M1 : (1:ℝ) ≤ m := by exact_mod_cast M0
  have b1 : K + 25 < s := by
    apply two
    rw [zpow_add₀ (by norm_num)]
    rw [ex] at lo
    have : (2:ℝ)^K*2^49 < 2^24*2^s := by
      calc (2:ℝ)^K*2^49 ≤ (2:ℝ)^100*((m:ℝ)*2^s/2^149)*2^49 := by gcongr
        _ = (m:ℝ)*2^s := by ring
        _ < (2:ℝ)^24*2^s := by gcongr
    have : (2:ℝ)^K*2^25 < 2^s := by
      have h : (2:ℝ)^K*2^25*2^24 < 2^s*2^24 := by
        calc (2:ℝ)^K*2^25*2^24 = 2^K*2^49 := by ring
          _ < 2^24*2^s := this
          _ = (2:ℝ)^s*2^24 := mul_comm _ _
      exact lt_of_mul_lt_mul_right h (by positivity)
    exact_mod_cast this
  have b2 : (s:ℤ) < K + 250 := by
    apply two
    rw [zpow_add₀ (by norm_num)]
    rw [ex, div_le_iff₀ T] at hi
    have : (2:ℝ)^s < 2^K*2^250 := by
      calc (2:ℝ)^s = 1*2^s := by ring
        _ ≤ m*2^s := by gcongr
        _ ≤ 2^100*2^K*2^149 := hi
        _ = 2^K*2^249 := by ring
        _ < 2^K*2^250 := by gcongr <;> norm_num
    exact_mod_cast this
  -- The exact product.
  obtain ⟨y, hy, fy⟩ : ∃ y : ℤ, val x*val p = y*2^149 ∧ y.natAbs = m*2^((s:ℤ)-K).toNat := by
    rw [vp]
    rcases le_total 0 K with pos | neg
    · have d : ((2^K.toNat : ℕ) : ℤ) ∣ val x := by
        rw [← Int.dvd_natAbs, e]
        exact Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) m)
      obtain ⟨y, hy⟩ := d
      refine ⟨y, ?_, ?_⟩
      · rw [hy, mul_right_comm, mul_comm _ y, ← Nat.cast_mul, ← pow_add,
          show K.toNat + (149-K).toNat = 149 by omega]
        norm_num
      · have : (val x).natAbs = 2^K.toNat*y.natAbs := by rw [hy, Int.natAbs_mul, Int.natAbs_natCast]
        rw [e, show s = K.toNat + ((s:ℤ)-K).toNat by omega, pow_add, Nat.mul_left_comm] at this
        exact (Nat.eq_of_mul_eq_mul_left (by positivity) this).symm
    · refine ⟨val x*((2^(-K).toNat : ℕ) : ℤ), ?_, ?_⟩
      · rw [show (149-K).toNat = (-K).toNat + 149 by omega, pow_add]; push_cast; ring
      · rw [Int.natAbs_mul, Int.natAbs_natCast, e, mul_assoc, ← pow_add]
        congr 2; omega
  have r := mul_exact fx fp hy (fits_of m _ fy hm.le (by omega))
  refine ⟨r.1, ?_⟩
  have v : val (fmul x p) = y := r.2
  have hy : (val x : ℝ)*val p = y*2^149 := by exact_mod_cast hy
  have vp : (val p : ℝ) = 2^149*(2:ℝ)^(-K) := by
    rw [vp, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (by norm_num)]
    congr 1; omega
  rw [vp] at hy
  unfold real
  rw [v, div_mul_eq_mul_div]
  congr 1
  have : (y:ℝ)*2^149 = val x*2^(-K)*2^149 := by rw [← hy]; ring
  exact mul_right_cancel₀ T.ne' this

theorem pair_ratio' {h l : W} (p : Exp.Pair h l) : |real l| ≤ 1/2^24*|real h| := by
  have r := p.ratio
  have : (2^24*(val l).natAbs : ℝ) ≤ (val h).natAbs := by exact_mod_cast r
  unfold real
  rw [abs_div, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), abs_int, abs_int, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- The scaled exponential. -/
theorem exp_scaled {w : DF} {e : ℕ} (ok : Ok w) (he : e ≤ 7) (top : |real w.hi| ≤ 2^e) :
    Ok (asif_exp_df_scaled w).1 ∧
      |dv (asif_exp_df_scaled w).1 - exp (dv w)*(2:ℝ)^(-(asif_exp_df_scaled w).2.toInt)| ≤
        (17 + 5*2^e)/2^48*(exp (dv w)*(2:ℝ)^(-(asif_exp_df_scaled w).2.toInt)) ∧
      0.98 ≤ exp (dv w)*(2:ℝ)^(-(asif_exp_df_scaled w).2.toInt) ∧
      exp (dv w)*(2:ℝ)^(-(asif_exp_df_scaled w).2.toInt) ≤ 2.02 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have valid : Exp.Valid w e := by
    refine ⟨ok.hi, ok.lo, ?_, he, ?_⟩
    · have s := ok.small
      unfold real at s
      rw [abs_div, abs_div, abs_of_pos T, abs_int, abs_int, ← mul_div_assoc,
        div_le_div_iff_of_pos_right T] at s
      have : (2:ℝ)^24*(val w.lo).natAbs ≤ (val w.hi).natAbs := by linarith
      exact_mod_cast this
    · unfold real at top
      rw [abs_div, abs_of_pos T, abs_int, div_le_iff₀ T, ← pow_add, add_comm e] at top
      exact_mod_cast top
  have c := exp_core valid
  generalize asif_exp_df_scaled w = r at *
  obtain ⟨v, k⟩ := r
  obtain ⟨p, -, c⟩ := c
  exact ⟨⟨p.hi, p.lo, (pair_ratio' p)⟩, c⟩

theorem noise {ω u : ℝ} {e : ℕ} (he : e ≤ 7) (hu : u = 1+ω) (u0 : 1/2^12 ≤ u) (top : |ω| ≤ 1.001*2^e)
    (side : e = 0 ∨ 0 ≤ ω) : (u+1)*((23.1 + 5*2^e)/2^48*|ω|) ≤ 1/2^16*u^2 := by
  have up : 0 < u := lt_of_lt_of_le (by positivity) u0
  rcases side with z | p
  · subst z
    have : u ≤ 2.001 := by rw [hu]; linarith [(abs_le.mp top).2]
    have uu : 1/2^24 ≤ u^2 := by
      calc (1:ℝ)/2^24 = (1/2^12)^2 := by norm_num
        _ ≤ u^2 := by gcongr
    calc _ ≤ (2.001+1 : ℝ)*((23.1 + 5*2^0)/2^48*(1.001*2^0)) := by gcongr
      _ ≤ 1/2^16*(1/2^24) := by norm_num
      _ ≤ _ := by gcongr
  · rw [abs_of_nonneg p]
    have b : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
    have s : (u+1)*ω ≤ u^2 := by rw [hu]; nlinarith
    calc _ = (23.1 + 5*2^e)/2^48*((u+1)*ω) := by ring
      _ ≤ (23.1 + 5*2^7)/2^48*u^2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **One pass.** `K` bounds the error in units of `(1+w)/(2+w)`. -/
theorem pass {x : W} {w : DF} {W K : ℝ} {e : ℕ} (fx : finite x) (hW : W*exp W = real x) (ok : Ok w)
    (he : e ≤ 7) (top : |real w.hi| ≤ 2^e) (side : e = 0 ∨ 0 ≤ dv w) (u0 : 1/2^12 ≤ 1 + dv w)
    (least : 1/2^30 ≤ |dv w|) (hK : K ≤ 0.2) (hκ : (dv w+2)*|dv w - W| ≤ K*(1+dv w))
    (hq : |dv w - W| ≤ 1/8*|dv w|) : Ok (Lam.stepW x w) ∧
    |dv (Lam.stepW x w) - W| ≤ 0.6*((dv w+2)/(1+dv w))^2*|dv w - W|^3 +
      (4/(2-(1.2*K+1/2^16))^2 + 1/2^26)*((23.1 + 5*2^e)/2^48*(|dv w|/(1+dv w))) +
      3.01/2^48*|dv w| + 1/2^27*|dv w - W| := by
  obtain ⟨t1, t2, t3⟩ := top_of ok
  obtain ⟨oe, ge, G1, G2⟩ := exp_scaled ok he top
  unfold Lam.stepW
  dsimp only
  generalize asif_exp_df_scaled w = r at *
  obtain ⟨eu, k⟩ := r
  dsimp only at *
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + dv w := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = dv w - W := ⟨_, rfl⟩
  have up : 0 < u := by rw [hu]; exact lt_of_lt_of_le (by positivity) u0
  have pe : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have pe0 : (0:ℝ) < 2^e := by positivity
  have wt : |dv w| ≤ 1.001*2^e := t3.trans (by
    calc _ ≤ (1 + 1/2^24)*(2:ℝ)^e := by gcongr
      _ ≤ _ := by gcongr; norm_num)
  have wt' : |dv w| ≤ 200 := wt.trans (by linarith [show 1.001*(2:ℝ)^7 ≤ 200 by norm_num])
  have K0 : 0 ≤ K := by
    by_contra c
    push Not at c
    have : K*(1+dv w) < 0 := mul_neg_of_neg_of_pos c (by rw [← hu]; exact up)
    have : 0 ≤ (dv w+2)*|dv w - W| := mul_nonneg (by linarith) (abs_nonneg _)
    linarith
  have d0 := abs_nonneg d
  have hd2 : (dv w+2)*|d| ≤ 0.3*(1+dv w) := by
    rw [hd]; exact hκ.trans (by gcongr; linarith)
  have d3 : |d| ≤ 0.2 := by
    rw [← hd] at hκ
    by_contra c
    push Not at c
    have : 0.2*(1+dv w) < |d| * (1+dv w) := by gcongr
    have : K*(1+dv w) ≤ 0.2*(1+dv w) := by gcongr
    linarith
  -- The residual of the exact iteration.
  have small := residual_small (w := dv w) (d := d) (K := K) (by rw [← hu]; exact up) (by linarith) (by rw [hd]; exact hκ)
  have cubic := halley (w := dv w) (d := d) (by rw [← hu]; exact up) hd2
  have eW : dv w - d = W := by rw [hd]; ring
  rw [eW] at small cubic
  obtain ⟨r, hr⟩ : ∃ r, r = dv w - W*exp (-d) := ⟨_, rfl⟩
  rw [← hr] at small cubic
  obtain ⟨G, hG⟩ : ∃ G, G = exp (dv w)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hG] at ge G1 G2
  have G0 : 0 < G := by linarith
  have k0 : (0:ℝ) < 2^k.toInt := by positivity
  have two : exp (dv w) = G*(2:ℝ)^k.toInt := by
    rw [hG, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have xe : real x*(2:ℝ)^(-k.toInt) = G*(dv w - r) := by
    rw [hr, hG, ← hW, sub_sub_cancel, show exp W = exp (dv w)*exp (-d) by
      rw [← exp_add]; congr 1; linarith]
    ring
  -- The multiple `W e^(-d) / w`.
  have ne : dv w ≠ 0 := by
    intro z; rw [z, abs_zero] at least; norm_num at least
  have w0 : 0 < |dv w| := abs_pos.mpr ne
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - d/dv w)*exp (-d) := ⟨_, rfl⟩
  have ρe : dv w - r = ρ*dv w := by
    rw [hr, hρ, sub_sub_cancel]; field_simp; rw [eW]
  have q1 : |d/dv w| ≤ 1/8 := by
    rw [abs_div, div_le_iff₀ w0, hd]; exact hq
  have q1 := abs_le.mp q1
  have ed : 0.8 ≤ exp (-d) ∧ exp (-d) ≤ 1.25 := by
    have b := abs_le.mp d3
    constructor
    · linarith [add_one_le_exp (-d)]
    · have a := add_one_le_exp d
      have m : exp (-d)*exp d = 1 := by rw [← exp_add]; simp
      have p := exp_pos (-d)
      have : exp (-d)*0.8 ≤ 1 := by rw [← m]; gcongr; linarith
      linarith
  have ρ1 : 0.55 ≤ ρ := by
    rw [hρ]
    calc (0.55:ℝ) ≤ (1-1/8)*0.8 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith [q1.2]) ed.1 (by norm_num) (by linarith [q1.2])
  have ρ2 : ρ ≤ 1.9 := by
    rw [hρ]
    calc _ ≤ (1+1/8 : ℝ)*1.25 := mul_le_mul (by linarith [q1.1]) ed.2 (exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num
  -- The scaling.
  have ax : |real x| = G*(2:ℝ)^k.toInt*(ρ*|dv w|) := by
    have : real x = G*(2:ℝ)^k.toInt*(ρ*dv w) := by
      have h := congrArg (· * (2:ℝ)^k.toInt) xe
      rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one, ρe] at h
      rw [h]; ring
    rw [this, abs_mul, abs_mul, abs_mul, abs_of_pos G0, abs_of_pos k0, abs_of_pos (by linarith : 0 < ρ)]
  have k1 : k.toInt < 126 := by
    apply (zpow_lt_zpow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
    rcases le_total (dv w) 64 with a | a
    · have : exp (dv w) ≤ 2^96 := by
        calc exp (dv w) ≤ exp 64 := exp_le_exp.mpr a
          _ = exp 1^64 := by rw [← exp_natCast_mul]; norm_num
          _ ≤ 2.7182818286^64 := by gcongr; exact exp_one_lt_d9.le
          _ ≤ _ := by norm_num
      rw [two] at this
      have : 0.98*(2:ℝ)^k.toInt ≤ G*2^k.toInt := by gcongr
      have : (2:ℝ)^(126:ℤ) = 2^126 := by norm_cast
      rw [this]; norm_num at *; linarith
    · have fin : |real x| < 2^128 := by
        have c := Hypot1.abs_code x
        have : value F.n (x.toNat % 2^31) < 2^277 := by
          have : value F.n (x.toNat % 2^31) < value F.n F.inf := value_strict fx
          rwa [show value F.n F.inf = 2^277 by decide +kernel] at this
        have : (value F.n (x.toNat % 2^31) : ℝ) < 2^277 := by exact_mod_cast this
        rw [c, div_lt_iff₀ (by positivity)]
        calc _ < (2:ℝ)^277 := this
          _ = _ := by norm_num
      rw [ax] at fin
      have : 0.98*(2:ℝ)^k.toInt*(0.55*64) ≤ G*(2:ℝ)^k.toInt*(ρ*|dv w|) := by
        gcongr
        exact a.trans (le_abs_self _)
      have : (2:ℝ)^(126:ℤ) = 2^126 := by norm_cast
      rw [this]; norm_num at *; linarith
  have k2 : -3 < k.toInt := by
    apply (zpow_lt_zpow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
    have a : 0.36 ≤ exp (dv w) := by
      calc (0.36:ℝ) ≤ exp (-1) := by have := exp_neg_one_gt_d9; norm_num at *; linarith
        _ ≤ _ := exp_le_exp.mpr (by rw [hu] at up; linarith)
    rw [two] at a
    have : G*(2:ℝ)^k.toInt ≤ 2.02*2^k.toInt := by gcongr
    have : (2:ℝ)^(-3:ℤ) = 1/8 := by norm_num
    rw [this]; linarith
  obtain ⟨fz, ez⟩ := scaled_input fx (k := k) (by omega) (by
      rw [ax]
      calc (2:ℝ)^k.toInt = 1*2^k.toInt := by ring
        _ ≤ (2^100*(0.98*(0.55*(1/2^30))))*2^k.toInt := by gcongr; norm_num
        _ ≤ (2^100*(G*(ρ*|dv w|)))*2^k.toInt := by gcongr
        _ = _ := by ring) (by
      rw [ax]
      calc _ = (G*(ρ*|dv w|))*2^k.toInt := by ring
        _ ≤ (2.02*(1.9*200))*2^k.toInt := by gcongr
        _ ≤ _ := by gcongr; norm_num)
  rw [xe] at ez
  -- The computed residual.
  have cb : (0:ℝ) ≤ (17+5*2^e)/2^48 := by positivity
  have cs : (17+5*2^e)/2^48 ≤ (1:ℝ)/2^34 := by
    calc ((17:ℝ)+5*2^e)/2^48 ≤ (17+5*2^7)/2^48 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨of, ef⟩ := residue ok oe fz (z := 0x00000000#32) (by unfold finite; decide) (by decide +kernel) G1 G2 cb
    (cs.trans (by norm_num)) ge ez (by exact le_trans (by norm_num) least) (wt'.trans (by norm_num)) ρ ρe ρ1 ρ2
  generalize fmul x ((127#32 - k) <<< 23) = xs at *
  generalize hf : asif_df_add (asif_df_mul w eu) ⟨fneg xs, fneg 0x00000000#32⟩ = f at *
  obtain ⟨s, hs⟩ : ∃ s, s = dv f/G := ⟨_, rfl⟩
  have fs : dv f = G*s := by rw [hs]; field_simp
  obtain ⟨η, hη⟩ : ∃ η, η = (23.1 + 5*2^e)/(2:ℝ)^48 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have sr : |s - r| ≤ η*|dv w| := by
    rw [fs, ← mul_sub, abs_mul, abs_of_pos G0,
      show (17+5*2^e)/2^48 + 6.1/2^48 = η by rw [hη]; ring, mul_left_comm] at ef
    exact le_of_mul_le_mul_left ef G0
  have uw : dv w + 2 = u+1 := by rw [hu]; ring
  have uw' : 1 + dv w = u := hu.symm
  rw [uw, uw'] at small cubic hκ
  rw [uw'] at u0
  have nz := noise he hu u0 wt side
  rw [← hη] at nz
  have hs1 : (u+1)*|s| ≤ (1.2*K + 1/2^16)*u^2 := by
    have := abs_near sr
    calc (u+1)*|s| ≤ (u+1)*(|r| + η*|dv w|) := by gcongr
      _ = (u+1)*|r| + (u+1)*(η*|dv w|) := by ring
      _ ≤ 1.2*K*u^2 + 1/2^16*u^2 := add_le_add small nz
      _ = _ := by ring
  have hr1 : (u+1)*|r| ≤ (1.2*K + 1/2^16)*u^2 := small.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  have Kb : 1.2*K + 1/2^16 ≤ 0.2401 := by norm_num; linarith
  have fbound : (u+1)*|dv f| ≤ 0.75*u^2 := by
    rw [fs, abs_mul, abs_of_pos G0]
    calc (u+1)*(G*|s|) = G*((u+1)*|s|) := by ring
      _ ≤ 2.02*((1.2*K + 1/2^16)*u^2) := by gcongr
      _ ≤ 2.02*(0.2401*u^2) := by gcongr
      _ ≤ _ := by have : 0 ≤ u^2 := by positivity
                  linarith
  obtain ⟨bd, D1, D2⟩ := denominator ok oe of G1 G2 (ge.trans (by gcongr)) hu u0 wt' fbound
  generalize hden : asif_df_add (asif_df_mul eu (asif_df_add_f w 0x3f800000#32))
      (asif_df_mul_f (asif_df_div (asif_df_mul (asif_df_add_f w 0x40000000#32) f)
        (asif_df_add_f w 0x3f800000#32)) (fneg 0x3f000000#32)) = den at *
  -- The exact step for the computed residual.
  have room := jump_room up hs1
  have rp : 0 < 2*u^2 - (u+1)*s := lt_of_lt_of_le (by
    have : 0 < 2 - (1.2*K+1/2^16) := by linarith
    positivity) room
  obtain ⟨E, hE⟩ : ∃ E, E = jump u s := ⟨_, rfl⟩
  have De : G*u - (u+1)*dv f/(2*u) = G*(2*u^2 - (u+1)*s)/(2*u) := by rw [fs]; field_simp
  have Ee : E = dv f/(G*u - (u+1)*dv f/(2*u)) := by
    rw [De, hE, fs]; unfold jump; field_simp
  have ub : u ≤ 201 := by rw [hu]; linarith [(abs_le.mp wt').2]
  obtain ⟨c1, c2, c3, c4, c5⟩ := correction of rfl bd (by
      calc (1:ℝ)/2^13 ≤ 0.6*(1/2^12) := by norm_num
        _ ≤ 0.6*u := by gcongr
        _ ≤ _ := D1) D2 (by
      have : 1*|dv f| ≤ (u+1)*|dv f| := by gcongr; linarith
      have : 0.75*u^2 ≤ 0.75*201^2 := by gcongr
      norm_num at *; linarith) Ee
  generalize asif_df_div f den = q at *
  have E0 := abs_nonneg E
  -- `E` is about `d`.
  have jn := jump_near up (K := 1.2*K + 1/2^16) (by linarith) hr1 hs1
  rw [← hE] at jn
  obtain ⟨J, hJ⟩ : ∃ J, J = 4/(2-(1.2*K+1/2^16))^2 := ⟨_, rfl⟩
  rw [← hJ] at jn ⊢
  have J1 : J ≤ 1.3 := by
    rw [hJ, div_le_iff₀ (by have : 0 < 2 - (1.2*K+1/2^16) := by linarith
                            positivity)]
    have : (2-0.2401)^2 ≤ (2-(1.2*K+1/2^16))^2 := by gcongr
    norm_num at *; linarith
  have J0 : 0 < J := by
    rw [hJ]; have : 0 < 2 - (1.2*K+1/2^16) := by linarith
    positivity
  obtain ⟨N, hN⟩ : ∃ N, N = η*(|dv w|/u) := ⟨_, rfl⟩
  have jq : |E - jump u r| ≤ J*N := by
    refine jn.trans ?_
    rw [hN]
    calc _ ≤ J*(η*|dv w|/u) := by gcongr
      _ = _ := by ring
  have N1 : N ≤ 1/2^20*|dv w| := by
    rw [hN, ← mul_div_assoc, div_le_iff₀ up]
    have : η ≤ 1/2^32*1 := by
      rw [hη]
      calc (23.1+5*(2:ℝ)^e)/2^48 ≤ (23.1+5*2^7)/2^48 := by gcongr
        _ ≤ _ := by norm_num
    calc η*|dv w| ≤ 1/2^32*1*|dv w| := by gcongr
      _ = 1/2^20*|dv w| * (1/2^12) := by ring
      _ ≤ _ := by gcongr
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have cub : 0.6*((u+1)/u)^2*|d|^3 ≤ 0.024*|d| := by
    have : (u+1)/u*|d| ≤ 0.2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ up, hd]
      exact hκ.trans (by gcongr)
    have : ((u+1)/u*|d|)^2 ≤ 0.2^2 := by gcongr
    calc _ = 0.6*((u+1)/u*|d|)^2*|d| := by ring
      _ ≤ 0.6*0.2^2*|d| := by gcongr
      _ = _ := by norm_num
  have Es : |E| ≤ 1.024*|d| + J*N := by
    have a := abs_near jq
    have b := abs_sub (d) (d - jump u r)
    rw [sub_sub_cancel] at b
    linarith
  have Es' : |E| ≤ 0.13*|dv w| := by
    have : J*N ≤ 1.3*(1/2^20*|dv w|) := by gcongr
    rw [← hd] at hq
    norm_num at *; linarith
  -- The update.
  have wh : |dv w| ≤ (1 + 1/2^24)*|real w.hi| := t3
  have D : |real q.hi| ≤ 1.01*|E| + 1/2^49 := by
    have a := abs_sub (dv q) (real q.lo)
    rw [show dv q - real q.lo = real q.hi by unfold dv; ring] at a
    have b := abs_near c5
    norm_num at *; linarith
  obtain ⟨o, last⟩ := close_add (t := ⟨fneg q.hi, fneg q.lo⟩) (D := 1.01*|E| + 1/2^49) ok
    (finite_neg c1) (finite_neg c2) (by dsimp only; rw [real_neg, abs_neg]; exact D)
    (by dsimp only; rw [real_neg, abs_neg]; norm_num [-abs_nonneg] at *; linarith)
    (by norm_num at *; linarith) (by norm_num at *; linarith)
  refine ⟨o, ?_⟩
  rw [dv_neg] at last
  generalize asif_df_add w ⟨fneg q.hi, fneg q.lo⟩ = z at *
  have e1 : dv z - W = (dv z - (dv w + -dv q)) - (dv q - E) - (E - jump u r) + (d - jump u r) := by
    rw [hd]; ring
  rw [← hd, uw, uw', ← hη, ← hN, e1]
  have a1 := abs_add_le ((dv z - (dv w + -dv q)) - (dv q - E) - (E - jump u r)) (d - jump u r)
  have a2 := abs_sub ((dv z - (dv w + -dv q)) - (dv q - E)) (E - jump u r)
  have a3 := abs_sub (dv z - (dv w + -dv q)) (dv q - E)
  have JN : J*N ≤ 1.3*N := by gcongr
  generalize |dv z - (dv w + -dv q) - (dv q - E) - (E - jump u r) + (d - jump u r)| = A at *
  generalize 0.6*((u+1)/u)^2*|d|^3 = C at *
  rw [add_mul]
  clear hκ hs1 hr1 fbound jn cub Es' D c3 c4 small room rp sr nz ax G1 G2 ge D1 D2 ef
  norm_num [-abs_mul, -abs_nonneg] at *
  linarith

end AsIfReal.LambertW
