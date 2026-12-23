import AsIfReal.ErfInvStep

/-! The center of the inverse error functions: the inverse of `erf` at a pair between 0 and `3/4`. -/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.ErfInv
open Softsign (mul_real two_real dv Ok)
open Erf (Fit parts_of mul_fit mulf_fit add_fit factor_pos factor_ge factor_le)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

variable {X : DF} {y : W}

theorem erf_le {x : ℝ} (h : 0 ≤ x) : erf x ≤ 1.15*x := by
  have a := erfc_move le_rfl h
  unfold erfc at a
  rw [Erf.erf_zero] at a
  have b : 2/√π*exp (-0^2)*(x-0) ≤ 1.15*1*x := by
    have : exp (-(0:ℝ)^2) = 1 := by simp
    rw [this, _root_.sub_zero]; gcongr; exact factor_le
  linarith

/-- `erf` in the code, up to 1. `B` bounds the pair. -/
theorem erf_all (fy : finite y) (y0 : 1/2^26 ≤ real y) (y1 : real y ≤ 1) : ∃ B, Fit B (erfOf y) ∧ B ≤ 125/100*real y ∧ 1/2^28 ≤ B ∧
    |dv (erfOf y) - erf (real y)| + (3+1/2^6)/2^48*B ≤ 12.86/2^48*erf (real y) ∧ 0.52*real y ≤ erf (real y) := by
  rcases lt_or_ge (real y) (1/2) with c | c
  · obtain ⟨F, e, l, -⟩ := erf_head fy y0 c
    refine ⟨_, F, le_rfl, by linarith, ?_, by linarith⟩
    linarith
  · obtain ⟨o, e, l, u⟩ := erf_seg fy c (by linarith)
    have le := erf_le (x := real y) (by linarith)
    have n := Softsign.abs_near e
    rw [abs_of_pos (show 0 < erf (real y) by linarith)] at n
    refine ⟨1.0001*erf (real y), (Erf.Ok.fit o).mono ?_, by linarith, by linarith, ?_, by linarith⟩
    · have := (parts_of o).1
      linarith
    · linarith

/-- **The correction of the center.** -/
theorem mid_near (o : Ok X) (fy : finite y) (y0 : 1/2^15 ≤ real y) (y1 : real y ≤ 9/10)
    (hD : exp (real y^2)*|dv X - erf (real y)| ≤ 1.14/2^18*real y) : 0.51*real y ≤ dv X ∧ Fit (real y/2^15) (midD X y) ∧
      |dv (midD X y) - √π/2*exp (real y^2)*(dv X - erf (real y))| ≤ 16/2^48*(√π/2*exp (real y^2)*dv X) := by
  have pos : 0 < real y := lt_of_lt_of_le (by positivity) y0
  obtain ⟨B, FB, B1, B0, eB, low⟩ := erf_all fy (le_trans (by norm_num) y0) (by linarith)
  have up := erf_le pos.le
  have ysq : real y^2 ≤ 0.81 := by nlinarith
  obtain ⟨G, oG, hG, g1, g2, eG, k1⟩ := exp_sq (e := 0) fy (le_trans (by norm_num) y0) (by norm_num) (by linarith)
  have z1 : 1 ≤ exp (real y^2) := one_le_exp (sq_nonneg _)
  have z2 : exp (real y^2) ≤ 2.25 := by
    have a : exp (real y^2) ≤ exp 0.81 := exp_le_exp.mpr ysq
    have b : exp (0.81:ℝ)*exp 0.19 = exp 1 := by rw [← exp_add]; norm_num
    have c := exp_one_lt_d9
    have d : 1.2085 ≤ exp (0.19:ℝ) := by
      have h := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.095 by norm_num)
      calc (1.2085:ℝ) ≤ (1+0.095+0.095^2/2)*(1+0.095+0.095^2/2) := by norm_num
        _ ≤ exp 0.095*exp 0.095 := by gcongr
        _ = _ := by rw [← exp_add]; norm_num
    have e := exp_pos (0.81:ℝ)
    refine a.trans ?_
    by_contra n
    have n := not_le.mp n
    have := mul_lt_mul n d (by norm_num) e.le
    rw [b] at this
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |dv X - erf (real y)| := ⟨_, rfl⟩
  rw [← hδ] at hD
  have δ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  have δ1 : δ ≤ 1.14/2^18*real y := le_trans (le_mul_of_one_le_left δ0 z1) hD
  have hd := abs_le.mp hδ.ge
  have X0 : 0.51*real y ≤ dv X := by linarith
  have X1 : dv X ≤ 1.151*real y := by linarith
  have Xp : 0 < dv X := by linarith
  refine ⟨X0, ?_⟩
  have pX := parts_of o
  rw [abs_of_pos Xp] at pX
  have FX : Fit ((1+1/2^23)*dv X) X := (Erf.Ok.fit o).mono pX.1
  unfold midD
  -- The difference.
  obtain ⟨F3, v3⟩ := neg_fit FB
  have Pl := F3.small
  have eB0 := abs_nonneg (dv (erfOf y) - erf (real y))
  have w1 : |real X.hi + real (neg2 (erfOf y)).hi| ≤ δ + 1.79/2^23*real y := by
    have a := abs_add_le (dv X - erf (real y)) (-(dv (erfOf y) - erf (real y)))
    have b := abs_add_le (dv X - erf (real y) + -(dv (erfOf y) - erf (real y))) (-real X.lo)
    have c := abs_add_le (dv X - erf (real y) + -(dv (erfOf y) - erf (real y)) + -real X.lo) (-real (neg2 (erfOf y)).lo)
    have v3' : real (neg2 (erfOf y)).hi + real (neg2 (erfOf y)).lo = -dv (erfOf y) := v3
    rw [show dv X - erf (real y) + -(dv (erfOf y) - erf (real y)) + -real X.lo + -real (neg2 (erfOf y)).lo =
      real X.hi + real (neg2 (erfOf y)).hi by
        have : dv X = real X.hi + real X.lo := rfl
        linarith] at c
    rw [abs_neg] at a b c
    rw [← hδ] at a
    linarith
  have F4 := add_small FX F3 (by linarith) w1
  obtain ⟨-, E4⟩ := add_fit FX F3 (by linarith) (by linarith)
  rw [v3] at E4
  generalize asif_df_add X (neg2 (erfOf y)) = D at *
  have E5 : |dv D - (dv X - erf (real y))| ≤ 15.88/2^48*dv X := by
    have a := abs_add_le (dv D - (dv X + -dv (erfOf y))) (-(dv (erfOf y) - erf (real y)))
    rw [abs_neg, show dv D - (dv X + -dv (erfOf y)) + -(dv (erfOf y) - erf (real y)) = dv D - (dv X - erf (real y)) by ring] at a
    clear w1 F4 F3 FX Pl pX
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = 4.2*(δ+4.2/2^23*real y) := ⟨_, rfl⟩
  have F5 : Fit A D := F4.mono (by rw [hA]; linarith)
  have A0 : 1/2^40 ≤ A := by rw [hA]; linarith
  have A1 : A ≤ 1/2^14 := by rw [hA]; linarith
  -- The products.
  generalize (expSq y).1 = w at *
  generalize (expSq y).2 = k at *
  have G0 : 0 < G := by linarith
  have eG' : |dv w - G| ≤ 22/2^48*G := eG.trans (by gcongr; norm_num)
  have Fw : Fit (1.001*G) w := (Erf.Ok.fit oG).mono (by
    have := (parts_of oG).1
    have := Softsign.abs_near eG'
    rw [abs_of_pos G0] at this
    linarith)
  have GA0 : 0.98*(1/2^40) ≤ G*A := mul_le_mul g1 A0 (by positivity) G0.le
  have GA1 : G*A ≤ 2.02*(1/2^14) := mul_le_mul g2 A1 (by linarith [show (0:ℝ) < 1/2^40 by positivity]) (by norm_num)
  have sz : 1.001*G*A = 1.001*(G*A) := by ring
  obtain ⟨F6, E6⟩ := mul_fit Fw F5 (by rw [sz]; linarith) (by rw [sz]; linarith)
  rw [sz] at F6 E6
  have E6' : |dv (asif_df_mul w D) - G*(dv X - erf (real y))| ≤ G*(15.88/2^48*dv X) + 29/2^48*(G*A) := by
    have a := abs_add_le (dv (asif_df_mul w D) - dv w*dv D) ((dv w - G)*dv D)
    have b := abs_add_le (dv (asif_df_mul w D) - dv w*dv D + (dv w - G)*dv D) (G*(dv D - (dv X - erf (real y))))
    rw [show dv (asif_df_mul w D) - dv w*dv D + (dv w - G)*dv D + G*(dv D - (dv X - erf (real y))) =
      dv (asif_df_mul w D) - G*(dv X - erf (real y)) by ring] at b
    have c : |(dv w - G)*dv D| ≤ 22/2^48*G*((1+1/2^23)*A) := by
      rw [abs_mul]; exact mul_le_mul eG' F5.size.1 (abs_nonneg _) (by positivity)
    have d : |G*(dv D - (dv X - erf (real y)))| ≤ G*(15.88/2^48*dv X) := by
      rw [abs_mul, abs_of_pos G0]; gcongr
    rw [show 22/2^48*G*((1+1/2^23)*A) = 22/2^48*(1+1/2^23)*(G*A) by ring] at c
    generalize G*(15.88/2^48*dv X) = Q at *
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  obtain ⟨F7, E7⟩ := half_mul (F6.mono (show _ ≤ 1.002*(G*A) by linarith)) E6' (by linarith)
    (by linarith)
  generalize asif_df_mul halfSpi (asif_df_mul w D) = d at *
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  obtain ⟨lo, hi⟩ : (-2:ℤ) < k.toInt ∧ k.toInt < 2 := by
    refine pow_range ?_ ?_
    · by_contra n
      have : G*2^k.toInt ≤ 2.02*2^(-2:ℤ) := mul_le_mul g2 (not_lt.mp n) K0.le (by norm_num)
      rw [← hG] at this
      linarith
    · by_contra n
      have : 0.98*2^(2:ℤ) ≤ G*2^k.toInt := mul_le_mul g1 (not_lt.mp n) (by positivity) G0.le
      rw [← hG] at this
      linarith
  obtain ⟨K, hK⟩ : ∃ K, (2:ℝ)^k.toInt = K := ⟨_, rfl⟩
  rw [hK] at hG K0
  obtain ⟨F8, E8⟩ := lift_fit F7 (by linarith) (by omega) (by omega) hK
  have eZ : G*A*K = exp (real y^2)*A := by rw [hG]; ring
  have ZA : exp (real y^2)*A ≤ 6.03/2^18*real y := by
    have : exp (real y^2)*A = 4.2*(exp (real y^2)*δ) + 4.2*4.2/2^23*(exp (real y^2)*real y) := by rw [hA]; ring
    have : exp (real y^2)*real y ≤ 2.25*real y := by gcongr
    linarith
  have s1 := half_near.2.2.2.2.1
  have s2 := half_near.2.2.2.2.2
  refine ⟨F8.mono ?_, ?_⟩
  · rw [show 0.88631*(1.002*(G*A))*K = 0.88631*1.002*(G*A*K) by ring, eZ]
    linarith
  · have t := abs_add_le (dv (lift d k) - dv d*K) ((dv d - √π/2*(G*(dv X - erf (real y))))*K)
    rw [show dv (lift d k) - dv d*K + (dv d - √π/2*(G*(dv X - erf (real y))))*K = dv (lift d k) - √π/2*exp (real y^2)*(dv X - erf (real y)) by
      rw [hG]; ring] at t
    have a : |(dv d - √π/2*(G*(dv X - erf (real y))))*K| ≤ (√π/2*(G*(15.88/2^48*dv X) + 29/2^48*(G*A)) + 8/2^48*(1.002*(G*A)))*K := by
      rw [abs_mul, abs_of_pos K0]; gcongr
    rw [show (√π/2*(G*(15.88/2^48*dv X) + 29/2^48*(G*A)) + 8/2^48*(1.002*(G*A)))*K =
      15.88/2^48*(√π/2*(G*K)*dv X) + (√π/2*29+8*1.002)/2^48*(G*A*K) by ring, eZ, ← hG] at a
    have b : (√π/2*29+8*1.002)/2^48*(exp (real y^2)*A) ≤ (0.8863*29+8*1.002)/2^48*(6.03/2^18*real y) := by gcongr
    have c : 0.886*1*(0.51*real y) ≤ √π/2*exp (real y^2)*dv X := by gcongr
    generalize √π/2*exp (real y^2)*dv X = S at *
    norm_num [-abs_mul, -abs_nonneg] at *; linarith

/-- **The value of the center** is close to the inverse. -/
theorem center_code (o : Ok X) (x0 : 1/2^13 ≤ real X.hi) (x1 : real X.hi ≤ 3/4) {G : ℝ} (hG : erf G = dv X) :
    Nearest (dv (center X)) (fadd (center X).hi (center X).lo) ∧ Ok (center X) ∧ 0 < G ∧ G ≤ 17/20 ∧
      |dv (center X) - G| ≤ 18/2^48*(√π/2*exp (G^2)*dv X) := by
  have hp : 0 < real X.hi := lt_of_lt_of_le (by positivity) x0
  have small := o.small
  rw [abs_of_pos hp] at small
  have dX : dv X = real X.hi + real X.lo := rfl
  obtain ⟨fy, G0, G1, lo, hi, near⟩ := start_mid o.hi x0 x1 (X := dv X) (by
    rw [dX, add_sub_cancel_left]; linarith) hG
  have sm := abs_le.mp small
  have G2 : G ≤ 17/20 := by
    refine Erf.erf_strictMono.le_iff_le.mp ?_
    have a := erf_mid.1
    have b := erf_rise (a := 51/64) (b := 17/20) (by norm_num) (by norm_num) (by norm_num)
    rw [hG]; linarith
  unfold AsIf.ErfInv.center
  generalize midStart X.hi = y at *
  have n1 := abs_le.mp near
  have y0 : 1/2^15 ≤ real y := by linarith
  have yp : 0 < real y := lt_of_lt_of_le (by positivity) y0
  have y1 : real y ≤ 9/10 := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = |G - real y| := ⟨_, rfl⟩
  rw [abs_sub_comm, ← hδ] at near
  have δ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  obtain ⟨H1, H2⟩ := halley_near (y := real y) (z := G) yp.le (by
    rw [← hδ]
    calc δ*(2*real y+1) ≤ (17/20/2^18)*(2*(9/10)+1) := by gcongr; exact near.trans (by gcongr)
      _ ≤ _ := by norm_num)
  rw [← hδ] at H1 H2
  have ce : corr (real y) G = √π/2*exp (real y^2)*(dv X - erf (real y)) := by unfold corr; rw [hG]
  generalize hc : corr (real y) G = c at *
  have ca : |c| ≤ (1+1/2^9)*δ := by
    have := Softsign.abs_near H2
    rw [← hδ] at this; linarith
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have hD : exp (real y^2)*|dv X - erf (real y)| ≤ 1.14/2^18*real y := by
    have e : |c| = √π/2*(exp (real y^2)*|dv X - erf (real y)|) := by
      rw [ce, abs_mul, abs_of_pos (by have := exp_pos (real y^2); positivity)]; ring
    have p : 0.886*(exp (real y^2)*|dv X - erf (real y)|) ≤ |c| := by rw [e]; gcongr
    norm_num [-abs_mul] at *; linarith
  obtain ⟨X0, F, D⟩ := mid_near o fy y0 y1 hD
  rw [← ce] at D
  obtain ⟨N, oR, V⟩ := halley_code F fy (by linarith) (by linarith) D (by linarith)
  refine ⟨N, oR, G0, G2, ?_⟩
  generalize dv (halley (midD X y) y) = v at *
  have T := abs_add_le (v - (real y + (c + real y*c^2))) (-(G - (real y + (c + real y*c^2))))
  rw [abs_neg, show v - (real y + (c + real y*c^2)) + -(G - (real y + (c + real y*c^2))) = v - G by ring] at T
  have d3 : (4*real y^2+2*real y+1)*δ^3 ≤ (4*(9/10)^2+2*(9/10)+1)*(17/20)^2/2^54*G := by
    calc (4*real y^2+2*real y+1)*δ^3 ≤ (4*(9/10)^2+2*(9/10)+1)*(G/2^18)^3 := by gcongr
      _ = (4*(9/10)^2+2*(9/10)+1)*(G*G^2)/2^54 := by ring
      _ ≤ (4*(9/10)^2+2*(9/10)+1)*(G*(17/20)^2)/2^54 := by gcongr
      _ = _ := by ring
  -- `exp (y^2)` and `exp (G^2)`
  have ex : exp (real y^2) ≤ (1+1/2^12)*exp (G^2) := by
    have e0 := exp_pos (G^2)
    rcases le_total (real y) G with c | c
    · have : exp (real y^2) ≤ exp (G^2) := exp_le_exp.mpr (by gcongr)
      linarith
    · have := (exp_ratio (E := 1/2^18) c (by linarith) (by linarith) (by norm_num)).2
      linarith
  -- `G` in the scale of `erf`
  have Gx : G ≤ √π/2*exp (G^2)*dv X := by
    have a := erfc_move_low le_rfl G0.le
    unfold erfc at a
    rw [Erf.erf_zero, hG, _root_.sub_zero] at a
    have b : √π/2*exp (G^2)*(2/√π*exp (-G^2)*G) = G := by
      have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
      have e : exp (G^2)*exp (-G^2) = 1 := by rw [← exp_add]; simp
      calc √π/2*exp (G^2)*(2/√π*exp (-G^2)*G) = (exp (G^2)*exp (-G^2))*G := by field_simp
        _ = G := by rw [e, one_mul]
    have := exp_pos (G^2)
    calc G = _ := b.symm
      _ ≤ _ := by gcongr; linarith
  have Xp : 0 ≤ dv X := by linarith
  have S2 : √π/2*exp (real y^2)*dv X ≤ (1+1/2^12)*(√π/2*exp (G^2)*dv X) := by
    calc √π/2*exp (real y^2)*dv X ≤ √π/2*((1+1/2^12)*exp (G^2))*dv X := by gcongr
      _ = _ := by ring
  generalize √π/2*exp (real y^2)*dv X = S at *
  generalize √π/2*exp (G^2)*dv X = S' at *
  linarith

/-! ### Near the zero -/

/-- The inverse of `erf` has the series `√π/2*(x + π/12*x^3 + …)`. -/
theorem cubic_real {x G : ℝ} (x0 : 0 < x) (x1 : x ≤ 1.001/2^12) (hG : erf G = x) :
    0 < G ∧ G ≤ x ∧ |√π/2*x*(1+π/12*x^2) - G| ≤ 1.3/2^48*x := by
  have f1 := factor_ge
  have f2 := factor_le
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have sp : 0 < √π := sqrt_pos.mpr pi_pos
  have G0 : 0 < G := Erf.erf_strictMono.lt_iff_lt.mp (by rw [Erf.erf_zero, hG]; exact x0)
  obtain ⟨h, hh⟩ : ∃ h, h = √π/2 := ⟨_, rfl⟩
  have hs : π/12 = h^2/3 := by rw [hh, div_pow, sq_sqrt pi_pos.le]; ring
  have one : 2/√π*h = 1 := by rw [hh]; field_simp
  rw [hs, ← hh]
  rw [← hh] at s1 s2
  obtain ⟨w, hw⟩ : ∃ w, w = h*x := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 0.8863*x := by rw [hw]; gcongr
  have w2 : w ≤ 0.888/2^12 := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = w*(1+w^2/3) := ⟨_, rfl⟩
  have eY : h*x*(1+h^2/3*x^2) = Y := by rw [hY, hw]; ring
  rw [eY]
  have q0 : 0 ≤ w^2 := sq_nonneg _
  have q1 : w^2 ≤ (0.888/2^12)^2 := by gcongr
  have Y0 : 0 < Y := by rw [hY]; positivity
  have Y1 : Y ≤ 1.0001*w := by rw [hY]; nlinarith
  have near := Erf.macl_near 2 Y0.le
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ t in (0:ℝ)..Y, exp (-t^2) := ⟨_, rfl⟩
  have eJ : erf Y = 2/√π*J := by rw [hJ]; rfl
  rw [← hJ] at near
  have mac : Erf.macl 2 Y = Y - Y^3/3 := by
    simp only [Erf.macl, Nat.factorial]; push_cast; ring
  rw [mac] at near
  have near : |J - (Y - Y^3/3)| ≤ Y^5/10 := near.trans (le_of_eq (by simp only [Nat.factorial]; push_cast; ring))
  have pol : |Y - Y^3/3 - w| ≤ 0.35*w^5 := by
    have e : Y - Y^3/3 - w = -(w^5*(1/3 + w^2/9 + w^4/81)) := by rw [hY]; ring
    have w4 : w^4 ≤ (0.888/2^12)^4 := by gcongr
    rw [e, abs_neg, abs_of_nonneg (by positivity), mul_comm]
    gcongr
    linarith
  have Y5 : Y^5 ≤ 1.001*w^5 := by
    calc Y^5 ≤ (1.0001*w)^5 := by gcongr
      _ = 1.0001^5*w^5 := by ring
      _ ≤ _ := by gcongr; norm_num
  have w5 : w^5 ≤ (0.888/2^12)^4*w := by
    calc w^5 = w^4*w := by ring
      _ ≤ _ := by gcongr
  have d : |erf Y - erf G| ≤ 0.29/2^48*x := by
    have a := abs_add_le (J - (Y - Y^3/3)) (Y - Y^3/3 - w)
    rw [sub_add_sub_cancel] at a
    have e : erf Y - erf G = 2/√π*(J - w) := by
      rw [eJ, hG, hw]; linear_combination x*one
    rw [e, abs_mul, abs_of_pos factor_pos]
    have b : |J - w| ≤ 0.4502*((0.888/2^12)^4*w) := by linarith
    calc 2/√π*|J - w| ≤ 1.15*(0.4502*((0.888/2^12)^4*(0.8863*x))) := by
          refine mul_le_mul f2 (b.trans ?_) (abs_nonneg _) (by norm_num)
          gcongr
      _ ≤ _ := by
          rw [show 1.15*(0.4502*((0.888/2^12)^4*(0.8863*x))) = 1.15*(0.4502*((0.888/2^12)^4*0.8863))*x by ring]
          gcongr; norm_num
  have G1 : G ≤ 6/5 := by
    refine Erf.erf_strictMono.le_iff_le.mp ?_
    have := erf_top
    rw [hG]; linarith
  have Y2 : Y ≤ 6/5 := by linarith
  have fin : |Y - G| ≤ 1.16/2^48*x := by
    have d := abs_le.mp d
    rcases le_total Y G with c | c
    · have := erf_rise Y0.le c G1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have := erf_rise G0.le c Y2
      rw [abs_of_nonneg (by linarith)]; linarith
  have := abs_le.mp fin
  exact ⟨G0, by linarith, fin.trans (by gcongr; norm_num)⟩

theorem pos_word {a : W} (fa : finite a) (h : 0 < real a) : 0 < a.toNat ∧ a.toNat < 0x7f800000 ∧ val a = (value F.n a.toNat : ℤ) := by
  have v : 0 < val a := by
    unfold real at h
    have := (div_pos_iff_of_pos_right (show (0:ℝ) < 2^149 by positivity)).mp h
    exact_mod_cast this
  unfold finite at fa
  rw [F_sign, F_inf] at fa
  rw [val_signed] at v
  have s : ¬ 2^31 ≤ a.toNat := by
    intro s; rw [ite_eq_left s] at v; omega
  have e := val_signed a
  rw [ite_eq_right s, Nat.mod_eq_of_lt (by omega)] at e v
  refine ⟨?_, by omega, e⟩
  by_contra z
  have z : a.toNat = 0 := by omega
  rw [z, value_low (by norm_num)] at v
  exact absurd v (by norm_num)

/-- Comparisons of words are comparisons of positive numbers. -/
theorem ule_real {a b : W} (fa : finite a) (fb : finite b) (ha : 0 < real a) (hb : 0 < real b) :
    BitVec.ule a b = decide (real a ≤ real b) := by
  obtain ⟨-, -, va⟩ := pos_word fa ha
  obtain ⟨-, -, vb⟩ := pos_word fb hb
  change decide (a.toNat ≤ b.toNat) = _
  have e : a.toNat ≤ b.toNat ↔ real a ≤ real b := by
    unfold real
    rw [va, vb, div_le_div_iff_of_pos_right (by positivity), ← value_le]
    exact_mod_cast Iff.rfl
  simp only [e]
theorem ult_real {a b : W} (fa : finite a) (fb : finite b) (ha : 0 < real a) (hb : 0 < real b) :
    BitVec.ult a b = decide (real a < real b) := by
  have h := ule_real fb fa hb ha
  change decide (b.toNat ≤ a.toNat) = _ at h
  change decide (a.toNat < b.toNat) = _
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at h ⊢
  rw [← not_le, h, not_le]

/-- The cubic term of the code. `v` is near `√π/2*M` and `a` is near `x`. -/
theorem cubic_code {v : DF} {a : W} {M x : ℝ} (h : Fit (0.88632*M) v) (fa : finite a) (M0 : 1/2^25 ≤ M) (M1 : M ≤ 2) (x0 : 0 < x)
    (x1 : x ≤ 1.001/2^12) (ha : |real a - x| ≤ 1.001/2^24*x) (hv : |dv v - √π/2*M| ≤ 9.1/2^48*(√π/2*M)) :
    Fit (0.8864*M) (cubic v a) ∧ |dv (cubic v a) - √π/2*M*(1+π/12*x^2)| ≤ 13.8/2^48*(√π/2*M) ∧
      ((∃ x, Alg.Pair x v) → ∃ x, Alg.Pair x (cubic v a)) := by
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have M' : 0 < M := lt_of_lt_of_le (by positivity) M0
  have a' := abs_le.mp ha
  have b0 : 0 < real a := by linarith
  have b1 : real a ≤ (1+1.001/2^24)*x := by linarith
  have fw : finite 0x33000000#32 := by unfold finite; decide +kernel
  have rw' : real 0x33000000#32 = 1/2^25 := by unfold real; rw [show val 0x33000000#32 = 2^124 by decide +kernel]; norm_num
  have x2 : x^2 ≤ (1.001/2^12)^2 := by gcongr
  have x20 : 0 < x^2 := by positivity
  have hM : 0.886*M ≤ √π/2*M := by gcongr
  have hM' : √π/2*M ≤ 0.8863*M := by gcongr
  have ab : |real a| = real a := abs_of_pos b0
  obtain ⟨T, hT⟩ : ∃ T, T = π/12*x^2 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have T1 : T ≤ 0.2618*x^2 := by rw [hT]; gcongr; linarith
  rw [← hT]
  unfold cubic
  rw [ule_real fw fa (by rw [rw']; positivity) b0, rw']
  by_cases c : 1/2^25 ≤ real a
  · rw [decide_eq_true c, Bool.cond_true]
    have fc : finite 0x3e860a92#32 := by unfold finite; decide +kernel
    have rc : real 0x3e860a92#32 = 8784530/2^25 := by
      unfold real; rw [show val 0x3e860a92#32 = 8784530*2^124 by decide +kernel]; push_cast; norm_num
    have xl : 0.99/2^25 ≤ x := by linarith
    have xl : (0.99/2^25)^2 ≤ x^2 := by gcongr
    have a2 : real a*real a ≤ (1+2.01/2^24)*x^2 := by
      calc real a*real a ≤ ((1+1.001/2^24)*x)*((1+1.001/2^24)*x) := by gcongr
        _ = (1+1.001/2^24)^2*x^2 := by ring
        _ ≤ _ := by gcongr; norm_num
    have a3 : (1-2.01/2^24)*x^2 ≤ real a*real a := by
      have b2 : (1-1.001/2^24)*x ≤ real a := by linarith
      have b3 : 0 ≤ (1-1.001/2^24)*x := mul_nonneg (by norm_num) x0.le
      calc (1-2.01/2^24)*x^2 ≤ (1-1.001/2^24)^2*x^2 := by gcongr; norm_num
        _ = ((1-1.001/2^24)*x)*((1-1.001/2^24)*x) := by ring
        _ ≤ _ := mul_le_mul b2 b2 b3 b0.le
    have a0 : 0 ≤ real a*real a := by positivity
    obtain ⟨f1, e1⟩ := mul_real fa fa (by rw [abs_of_nonneg a0]; linarith)
    rw [abs_of_nonneg a0] at e1
    generalize fmul a a = q at *
    generalize real a*real a = s at *
    have e1 : |real q - x^2| ≤ 3.03/2^24*x^2 := by
      have e1 := abs_le.mp e1
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    have e1' := abs_le.mp e1
    have q0 : 0 ≤ real q := by linarith
    have m0 : |real q*real 0x3e860a92#32| = real q*(8784530/2^25) := by rw [rc, abs_of_nonneg (by positivity)]
    obtain ⟨f2, e2⟩ := mul_real f1 fc (by rw [m0]; linarith)
    rw [m0, rc] at e2
    generalize fmul q 0x3e860a92#32 = t at *
    have cT : |T - 8784530/2^25*x^2| ≤ 0.26/2^24*x^2 := by
      rw [hT, ← sub_mul, abs_mul, abs_of_pos x20]
      gcongr
      have p1 := pi_gt_d20
      have p2 := pi_lt_d20
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    have e3 : |real t - T| ≤ 1.34/2^48 := by
      have e2 := abs_le.mp e2
      have cT := abs_le.mp cT
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    have t1 : |real t| ≤ 1/2^25 := by
      have := abs_le.mp e3
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    obtain ⟨F1, E1⟩ := mulf_fit h f2 t1 (by linarith) (by linarith)
    generalize asif_df_mul_f v t = w at *
    obtain ⟨F2, E2⟩ := add_fit h F1 (by linarith) (by linarith)
    have P := Erf.add_pair h F1 (by linarith) (by
      have a := (abs_le.mp hv).1
      have b := (abs_le.mp F1.size.1).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      norm_num [-abs_mul, -abs_nonneg] at *; linarith)
    refine ⟨F2.mono (by linarith), ?_, fun _ => P⟩
    clear P
    generalize asif_df_add v w = r at *
    have hv' := Softsign.abs_near hv
    rw [abs_of_pos (show 0 < √π/2*M by positivity)] at hv'
    have k1 : |dv v*(real t - T)| ≤ 1.0001*(√π/2*M)*(1.34/2^48) := by
      rw [abs_mul]; exact mul_le_mul (by linarith) e3 (abs_nonneg _) (by positivity)
    have k2 : |(dv v - √π/2*M)*(1+T)| ≤ 9.1/2^48*(√π/2*M)*1.0001 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1+T by linarith)]
      exact mul_le_mul hv (by linarith) (by linarith) (by positivity)
    have t1 := abs_add_le (dv r - (dv v + dv w)) (dv w - dv v*real t)
    have t2 := abs_add_le (dv r - (dv v + dv w) + (dv w - dv v*real t)) (dv v*(real t - T))
    have t3 := abs_add_le (dv r - (dv v + dv w) + (dv w - dv v*real t) + dv v*(real t - T)) ((dv v - √π/2*M)*(1+T))
    rw [show dv r - (dv v + dv w) + (dv w - dv v*real t) + dv v*(real t - T) + (dv v - √π/2*M)*(1+T) = dv r - √π/2*M*(1+T) by ring] at t3
    generalize √π/2*M = S at *
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  · rw [decide_eq_false c, Bool.cond_false]
    have c := not_le.mp c
    have xu : x ≤ 1.001/2^25 := by linarith
    have x2 : x^2 ≤ (1.001/2^25)^2 := by gcongr
    refine ⟨h.mono (by gcongr; norm_num), ?_, id⟩
    have T2 : T ≤ 0.07/2^48 := by linarith
    have t := abs_add_le (dv v - √π/2*M) (-(√π/2*M*T))
    have k : √π/2*M*T ≤ √π/2*M*(0.07/2^48) := by gcongr
    rw [show dv v - √π/2*M + -(√π/2*M*T) = dv v - √π/2*M*(1+T) by ring, abs_neg, abs_of_nonneg (show 0 ≤ √π/2*M*T by positivity)] at t
    generalize √π/2*M = S at *
    norm_num [-abs_mul, -abs_nonneg] at *; linarith

/-- **The value of the center** for every pair, also one near 0. -/
theorem any_code (o : Ok X) (x0 : 1/2^25 ≤ dv X) (x1 : real X.hi ≤ 3/4) {G : ℝ} (hG : erf G = dv X) :
    Nearest (dv (centerAny X)) (fadd (centerAny X).hi (centerAny X).lo) ∧ 0 < G ∧ G ≤ 17/20 ∧
      |dv (centerAny X) - G| ≤ 18/2^48*(√π/2*exp (G^2)*dv X) ∧ ∃ A, Fit A (centerAny X) ∧ A ≤ 1.002*G := by
  have Xp : 0 < dv X := lt_of_lt_of_le (by positivity) x0
  have small := o.small
  have big := (parts_of o).1
  rw [abs_of_pos Xp] at big
  have dX : dv X = real X.hi + real X.lo := rfl
  have hp : 0 < real X.hi := by
    by_contra n
    have n := not_lt.mp n
    rw [abs_of_nonpos n] at small
    have := (abs_le.mp small).2
    linarith
  rw [abs_of_pos hp] at small big
  have sm := abs_le.mp small
  have fw : finite 0x39800000#32 := by unfold finite; decide +kernel
  have rw' : real 0x39800000#32 = 1/2^12 := by unfold real; rw [show val 0x39800000#32 = 2^137 by decide +kernel]; norm_num
  unfold centerAny
  rw [ult_real o.hi fw hp (by rw [rw']; positivity), rw']
  by_cases c : real X.hi < 1/2^12
  · rw [decide_eq_true c, Bool.cond_true]
    have x1 : dv X ≤ 1.001/2^12 := by linarith
    obtain ⟨G0, G1, near⟩ := cubic_real Xp x1 hG
    have FX : Fit (1.000001*dv X) X := (Erf.Ok.fit o).mono (by rw [abs_of_pos hp]; linarith)
    obtain ⟨-, -, hf, he, s1, s2⟩ := half_near
    obtain ⟨F1, E1⟩ := mul_fit hf FX (by linarith) (by linarith)
    have E2 : |dv (asif_df_mul halfSpi X) - √π/2*dv X| ≤ 9.1/2^48*(√π/2*dv X) := by
      have t := abs_add_le (dv (asif_df_mul halfSpi X) - dv halfSpi*dv X) ((dv halfSpi - √π/2)*dv X)
      rw [show dv (asif_df_mul halfSpi X) - dv halfSpi*dv X + (dv halfSpi - √π/2)*dv X = dv (asif_df_mul halfSpi X) - √π/2*dv X by ring] at t
      have a : |(dv halfSpi - √π/2)*dv X| ≤ 1/2^50*dv X := by rw [abs_mul, abs_of_pos Xp]; gcongr
      have b : 0.886*dv X ≤ √π/2*dv X := by gcongr
      generalize √π/2*dv X = S at *
      norm_num [-abs_mul, -abs_nonneg] at *; linarith
    obtain ⟨F3, E3, -⟩ := cubic_code (F1.mono (by linarith)) o.hi x0 (by linarith) Xp x1
      (by rw [dX, sub_add_cancel_left, abs_neg]; linarith) E2
    generalize cubic (asif_df_mul halfSpi X) X.hi = r at *
    have b : 0.886*dv X ≤ √π/2*dv X := by gcongr
    have sq0 : 0 ≤ π/12*dv X^2 := by have := pi_pos; positivity
    have b' : √π/2*dv X ≤ √π/2*dv X*(1+π/12*dv X^2) := by
      have : 0 ≤ √π/2*dv X*(π/12*dv X^2) := by positivity
      linarith
    have e := one_le_exp (sq_nonneg G)
    have b2 : √π/2*dv X ≤ √π/2*exp (G^2)*dv X := by
      calc √π/2*dv X = √π/2*1*dv X := by ring
        _ ≤ _ := by gcongr
    refine ⟨Erff.sum_nearest F3.hi F3.lo ?_, G0, by linarith, ?_, _, F3, ?_⟩
    · have E3 := abs_le.mp E3
      norm_num [-abs_mul, -abs_nonneg] at *; linarith
    · have t := abs_add_le (dv r - √π/2*dv X*(1+π/12*dv X^2)) (√π/2*dv X*(1+π/12*dv X^2) - G)
      rw [sub_add_sub_cancel] at t
      generalize √π/2*dv X*(1+π/12*dv X^2) = Q at *
      generalize √π/2*exp (G^2)*dv X = S' at *
      generalize √π/2*dv X = S at *
      norm_num [-abs_mul, -abs_nonneg] at *; linarith
    · have near := (abs_le.mp near).2
      generalize √π/2*dv X*(1+π/12*dv X^2) = Q at *
      norm_num [-abs_mul, -abs_nonneg] at *; linarith
  · rw [decide_eq_false c, Bool.cond_false]
    have c := not_lt.mp c
    obtain ⟨a, ok, G0, G1, near⟩ := center_code o (by linarith) x1 hG
    refine ⟨a, G0, G1, near, _, Erf.Ok.fit ok, (parts_of ok).1.trans ?_⟩
    have up := erf_le G0.le
    rw [hG] at up
    have ex : exp (G^2) ≤ 2.72 := by
      have a : exp (G^2) ≤ exp 1 := exp_le_exp.mpr (by nlinarith)
      have := exp_one_lt_d9
      linarith
    have S : √π/2*exp (G^2)*dv X ≤ 0.8863*2.72*(1.15*G) := by
      obtain ⟨-, -, -, -, s1, s2⟩ := half_near
      gcongr
    have near := abs_le.mp near
    have v : |dv (center X)| ≤ (1+1/2^30)*G := by
      rw [abs_le]; constructor <;> norm_num at * <;> linarith
    calc (1+1/2^23) * |dv (center X)| ≤ (1+1/2^23)*((1+1/2^30)*G) := by gcongr
      _ = (1+1/2^23)*(1+1/2^30)*G := by ring
      _ ≤ _ := by gcongr; norm_num

end ErfInv
end AsIfReal
