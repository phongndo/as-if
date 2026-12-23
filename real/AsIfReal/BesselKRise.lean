import AsIfReal.BesselKBelow
import AsIfReal.StirlingPairs
import AsIf.MathCore.BesselKSeries1

/-!
`K_1` and `e^x*K_1` below 2: the errors of the code, and the inputs below `2^-27`, where the results are those of `1/x` and `1/x+1`.
-/

namespace AsIfReal.BesselK
open Real Set AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.Sweep (forceNat_eq)
open AsIf.BesselI (evalT nearArg U04)
open AsIfReal.BesselI (fit_ok fit_mono fit_dv real_of_val ok_word near_arg near_table)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### `x*K_1 x` -/

theorem xK1_anti {x y : ℝ} (hx : 0 < x) (xy : x ≤ y) : y*besselK 1 y ≤ x*besselK 1 x := by
  have d {z : ℝ} (hz : 0 < z) : HasDerivAt (fun z => z*besselK 1 z) (-(z*besselK 0 z)) z :=
    ((hasDerivAt_id z).mul (hasDerivAt_K1 hz)).congr_deriv (by simp only [id]; field_simp; ring)
  have a : AntitoneOn (fun z => z*besselK 1 z) (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x) (fun z hz => (d (hx.trans_le hz)).continuousAt.continuousWithinAt)
      (fun z hz => ?_) (fun z hz => ?_)
    · rw [interior_Ici] at hz
      exact (d (hx.trans hz)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hz
      have z0 : 0 < z := hx.trans hz
      rw [(d z0).deriv, neg_nonpos]
      exact mul_nonneg z0.le (K0_pos z0).le
  exact a (mem_Ici.mpr le_rfl) (mem_Ici.mpr xy) xy

theorem xK1_le {x : ℝ} (hx : 0 < x) : x*besselK 1 x ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε e0 => ?_
  have z0 : 0 < min x ε := lt_min hx e0
  refine (xK1_anti z0 (min_le_left _ _)).trans ?_
  have h := mul_le_mul_of_nonneg_left (K1_near z0).2 z0.le
  rw [mul_add, mul_div_cancel₀ _ z0.ne', mul_one] at h
  have : exp (-min x ε) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith [min_le_right x ε]

/-! ### The series -/

theorem cr1_small : Small cr1 6 := fun k => by
  have p := fact_pos k
  have q := one_le_fact k
  have k1 : (0:ℝ) < k+1 := by positivity
  have c := cK_small
  have ⟨h1, h2⟩ := har_bounds (k+1)
  push_cast at h2
  unfold cr1
  have n : |1/((k:ℝ)+1) - 2*cK - 2*har (k+1)| ≤ 6*(k+1) := by
    have i0 : 0 < 1/((k:ℝ)+1) := by positivity
    have i1 : 1/((k:ℝ)+1) ≤ 1 := by rw [div_le_one k1]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    obtain ⟨c1, c2⟩ := abs_le.mp c
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_le]; constructor <;> linarith
  rw [abs_div, abs_of_pos (show (0:ℝ) < (k+1)*(k.factorial:ℝ)^2 by positivity), div_le_div_iff₀ (by positivity) p]
  calc _ ≤ 6*((k:ℝ)+1)*k.factorial := mul_le_mul_of_nonneg_right n p.le
    _ ≤ 6*((k:ℝ)+1)*k.factorial*k.factorial := le_mul_of_one_le_right (by positivity) q
    _ = _ := by ring

theorem coef1_diff (k : ℕ) : cr1 k/4 - (coef1 eulerQ k : ℝ) = (cK - (eulerQ : ℚ))*(-(1/2)/((k+1)*(k.factorial:ℝ)^2)) := by
  have p := fact_pos k
  have k1 : (0:ℝ) < k+1 := by positivity
  unfold coef1 cr1; rw [fact_eq]; push_cast; rw [harQ_real]; field_simp; ring

theorem ser1_near {z : ℝ} (hz : |z| ≤ 1) : |ser cr1 z/4 - ev low1 z/2^130| ≤ 1/2^57 := by
  have a := floors_sound low1_ok hz
  rw [show low1.length = 22 by decide] at a
  have b := ser_near cr1_small 22 hz
  have F2 : (6:ℝ)*(3/((22 : ℕ).factorial:ℝ)) ≤ 6*(1/2^68) := mul_le_mul_of_nonneg_left fact22 (by norm_num)
  have b := b.trans F2
  have c : |∑ k ∈ Finset.range 22, cr1 k/4*z^k - ∑ k ∈ Finset.range 22, (coef1 eulerQ k : ℝ)*z^k| ≤ 22/2^63 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have t (k : ℕ) (_ : k ∈ Finset.range 22) : |cr1 k/4*z^k - (coef1 eulerQ k : ℝ)*z^k| ≤ 1/2^63 := by
      have p : |z^k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
      have q : |-(1/2)/(((k:ℝ)+1)*(k.factorial:ℝ)^2)| ≤ 1 := by
        have f := one_le_fact k
        have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
        have s : (1:ℝ) ≤ (k.factorial:ℝ)^2 := one_le_pow₀ f
        have d : (1:ℝ) ≤ ((k:ℝ)+1)*(k.factorial:ℝ)^2 := by nlinarith
        rw [abs_div, abs_of_pos (show (0:ℝ) < ((k:ℝ)+1)*(k.factorial:ℝ)^2 by linarith), div_le_one (by linarith), abs_neg, abs_of_pos (by norm_num)]
        linarith
      rw [← sub_mul, coef1_diff]
      exact (mul_le_abs (mul_le_abs cK_near q) p).trans (by rw [mul_one, mul_one])
    refine (Finset.sum_le_sum t).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have e : ∑ k ∈ Finset.range 22, cr1 k/4*z^k = (∑ k ∈ Finset.range 22, cr1 k*z^k)/4 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e] at c
  generalize ∑ k ∈ Finset.range 22, cr1 k*z^k = s at *
  generalize ∑ k ∈ Finset.range 22, (coef1 eulerQ k : ℝ)*z^k = t at *
  generalize ev low1 z/2^130 = w at *
  obtain ⟨a1, a2⟩ := abs_le.mp a
  obtain ⟨b1, b2⟩ := abs_le.mp b
  obtain ⟨c1, c2⟩ := abs_le.mp c
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- The polynomial `R1` in `u = x²/2-1`. -/
theorem rise_table {u : ℝ} (hu : |u| ≤ 1) : |Erf.poly R1 u - ser cr1 ((u+1)/2)/4| ≤ 1/4/2^48 := by
  have a := BesselI.seriesOk_sound table_R1 hu
  have b := ev_zoom 1 1 low1 hu
  rw [show low1.length = 22 by decide, pow_one, Int.cast_one] at b
  obtain ⟨u1, u2⟩ := abs_le.mp hu
  have c := ser1_near (z := (u+1)/2) (by rw [abs_le]; constructor <;> linarith)
  have d : ((3*2^101/100 : ℕ) : ℝ) ≤ 3*2^101/100 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 3*2^101) (n := 100)
  generalize ev (zoom 1 1 low1) u = z0 at *
  generalize ev low1 ((u+1)/2) = z1 at *
  generalize ((3*2^101/100 : ℕ) : ℝ) = n0 at *
  obtain ⟨a, a'⟩ := abs_le.mp a
  obtain ⟨b, b'⟩ := abs_le.mp b
  obtain ⟨c, c'⟩ := abs_le.mp c
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-! ### The sum -/

/-- `1/x - Λ*x*ι + x*ρ` from pairs for `1/x`, `-Λ`, `ι` and `ρ`. The sizes and errors are those of `x` times the terms. -/
theorem rise_join {D l i q : DF} {a : BitVec 32} {b X Λ L ι ρ A E F G e1 e2 : ℝ} (fa : finite a) (x0 : 1/2^27 ≤ real a)
    (hb : real a*b = 1) (hX : real a ≤ X) (X2 : X ≤ 2) (hD : Fit ((1+1/2^17)*b) D) (eD : |dv D - b| ≤ 7.04/2^48*b)
    (hl : Fit A l) (el : |dv l + Λ| ≤ E/2^48) (Λ0 : 0 ≤ Λ) (ΛL : Λ ≤ L) (hi : Fit F i) (ei : |dv i - ι| ≤ e1/2^48)
    (hq : Fit G q) (eq : |dv q - ρ| ≤ e2/2^48) (A0 : 1/2^10 ≤ A) (A1 : A ≤ 2^10) (F0 : 1/16 ≤ F) (F1 : F ≤ 3) (G0 : 1/2^10 ≤ G) (G1 : G ≤ 3)
    {P Q S T : ℝ} (hP : P = X^2*((97/16*A+E)*(F*(1+1/2^17)) + L*(e1+2.02*F))) (hQ : Q = X^2*(e2+2.02*G))
    (hS : S = 1+1/2^17 + X^2*(A*F*(1+1/2^17))) (hT : T = S*(1+1/2^17) + X^2*(G*(1+1/2^17))) :
    |dv (asif_df_add (asif_df_add D (asif_df_mul l (asif_df_mul_f i a))) (asif_df_mul_f q a)) - (b - Λ*(real a*ι) + real a*ρ)| ≤
      (7.04 + P + Q + 193/64*(S+T))*b/2^48 ∧
    Fit ((|b - Λ*(real a*ι) + real a*ρ| + (7.04 + P + Q + 193/64*S)*b/2^48)*(1+1/2^20) + T*b/2^10)
      (asif_df_add (asif_df_add D (asif_df_mul l (asif_df_mul_f i a))) (asif_df_mul_f q a)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = real a := ⟨_, rfl⟩
  rw [← hx] at x0 hb hX ⊢
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have bp : 0 < b := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos xp.le (not_lt.mp h)
    linarith
  have ax : |real a| ≤ x := by rw [← hx, abs_of_pos xp]
  have b27 : b ≤ 2^27 := by
    have : 1/2^27*b ≤ x*b := mul_le_mul_of_nonneg_right x0 bp.le
    rw [hb] at this; norm_num at *; linarith
  have b1 : 1/2 ≤ b := by
    have : x*b ≤ 2*b := mul_le_mul_of_nonneg_right (hX.trans X2) bp.le
    linarith
  have up {c : ℝ} (c0 : 0 ≤ c) : c*x ≤ X^2*c*b := by
    calc c*x = c*x*(x*b) := by rw [hb, mul_one]
      _ = x^2*c*b := by ring
      _ ≤ _ := by gcongr
  have X4 : X^2 ≤ 4 := by nlinarith
  have X0 : 0 < X := xp.trans_le hX
  have A00 : 0 < A := lt_of_lt_of_le (by positivity) A0
  have F00 : 0 < F := by linarith
  have G00 : 0 < G := lt_of_lt_of_le (by positivity) G0
  have E0 : 0 ≤ E := by have := (abs_nonneg _).trans el; rwa [le_div_iff₀ (by positivity), zero_mul] at this
  have e10 : 0 ≤ e1 := by have := (abs_nonneg _).trans ei; rwa [le_div_iff₀ (by positivity), zero_mul] at this
  have e20 : 0 ≤ e2 := by have := (abs_nonneg _).trans eq; rwa [le_div_iff₀ (by positivity), zero_mul] at this
  have L0 : 0 ≤ L := Λ0.trans ΛL
  have x2 : x ≤ 2 := hX.trans X2
  -- The products with `x`.
  have fx0 : 1/2^31 ≤ F*x := by
    calc (1:ℝ)/2^31 = 1/16*(1/2^27) := by norm_num
      _ ≤ _ := by gcongr
  have fx1 : F*x ≤ 6 := by
    calc F*x ≤ 3*2 := by gcongr
      _ = _ := by norm_num
  have gx0 : 1/2^37 ≤ G*x := by
    calc (1:ℝ)/2^37 = 1/2^10*(1/2^27) := by norm_num
      _ ≤ _ := by gcongr
  have gx1 : G*x ≤ 6 := by
    calc G*x ≤ 3*2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨I, eI⟩ := mulf_fit hi fa ax (le_trans (by norm_num) fx0) (fx1.trans (by norm_num))
  obtain ⟨R, eR⟩ := mulf_fit hq fa ax (le_trans (by norm_num) gx0) (gx1.trans (by norm_num))
  rw [← hx] at eI eR
  generalize asif_df_mul_f i a = i1 at *
  generalize asif_df_mul_f q a = r1 at *
  have eI : |dv i1 - x*ι| ≤ (e1+2.02*F)/2^48*x := by
    have t := abs_add_le (dv i1 - dv i*x) ((dv i - ι)*x)
    rw [show dv i1 - dv i*x + (dv i - ι)*x = dv i1 - x*ι by ring] at t
    have m := mul_le_abs ei (le_of_eq (abs_of_pos xp))
    calc _ ≤ (2+1/2^6)/2^48*(F*x) + e1/2^48*x := by linarith
      _ ≤ 2.02/2^48*(F*x) + e1/2^48*x := by gcongr; norm_num
      _ = _ := by ring
  have eR : |dv r1 - x*ρ| ≤ Q*b/2^48 := by
    have t := abs_add_le (dv r1 - dv q*x) ((dv q - ρ)*x)
    rw [show dv r1 - dv q*x + (dv q - ρ)*x = dv r1 - x*ρ by ring] at t
    have m := mul_le_abs eq (le_of_eq (abs_of_pos xp))
    calc _ ≤ (2+1/2^6)/2^48*(G*x) + e2/2^48*x := by linarith
      _ ≤ 2.02/2^48*(G*x) + e2/2^48*x := by gcongr; norm_num
      _ = (e2+2.02*G)*x/2^48 := by ring
      _ ≤ X^2*(e2+2.02*G)*b/2^48 := div_le_div_of_nonneg_right (up (by positivity)) (by positivity)
      _ = _ := by rw [hQ]
  -- The product with the logarithm.
  have ai0 : 1/2^41 ≤ A*(F*x*(1+1/2^19)) := by
    calc (1:ℝ)/2^41 = 1/2^10*(1/2^31*1) := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have ai1 : A*(F*x*(1+1/2^19)) ≤ 2^14 := by
    calc A*(F*x*(1+1/2^19)) ≤ 2^10*(6*2) := by gcongr; norm_num
      _ ≤ _ := by norm_num
  obtain ⟨M, eM⟩ := mul_fit hl I (le_trans (by norm_num) ai0) (ai1.trans (by norm_num))
  have w2 : ((1:ℝ)+1/2^19)*(1+1/2^19) ≤ 1+1/2^17 := by norm_num
  have M : Fit (X^2*(A*F*(1+1/2^17))*b) (asif_df_mul l i1) := by
    refine fit_mono M ?_
    calc A*(F*x*(1+1/2^19))*(1+1/2^19) = A*F*((1+1/2^19)*(1+1/2^19))*x := by ring
      _ ≤ A*F*(1+1/2^17)*x := by gcongr
      _ ≤ _ := up (by positivity)
  have eM : |dv (asif_df_mul l i1) + Λ*(x*ι)| ≤ P*b/2^48 := by
    have b1 := fit_dv I
    have k := mul_le_abs el b1
    have m := mul_le_abs (abs_of_nonneg Λ0).le eI
    have t1 := abs_sub ((dv l + Λ)*dv i1) (Λ*(dv i1 - x*ι))
    rw [show (dv l + Λ)*dv i1 - Λ*(dv i1 - x*ι) = dv l*dv i1 + Λ*(x*ι) by ring] at t1
    have t2 := abs_add_le (dv (asif_df_mul l i1) - dv l*dv i1) (dv l*dv i1 + Λ*(x*ι))
    rw [show dv (asif_df_mul l i1) - dv l*dv i1 + (dv l*dv i1 + Λ*(x*ι)) = dv (asif_df_mul l i1) + Λ*(x*ι) by ring] at t2
    have w3 : ((1:ℝ)+1/2^23)*(1+1/2^19) ≤ 1+1/2^17 := by norm_num
    calc _ ≤ (6+1/2^4)/2^48*(A*(F*x*(1+1/2^19))) + (E/2^48*((1+1/2^23)*(F*x*(1+1/2^19))) + Λ*((e1+2.02*F)/2^48*x)) := by linarith
      _ = ((6+1/2^4)*A*F*(1+1/2^19)*x + (E*F*((1+1/2^23)*(1+1/2^19))*x + Λ*(e1+2.02*F)*x))/2^48 := by ring
      _ ≤ ((6+1/2^4)*A*F*(1+1/2^17)*x + (E*F*(1+1/2^17)*x + L*(e1+2.02*F)*x))/2^48 := by gcongr <;> norm_num
      _ = ((97/16*A+E)*(F*(1+1/2^17)) + L*(e1+2.02*F))*x/2^48 := by ring
      _ ≤ X^2*((97/16*A+E)*(F*(1+1/2^17)) + L*(e1+2.02*F))*b/2^48 := div_le_div_of_nonneg_right (up (by positivity)) (by positivity)
      _ = _ := by rw [hP]
  generalize asif_df_mul l i1 = p at *
  -- The first sum.
  have af : A*F ≤ 2^12 := by
    calc A*F ≤ 2^10*3 := by gcongr
      _ ≤ _ := by norm_num
  have S0 : 1 ≤ S := by
    rw [hS]
    have : 0 ≤ X^2*(A*F*(1+1/2^17)) := by positivity
    linarith [show (0:ℝ) < 1/2^17 by positivity]
  have S1 : S ≤ 2^16 := by
    rw [hS]
    calc 1+1/2^17+X^2*(A*F*(1+1/2^17)) ≤ 1+1/2^17+4*(2^12*(1+1/2^17)) := by gcongr
      _ ≤ _ := by norm_num
  have T0 : 1 ≤ T := by
    rw [hT]
    have : 0 ≤ X^2*(G*(1+1/2^17)) := by positivity
    have : S*1 ≤ S*(1+1/2^17) := mul_le_mul_of_nonneg_left (by norm_num) (by linarith)
    linarith
  have T1 : T ≤ 2^17 := by
    rw [hT]
    calc S*(1+1/2^17)+X^2*(G*(1+1/2^17)) ≤ 2^16*(1+1/2^17)+4*(3*(1+1/2^17)) := by gcongr
      _ ≤ _ := by norm_num
  have es : (1+1/2^17)*b + X^2*(A*F*(1+1/2^17))*b = S*b := by rw [hS]; ring
  have sb0 : 1/2 ≤ S*b := by
    calc (1:ℝ)/2 = 1*(1/2) := by norm_num
      _ ≤ _ := by gcongr
  have sb1 : S*b ≤ 2^44 := by
    calc S*b ≤ 2^16*2^27 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨U, eU⟩ := add_fit hD M (by rw [es]; exact le_trans (by norm_num) sb0) (by rw [es]; exact sb1.trans (by norm_num))
  rw [es] at U eU
  have U : Fit (S*(1+1/2^17)*b) (asif_df_add D p) := by
    refine fit_mono U ?_
    calc S*b*(1+1/2^19) ≤ S*b*(1+1/2^17) := by gcongr <;> norm_num
      _ = _ := by ring
  have R : Fit (X^2*(G*(1+1/2^17))*b) r1 := by
    refine fit_mono R ?_
    calc G*x*(1+1/2^19) ≤ G*x*(1+1/2^17) := by gcongr <;> norm_num
      _ = G*(1+1/2^17)*x := by ring
      _ ≤ _ := up (by positivity)
  have et : S*(1+1/2^17)*b + X^2*(G*(1+1/2^17))*b = T*b := by rw [hT]; ring
  have tb0 : 1/2 ≤ T*b := by
    calc (1:ℝ)/2 = 1*(1/2) := by norm_num
      _ ≤ _ := by gcongr
  have tb1 : T*b ≤ 2^44 := by
    calc T*b ≤ 2^17*2^27 := by gcongr
      _ ≤ _ := by norm_num
  have lo : 1/2^60 ≤ S*(1+1/2^17)*b + X^2*(G*(1+1/2^17))*b := by rw [et]; exact le_trans (by norm_num) tb0
  have hi : S*(1+1/2^17)*b + X^2*(G*(1+1/2^17))*b ≤ 2^60 := by rw [et]; exact tb1.trans (by norm_num)
  have eW := (add_fit U R lo hi).2
  have W := add_size U R lo hi
  rw [et] at eW W
  have eU : |dv (asif_df_add D p) - (b - Λ*(x*ι))| ≤ (7.04 + P + 193/64*S)*b/2^48 := by
    have t1 := abs_add_le (dv D - b) (dv p + Λ*(x*ι))
    have t2 := abs_add_le (dv (asif_df_add D p) - (dv D + dv p)) (dv D - b + (dv p + Λ*(x*ι)))
    rw [show dv (asif_df_add D p) - (dv D + dv p) + (dv D - b + (dv p + Λ*(x*ι))) = dv (asif_df_add D p) - (b - Λ*(x*ι)) by ring] at t2
    calc _ ≤ (3+1/2^6)/2^48*(S*b) + (7.04/2^48*b + P*b/2^48) := by linarith
      _ = _ := by ring
  generalize asif_df_add D p = s at *
  have n : |dv s + dv r1 - (b - Λ*(x*ι) + x*ρ)| ≤ (7.04 + P + Q + 193/64*S)*b/2^48 := by
    have t := abs_add_le (dv s - (b - Λ*(x*ι))) (dv r1 - x*ρ)
    rw [show dv s - (b - Λ*(x*ι)) + (dv r1 - x*ρ) = dv s + dv r1 - (b - Λ*(x*ι) + x*ρ) by ring] at t
    calc _ ≤ (7.04 + P + 193/64*S)*b/2^48 + Q*b/2^48 := by linarith
      _ = _ := by ring
  constructor
  · have t := abs_add_le (dv (asif_df_add s r1) - (dv s + dv r1)) (dv s + dv r1 - (b - Λ*(x*ι) + x*ρ))
    rw [show dv (asif_df_add s r1) - (dv s + dv r1) + (dv s + dv r1 - (b - Λ*(x*ι) + x*ρ)) =
      dv (asif_df_add s r1) - (b - Λ*(x*ι) + x*ρ) by ring] at t
    calc _ ≤ (3+1/2^6)/2^48*(T*b) + (7.04 + P + Q + 193/64*S)*b/2^48 := by linarith
      _ = _ := by ring
  · refine fit_mono W ?_
    have := mul_le_mul_of_nonneg_right (abs_near n) (show (0:ℝ) ≤ 1+1/2^20 by norm_num)
    linarith

/-! ### The value on a range -/

/-- `1/a`. -/
theorem inverse_near {a : BitVec 32} (fa : finite a) (lo : 1/2^46 ≤ real a) (hi : real a ≤ 2^58) :
    Ok (inverse a) ∧ (∃ x, Pair x (inverse a)) ∧ |real a*dv (inverse a) - 1| ≤ 7.04/2^48 := by
  obtain ⟨f1, one⟩ := Hypot1.real_one
  obtain ⟨o1, d1⟩ := ok_word f1
  obtain ⟨o2, d2⟩ := ok_word fa
  obtain ⟨o, p, e⟩ := Stirling.df_div_low o1 o2 lo hi (by change 1/2^4 ≤ |real 0x3f800000#32|; rw [one, abs_one]; norm_num)
    (by change |real 0x3f800000#32| ≤ 4; rw [one, abs_one]; norm_num)
  rw [d1, d2] at e
  change |real a*dv (inverse a) - real 0x3f800000#32| ≤ (7/2^48+1/2^53)*|real 0x3f800000#32| at e
  rw [one, abs_one, mul_one] at e
  exact ⟨o, p, e.trans (by norm_num)⟩

theorem besselI_one (x : ℝ) : besselI 1 x = x*(BesselI.F 1 (x^2/4)/2) := by
  rw [BesselI.besselI_eq, pow_one]; ring

/-- The two polynomials on a range. -/
theorem rise_polys {z : Rise} {a : BitVec 32} (fa : finite a) (a0 : 1/2^40 ≤ real a) (a2 : real a ≤ 2) (z0 : (0:ℝ) ≤ z.x0)
    (lo : (z.x0:ℝ) ≤ real a) (hi : real a ≤ z.x1) (o1 : (riseI z).ok = true) (o2 : (riseR z).ok = true) :
    (Fit ((riseI z).fit : ℝ) (evalT U04 (nearArg a)) ∧ |dv (evalT U04 (nearArg a)) - BesselI.F 1 (real a^2/4)/2| ≤ (errI1 (riseI z) : ℝ)/2^48) ∧
    Fit ((riseR z).fit : ℝ) (evalT R1 (restArg a)) ∧ |dv (evalT R1 (restArg a)) - ser cr1 (real a^2/4)/4| ≤ (errR (riseR z) : ℝ)/2^48 := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  have s1 : (z.x0:ℝ)^2 ≤ real a^2 := by gcongr
  have s2 : real a^2 ≤ (z.x1:ℝ)^2 := by gcongr
  have s3 : real a^2 ≤ 4 := by nlinarith
  have s4 : 0 < real a^2 := by positivity
  constructor
  · obtain ⟨F, e⟩ := near_arg fa a0 (by linarith)
    obtain ⟨G, g, -⟩ := trail_value (T := U04) (P := z.x0^2/8-1-1/2^20) (Q := z.x1^2/8-1+1/2^20) (by decide) F
      (by push_cast; linarith) (by push_cast; linarith) e o1
    have t := (near_table (u := real a^2/8-1) (by rw [abs_le]; constructor <;> linarith)).2
    rw [show 2*(real a^2/8-1+1) = real a^2/4 by ring] at t
    refine ⟨G, ?_⟩
    have k := abs_add_le (dv (evalT U04 (nearArg a)) - Erf.poly U04 (real a^2/8-1)) (Erf.poly U04 (real a^2/8-1) - BesselI.F 1 (real a^2/4)/2)
    rw [show dv (evalT U04 (nearArg a)) - Erf.poly U04 (real a^2/8-1) + (Erf.poly U04 (real a^2/8-1) - BesselI.F 1 (real a^2/4)/2) =
      dv (evalT U04 (nearArg a)) - BesselI.F 1 (real a^2/4)/2 by ring] at k
    refine k.trans ((add_le_add g t).trans (le_of_eq ?_))
    unfold errI1 riseI; push_cast; ring
  · obtain ⟨F, e⟩ := rest_arg fa a0 a2
    obtain ⟨G, g, -⟩ := trail_value (T := R1) (P := z.x0^2/2-1-1/2^20) (Q := z.x1^2/2-1+1/2^20) (by decide) F
      (by push_cast; linarith) (by push_cast; linarith) e o2
    have t := rise_table (u := real a^2/2-1) (by rw [abs_le]; constructor <;> linarith)
    rw [show (real a^2/2-1+1)/2 = real a^2/4 by ring] at t
    refine ⟨G, ?_⟩
    have k := abs_add_le (dv (evalT R1 (restArg a)) - Erf.poly R1 (real a^2/2-1)) (Erf.poly R1 (real a^2/2-1) - ser cr1 (real a^2/4)/4)
    rw [show dv (evalT R1 (restArg a)) - Erf.poly R1 (real a^2/2-1) + (Erf.poly R1 (real a^2/2-1) - ser cr1 (real a^2/4)/4) =
      dv (evalT R1 (restArg a)) - ser cr1 (real a^2/4)/4 by ring] at k
    refine k.trans ((add_le_add g t).trans (le_of_eq ?_))
    unfold errR riseR; push_cast; ring

theorem rise_marks : value AsIf.EFT.Lane.F.n 0x32000000 = 2^122 ∧ value AsIf.EFT.Lane.F.n 0x26800000 = 2^99 ∧
    value AsIf.EFT.Lane.F.n 0x200000 = 2^21 := by decide +kernel

/-- The logarithm on a range. -/
theorem rise_log {z : Rise} {a : BitVec 32} (a0 : 0 < a.toNat) (a1 : a.toNat < 0x40000000) (h : Range z.r (real a))
    (lo : (z.x0:ℝ) ≤ real a) (za : (2:ℝ) ≤ 2^z.a*z.x0) :
    0 ≤ -log (real a/2) ∧ -log (real a/2) ≤ riseL z ∧ Fit ((riseA z : ℚ) : ℝ) (lnHalf a) ∧
      |dv (lnHalf a) + -log (real a/2)| ≤ (riseE z : ℝ)/2^48 := by
  have x0 : 0 < real a := lt_of_lt_of_le (by positivity) (word_low a0 (by omega))
  have x2 : real a < 2 := by
    have := (BesselI.real_ge (a := a) (by omega) (c := 0x40000000) (v := 2) (by decide +kernel)).not.mp (by omega)
    push_cast at this; exact not_le.mp this
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = -log (real a/2) := ⟨_, rfl⟩
  rw [← hΛ]
  have Λ0 : 0 ≤ Λ := by
    have := log_nonpos (by positivity : 0 ≤ real a/2) (by linarith)
    linarith
  have ΛL : Λ ≤ (riseL z : ℝ) := by
    have p2 : (0:ℝ) < 2^z.a := by positivity
    have : 1/2^z.a ≤ real a/2 := by
      rw [div_le_div_iff₀ p2 two_pos]
      have := mul_le_mul_of_nonneg_left lo p2.le
      linarith
    have := log_le_log (by positivity) this
    rw [one_div, log_inv, log_pow] at this
    have l2 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg z.a : (0:ℝ) ≤ z.a)
    have z0 : (0:ℝ) ≤ z.a := Nat.cast_nonneg _
    unfold riseL; push_cast; norm_num at *; linarith
  obtain ⟨F, e⟩ := ln_near a0 a1 h hΛ
  refine ⟨Λ0, ΛL, fit_mono F ?_, e.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  · have c : (0:ℝ) ≤ (lnA z.r).1 := by
      have : ∀ r < 3, 0 ≤ (lnA r).1 := by decide +kernel
      have r3 : z.r < 3 := by rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      exact_mod_cast this _ r3
    unfold riseA; push_cast
    have := mul_le_mul_of_nonneg_left ΛL c
    linarith
  · obtain ⟨-, v2, -, v4, -, v6⟩ := ln_values
    unfold riseE
    rcases h with ⟨r, -⟩ | ⟨r, -⟩ | ⟨r, -⟩ <;> rw [r]
    · rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
      have c : (0:ℝ) ≤ (lnE 0).1 := by rw [v2]; push_cast; positivity
      have := mul_le_mul_of_nonneg_left ΛL c
      push_cast; linarith
    · rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false, v4]; push_cast; linarith
    · rw [show Nat.beq 2 0 = false from rfl, Bool.cond_false, v6]; push_cast; linarith

/-- The error `δ` of the pair and the sizes `T` in the last sum. -/
theorem near1_value {z : Rise} (ok : riseOk z = true) {a : BitVec 32} (a1 : a.toNat < 0x40000000)
    (lo : (z.x0:ℝ) ≤ real a) (hi : real a ≤ z.x1) (h : Range z.r (real a)) (k : (z.k:ℝ)/2^20 ≤ real a*besselK 1 (real a)) (k0 : (0:ℝ) < z.k) :
    ∃ δ T : ℝ, 0 ≤ T ∧ T ≤ 300*besselK 1 (real a) ∧ δ ≤ 1000*besselK 1 (real a) ∧
      |dv (near1 a) - besselK 1 (real a)| ≤ δ/2^48 ∧ Fit (besselK 1 (real a)*(1+1/2^19) + T/2^10) (near1 a) ∧
      δ ≤ (z.kp-1/2)*besselK 1 (real a) ∧
      1.001*δ + 6.1*(T/2^10) ≤ (z.ks-1/2-6.11-cond (Nat.beq z.r 0) 22 27)*besselK 1 (real a) := by
  simp only [riseOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := ok
  have c1 : ((1/2^27 : ℚ) : ℝ) ≤ z.x0 := Rat.cast_le.mpr h1
  have c2 : (z.x1:ℝ) ≤ 2 := by exact_mod_cast h2
  have c3 : (2:ℝ) ≤ 2^z.a*z.x0 := by exact_mod_cast h3
  have c6 : ((1/2^10 : ℚ) : ℝ) ≤ riseA z := Rat.cast_le.mpr h6
  have c7 : (riseA z : ℝ) ≤ 2^10 := by exact_mod_cast h7
  have c8 : (0:ℝ) ≤ riseE z := by exact_mod_cast h8
  have c9 : ((1/16 : ℚ) : ℝ) ≤ (riseI z).fit := Rat.cast_le.mpr h9
  have c10 : ((riseI z).fit : ℝ) ≤ 3 := by exact_mod_cast h10
  have c11 : ((1/2^10 : ℚ) : ℝ) ≤ (riseR z).fit := Rat.cast_le.mpr h11
  have c12 : ((riseR z).fit : ℝ) ≤ 3 := by exact_mod_cast h12
  have c13 : ((riseT z (riseI z) (riseR z) : ℚ) : ℝ) ≤ ((300*(z.k/2^20) : ℚ) : ℝ) := Rat.cast_le.mpr h13
  have c14 : (z.kp:ℝ) ≤ 1000 := by exact_mod_cast h14
  have c15 : ((riseD z (riseI z) (riseR z) : ℚ) : ℝ) ≤ (((z.kp-1/2)*(z.k/2^20) : ℚ) : ℝ) := Rat.cast_le.mpr h15
  have c16 : 1001/1000*((riseD z (riseI z) (riseR z) : ℚ) : ℝ) + 61/10*(((riseT z (riseI z) (riseR z) : ℚ) : ℝ)/2^10) ≤
      (((z.ks-1/2-611/100-cond (Nat.beq z.r 0) 22 27)*(z.k/2^20) : ℚ) : ℝ) :=
    le_trans (le_of_eq (by simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat])) (Rat.cast_le.mpr h16)
  have x0 : 1/2^27 ≤ real a := le_trans (by push_cast; exact le_rfl) (c1.trans lo)
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have x2 : real a ≤ 2 := hi.trans c2
  have a0 : 0 < a.toNat := by
    by_contra h
    have : a = 0#32 := BitVec.eq_of_toNat_eq (by change a.toNat = 0; omega)
    rw [this, show real 0#32 = 0 by unfold real; rw [show val 0#32 = 0 by decide +kernel]; norm_num] at xp
    exact absurd xp (lt_irrefl _)
  have fa := code_fin (a := a) (by omega)
  obtain ⟨Λ0, ΛL, hl, el⟩ := rise_log a0 a1 h lo c3
  obtain ⟨⟨I1, I2⟩, R1', R2⟩ := rise_polys fa (le_trans (by norm_num) x0) x2 (le_trans (by push_cast; positivity) c1) lo hi h4 h5
  obtain ⟨o, -, eD⟩ := inverse_near fa (le_trans (by norm_num) x0) (x2.trans (by norm_num))
  obtain ⟨b, hb⟩ : ∃ b, b = 1/real a := ⟨_, rfl⟩
  have xb : real a*b = 1 := by rw [hb]; field_simp
  have bp : 0 < b := by rw [hb]; positivity
  have eD : |dv (inverse a) - b| ≤ 7.04/2^48*b := by
    rw [show dv (inverse a) - b = (real a*dv (inverse a) - 1)*b by linear_combination (-dv (inverse a))*xb, abs_mul, abs_of_pos bp]
    exact mul_le_mul_of_nonneg_right eD bp.le
  have hD : Fit ((1+1/2^17)*b) (inverse a) := by
    refine fit_mono (fit_ok o) ?_
    have n := abs_near eD
    have p := (Rsqrt1p.ok_parts o).1
    rw [abs_of_pos bp] at n
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨j, J⟩ := rise_join fa x0 xb hi c2 hD eD hl el Λ0 ΛL I1 I2 R1' R2 (by push_cast at c6; exact c6) c7 (by push_cast at c9; exact c9) c10
    (by push_cast at c11; exact c11) c12 rfl rfl rfl rfl
  have K : besselK 1 (real a) = b - -log (real a/2)*(real a*(BesselI.F 1 (real a^2/4)/2)) + real a*(ser cr1 (real a^2/4)/4) := by
    rw [K1_series xp, besselI_one, hb]; ring
  rw [← K] at j J
  have dD : (riseD z (riseI z) (riseR z) : ℝ) = 7.04 + (z.x1:ℝ)^2*((97/16*(riseA z : ℝ)+riseE z)*((riseI z).fit*(1+1/2^17)) + riseL z*(errI1 (riseI z)+2.02*(riseI z).fit)) +
      (z.x1:ℝ)^2*(errR (riseR z)+2.02*(riseR z).fit) + 193/64*(1+1/2^17+(z.x1:ℝ)^2*(riseA z*(riseI z).fit*(1+1/2^17)) +
      ((1+1/2^17+(z.x1:ℝ)^2*(riseA z*(riseI z).fit*(1+1/2^17)))*(1+1/2^17)+(z.x1:ℝ)^2*((riseR z).fit*(1+1/2^17)))) := by
    unfold riseD riseP riseQ riseT riseS; push_cast; ring
  have dT : (riseT z (riseI z) (riseR z) : ℝ) = (1+1/2^17+(z.x1:ℝ)^2*(riseA z*(riseI z).fit*(1+1/2^17)))*(1+1/2^17)+(z.x1:ℝ)^2*((riseR z).fit*(1+1/2^17)) := by
    unfold riseT riseS; push_cast; ring
  rw [← dD] at j
  rw [← dT] at J
  have Ab : (0:ℝ) ≤ riseA z := le_trans (by push_cast; positivity) c6
  have Tp : (0:ℝ) ≤ riseT z (riseI z) (riseR z) := by
    have f0 : (0:ℝ) ≤ (riseI z).fit := le_trans (by push_cast; positivity) c9
    have g0 : (0:ℝ) ≤ (riseR z).fit := le_trans (by push_cast; positivity) c11
    rw [dT]; positivity
  have part : 7.04 + (z.x1:ℝ)^2*((97/16*(riseA z : ℝ)+riseE z)*((riseI z).fit*(1+1/2^17)) + riseL z*(errI1 (riseI z)+2.02*(riseI z).fit)) +
      (z.x1:ℝ)^2*(errR (riseR z)+2.02*(riseR z).fit) + 193/64*(1+1/2^17+(z.x1:ℝ)^2*(riseA z*(riseI z).fit*(1+1/2^17))) ≤ (riseD z (riseI z) (riseR z) : ℝ) := by
    rw [dT] at Tp; rw [dD]; linarith
  have J := fit_mono J (B := (|besselK 1 (real a)| + (riseD z (riseI z) (riseR z) : ℝ)*b/2^48)*(1+1/2^20) + (riseT z (riseI z) (riseR z) : ℝ)*b/2^10) (by gcongr)
  have ks : ((z.ks-1/2-611/100-cond (Nat.beq z.r 0) 22 27 : ℚ) : ℝ) = z.ks-1/2-6.11-cond (Nat.beq z.r 0) 22 27 := by
    cases Nat.beq z.r 0
    · simp only [Bool.cond_false]; push_cast; ring
    · simp only [Bool.cond_true]; push_cast; ring
  clear part dD dT I1 I2 R1' R2 hl el K hD eD o Λ0 ΛL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  generalize ((riseD z (riseI z) (riseR z) : ℚ) : ℝ) = D at *
  generalize ((riseT z (riseI z) (riseR z) : ℚ) : ℝ) = t at *
  have K1p := K1_pos xp
  generalize besselK 1 (real a) = y at *
  -- `κ*k/2^20` over `x` is below `κ*y`.
  have yb : (z.k:ℝ)/2^20*b ≤ y := by
    calc (z.k:ℝ)/2^20*b ≤ real a*y*b := by gcongr
      _ = y*(real a*b) := by ring
      _ = y := by rw [xb, mul_one]
  have scaled {u c : ℝ} (hu : u ≤ c*((z.k:ℝ)/2^20)) (c0 : 0 ≤ c) : u*b ≤ c*y := by
    calc u*b ≤ c*((z.k:ℝ)/2^20)*b := by gcongr
      _ = c*((z.k:ℝ)/2^20*b) := by ring
      _ ≤ _ := by gcongr
  have kp : (0:ℝ) < (z.k:ℝ)/2^20 := by positivity
  have D0 : 0 ≤ D := by
    have := (abs_nonneg _).trans j
    rw [le_div_iff₀ (by positivity), zero_mul] at this
    exact nonneg_of_mul_nonneg_left this bp
  have u1 : D*b ≤ (z.kp-1/2)*y := scaled (by push_cast at c15; exact c15) (by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.mp h) kp
    push_cast at c15; linarith)
  have δ1 : D*b ≤ 1000*y := u1.trans (mul_le_mul_of_nonneg_right (by linarith) K1p.le)
  refine ⟨D*b, t*b, by positivity, scaled (by push_cast at c13; exact c13) (by norm_num), δ1, j, fit_mono J ?_, u1, ?_⟩
  · rw [abs_of_pos K1p]
    generalize D*b = d at *
    generalize t*b = t' at *
    norm_num at *; linarith
  · have := scaled (u := 1.001*D+6.1*(t/2^10)) (c := z.ks-1/2-6.11-cond (Nat.beq z.r 0) 22 27) (by
      rw [← ks]; refine le_trans (le_of_eq ?_) (c16.trans (le_of_eq ?_)) <;> push_cast <;> ring) (by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.mp h) kp
      rw [← ks] at this
      have e : ((z.ks-1/2-611/100-cond (Nat.beq z.r 0) 22 27 : ℚ) : ℝ)*((z.k:ℝ)/2^20) =
        (((z.ks-1/2-611/100-cond (Nat.beq z.r 0) 22 27)*(z.k/2^20) : ℚ) : ℝ) := by push_cast; ring
      rw [e] at this
      have q := lt_of_le_of_lt c16 this
      have : 0 ≤ 1001/1000*D + 61/10*(t/2^10) := by positivity
      linarith)
    refine le_trans (le_of_eq ?_) this
    ring

end AsIfReal.BesselK
