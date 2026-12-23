import AsIfReal.BesselITools
import AsIf.MathCore.BesselITable

/-!
`I_0` and `I_1` from the data of `AsIf/MathCore/BesselICells.lean`: the cells `[n, n+1]` from 8 to 92, the
polynomials in `1/x` for `√(2πx)*e^(-x)*I_n x`, and the distance of the C tables from these functions.
-/

namespace AsIfReal.BesselI
open Real Set
open AsIf AsIf.Erf AsIf.BesselI AsIf.MathCore AsIf.EFT.Lane AsIf.Poly AsIfReal.Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem natAbs_le {x : ℤ} {n : ℕ} (h : x.natAbs ≤ n) : |(x:ℝ)| ≤ n := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h

/-- `I_n` and its two neighbours. -/
theorem besselI_step (n : ℕ) {x : ℝ} (hx : x ≠ 0) : besselI n x = besselI (n+2) x + 2*(n+1)/x*besselI (n+1) x := by
  rw [besselI_eq, besselI_eq, besselI_eq, F_step, pow_succ (x/2) (n+1), pow_succ (x/2) n]
  field_simp; ring

theorem I1_le_I0 {x : ℝ} : besselI 1 x ≤ besselI 0 x := by
  have s0 := besselI_summable 0 x
  have s1 := besselI_summable 1 x
  have t := (summable_nat_add_iff 1).mpr s0
  have e : besselI 0 x = 1 + ∑' k : ℕ, (x/2)^(2*(k+1)+0)/((k+1).factorial*(k+1+0).factorial : ℝ) := by
    rw [besselI, s0.tsum_eq_zero_add]; simp
  have le : besselI 1 x ≤ (besselI 0 x + ∑' k : ℕ, (x/2)^(2*(k+1)+0)/((k+1).factorial*(k+1+0).factorial : ℝ))/2 := by
    rw [besselI, besselI, ← s0.tsum_add t, ← tsum_div_const]
    refine s1.tsum_le_tsum (fun k => ?_) ((s0.add t).div_const 2)
    have h1 := fact_pos k
    have h2 := fact_pos (k+1)
    have a : (x/2)^(2*k+1)/(k.factorial*(k+1).factorial : ℝ) = (x/2)^k/k.factorial*((x/2)^(k+1)/(k+1).factorial) := by
      rw [show 2*k+1 = k+(k+1) by ring, pow_add]; field_simp
    have b : (x/2)^(2*k+0)/(k.factorial*(k+0).factorial : ℝ) = ((x/2)^k/k.factorial)^2 := by
      rw [show 2*k+0 = k*2 by ring, pow_mul, add_zero]; field_simp
    have c : (x/2)^(2*(k+1)+0)/((k+1).factorial*(k+1+0).factorial : ℝ) = ((x/2)^(k+1)/(k+1).factorial)^2 := by
      rw [show 2*(k+1)+0 = (k+1)*2 by ring, pow_mul, add_zero]; field_simp
    rw [a, b, c]
    nlinarith [sq_nonneg ((x/2)^k/k.factorial - (x/2)^(k+1)/(k+1).factorial)]
  linarith

/-! ### The cells -/

theorem values8 : |2^90*besselI 0 8 - first0| ≤ 3/2 ∧ |2^90*besselI 1 8 - first1| ≤ 3/2 := by
  obtain ⟨h0, h1⟩ := first_ok
  have h0 := natAbs_le h0
  have h1 := natAbs_le h1
  have s0 := I0_series (v := 1) zero_le_one le_rfl
  have s1 := I1_series (v := 1) zero_le_one le_rfl
  rw [one_pow, show (1:ℝ) = ((1:ℤ):ℝ) by norm_num, ev_int] at s0 s1
  generalize eval (besList 0) 1 = a at *
  generalize eval (besList 1) 1 = b at *
  generalize first0 = c at *
  generalize first1 = d at *
  push_cast at h0 h1 s0 s1
  simp only [mul_one] at s0 s1
  generalize besselI 0 8 = A at *
  generalize besselI 1 8 = B at *
  simp only [abs_le] at *
  constructor <;> constructor <;> norm_num at * <;> linarith

theorem centers_length : centers.length = 84 := by decide +kernel

/-- The center of the cell `[n, n+1]`. -/
theorem cell_ok {n : ℕ} (h8 : 8 ≤ n) (h : n < 92) : CellOk n (centers.getD (n-8) (0, 0)) := by
  have hu : centers[n-8]? = some (centers.getD (n-8) (0, 0)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [centers_length]; omega)]; rfl
  have := cells_sound centers_ok (by norm_num) (by
    obtain ⟨h0, h1⟩ := values8
    rw [abs_sub_comm] at h0 h1
    refine (sqrt_le_sqrt (add_le_add (sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2)
      (sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2))).trans ?_
    rw [sqrt_le_left (by norm_num)]; norm_num) hu
  rwa [show 8+(n-8) = n by omega] at this

/-! ### Values at 8 -/

theorem expm_near : |exp (-1) - (expm:ℝ)/2^100| ≤ 1/2^99 := by
  have b := Real.exp_bound (x := -1) (by norm_num) (n := 30) (by norm_num)
  have s : |∑ m ∈ Finset.range 30, (-1:ℝ)^m/(m.factorial:ℝ) - (expm:ℝ)/2^100| ≤ 1/2^101 := by
    rw [abs_le]
    constructor <;> norm_num [Finset.sum_range_succ, Nat.factorial, expm]
  have t : |(-1:ℝ)|^30*((30:ℕ).succ/((30:ℕ).factorial*(30:ℕ))) ≤ 1/2^101 := by norm_num [Nat.factorial]
  refine (abs_sub_le _ (∑ m ∈ Finset.range 30, (-1:ℝ)^m/(m.factorial:ℝ)) _).trans ((add_le_add (b.trans t) s).trans ?_)
  norm_num

theorem scaled_near {I : ℝ} {F v : ℤ} (hI : |2^90*I - F| ≤ 3/2) (hF : F.natAbs ≤ 2^99) (hv : v.natAbs ≤ 2^101)
    (ok : (8*expm^8*F*2^198 - kappa*v*2^890).natAbs ≤ 2^1002) : |4*√π*exp (-8)*I - v/2^100| ≤ 1/2^85 := by
  have hF := natAbs_le hF
  have hv := natAbs_le hv
  have ok := natAbs_le ok
  have en := expm_near
  have kn := kappa_near
  have kl := factor_ge
  have e0 := exp_pos (-1:ℝ)
  have e1 : exp (-1:ℝ) ≤ 1/2 := by
    have := exp_one_gt_d9
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith)
  have pw : exp (-8:ℝ) = exp (-1)^8 := by rw [← exp_natCast_mul]; norm_num
  have x0 : (0:ℝ) ≤ expm := by exact_mod_cast (by decide +kernel : 0 ≤ expm)
  have x1 : (expm:ℝ)/2^100 ≤ 1/2 := by
    have : (expm:ℝ) ≤ 2^99 := by exact_mod_cast (by decide +kernel : expm ≤ 2^99)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [pw]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at ok hF hv
  generalize exp (-1:ℝ) = E at *
  have okR : |8*((expm:ℝ)/2^100)^8*(F/2^90) - kappa/2^98*(v/2^100)| ≤ 1/2^86 := by
    rw [show 8*((expm:ℝ)/2^100)^8*(F/2^90) - kappa/2^98*(v/2^100) = (8*expm^8*F*2^198 - kappa*v*2^890)/2^1088 by
      rw [div_pow, ← pow_mul]
      rw [show (2:ℝ)^(100*8) = 2^800 by norm_num, show (2:ℝ)^1088 = 2^800*2^90*2^198 by rw [← pow_add, ← pow_add]]
      rw [sub_div]
      congr 1
      · field_simp
      · rw [show (2:ℝ)^800*2^90*2^198 = 2^98*2^100*2^890 by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]]; field_simp,
      abs_div, abs_of_pos (show (0:ℝ) < 2^1088 by positivity), div_le_iff₀ (by positivity)]
    refine ok.trans (le_of_eq ?_)
    rw [show (2:ℝ)^1088 = 2^1002*2^86 by rw [← pow_add]]; field_simp
  have e2 : 0 ≤ (expm:ℝ)/2^100 := by positivity
  generalize (expm:ℝ)/2^100 = e at *
  generalize (kappa:ℝ)/2^98 = k at *
  have K0 : 0 < √π := sqrt_pos.mpr pi_pos
  obtain ⟨V, hV⟩ : ∃ V, V = 4*√π*E^8*I := ⟨_, rfl⟩
  have hK : 2/√π*V = 8*E^8*I := by rw [hV]; field_simp; ring
  rw [← hV]
  generalize 2/√π = K at *
  obtain ⟨w, hw⟩ : ∃ w, w = (v:ℝ)/2^100 := ⟨_, rfl⟩
  have w2 : |w| ≤ 2 := by
    rw [hw, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), div_le_iff₀ (by positivity)]
    exact hv.trans (by norm_num)
  rw [← hw] at okR ⊢
  obtain ⟨f, hf⟩ : ∃ f, f = (F:ℝ)/2^90 := ⟨_, rfl⟩
  have f2 : |f| ≤ 2^9 := by
    rw [hf, abs_div, abs_of_pos (show (0:ℝ) < 2^90 by positivity), div_le_iff₀ (by positivity)]
    exact hF.trans (by norm_num)
  have fI : |I - f| ≤ 3/2/2^90 := by
    rw [show I - f = (2^90*I - F)/2^90 by rw [hf]; field_simp, abs_div, abs_of_pos (show (0:ℝ) < 2^90 by positivity)]
    gcongr
  rw [← hf] at okR
  have p1 : |E^8 - e^8| ≤ 1/2^103 := by
    rw [show E^8 - e^8 = (E-e)*((E+e)*((E^2+e^2)*(E^4+e^4))) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ (E+e)*((E^2+e^2)*(E^4+e^4)) by positivity)]
    calc |E-e| * ((E+e)*((E^2+e^2)*(E^4+e^4))) ≤ 1/2^99*((1/2+1/2)*(((1/2)^2+(1/2)^2)*((1/2)^4+(1/2)^4))) := by gcongr
      _ = _ := by norm_num
  have p2 : E^8 ≤ 1/2^8 := by
    calc E^8 ≤ (1/2)^8 := by gcongr
      _ = _ := by norm_num
  have t1 : |8*E^8*(I-f)| ≤ 8*(1/2^8)*(3/2/2^90) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
  have t2 : |8*(E^8-e^8)*f| ≤ 8*(1/2^103)*2^9 := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num)]; gcongr
  have t3 : |(k-K)*w| ≤ 1/2^97*2 := by
    rw [abs_mul, abs_sub_comm]; gcongr
  have total : |K*(V-w)| ≤ 1/2^85 := by
    rw [show K*(V-w) = 8*E^8*(I-f) + 8*(E^8-e^8)*f + (8*e^8*f - k*w) + (k-K)*w by rw [mul_sub, hK]; ring]
    have a1 := abs_add_le (8*E^8*(I-f) + 8*(E^8-e^8)*f + (8*e^8*f - k*w)) ((k-K)*w)
    have a2 := abs_add_le (8*E^8*(I-f) + 8*(E^8-e^8)*f) (8*e^8*f - k*w)
    have a3 := abs_add_le (8*E^8*(I-f)) (8*(E^8-e^8)*f)
    refine a1.trans ((add_le_add (a2.trans (add_le_add (a3.trans (add_le_add t1 t2)) okR)) t3).trans ?_)
    norm_num
  rw [abs_mul, abs_of_pos (by linarith)] at total
  exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith)).trans total

/-! ### The polynomials in `1/x` -/

/-- `√(2πx)*e^(-x)*I_n x` and its slope. -/
noncomputable def G (n : ℕ) (x : ℝ) : ℝ := √(2*π)*(√x*exp (-(1*x))*besselI n x)
noncomputable def G' (n : ℕ) (x : ℝ) : ℝ :=
  √(2*π)*(√x*exp (-(1*x))*((besselI (n+1) x + n/x*besselI n x) + (1/(2*x) - 1)*besselI n x))

theorem hasDerivAt_G (n : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (G n) (G' n x) x ∧
    HasDerivAt (G' n) (-(2*G' n x) - (1/4-(n:ℝ)^2)/x^2*G n x) x := by
  obtain ⟨h1, h2⟩ := liouville (y := besselI n) (y' := fun x => besselI (n+1) x + n/x*besselI n x) (n := n) hx (one_pow 2)
    (hasDerivAt_besselI n hx.ne') (hasDerivAt_slope n hx.ne')
  exact ⟨h1.const_mul _, (h2.const_mul _).congr_deriv (by unfold G G'; ring)⟩

/-- The polynomial for `G`. -/
noncomputable def S (n s : ℕ) (x : ℝ) : ℝ := ev (star n s) (32/x-s)/2^100
noncomputable def S' (n s : ℕ) (x : ℝ) : ℝ := -(32/x^2)*ev (der (star n s)) (32/x-s)/2^100

theorem hasDerivAt_rec (p : List ℤ) (s : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => ev p (32/x-s)/2^100) (-(32/x^2)*ev (der p) (32/x-s)/2^100) x ∧
    HasDerivAt (fun x : ℝ => -(32/x^2)*ev (der p) (32/x-s)/2^100)
      ((64/x^3*ev (der p) (32/x-s) + (32/x^2)^2*ev (der (der p)) (32/x-s))/2^100) x := by
  have t : HasDerivAt (fun x : ℝ => 32/x-s) (-(32/x^2)) x := by
    have := ((hasDerivAt_const x (32:ℝ)).div (hasDerivAt_id x) hx).sub_const s
    exact this.congr_deriv (by simp only [id]; ring)
  have u : HasDerivAt (fun x : ℝ => -(32/x^2)) (64/x^3) x := by
    have := ((hasDerivAt_const x (32:ℝ)).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)).neg
    refine this.congr_deriv ?_
    simp only [id, Pi.pow_apply]; field_simp; norm_num; ring
  have d (p : List ℤ) : HasDerivAt (fun x : ℝ => ev p (32/x-s)) (ev (der p) (32/x-s)*(-(32/x^2))) x :=
    (hasDerivAt_ev p (32/x-s)).comp x t
  exact ⟨((d p).div_const _).congr_deriv (by ring), ((u.mul (d (der p))).div_const _).congr_deriv (by ring)⟩

theorem hasDerivAt_S (n s : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (S n s) (S' n s x) x ∧
    HasDerivAt (S' n s) ((64/x^3*ev (der (star n s)) (32/x-s) + (32/x^2)^2*ev (der (der (star n s))) (32/x-s))/2^100) x := by
  have h := hasDerivAt_rec (star n s) s hx
  unfold S S'
  exact h

theorem ev_farRes (n s : ℕ) (p q r : List ℤ) (t : ℝ) : ev (farRes n s p q r) t =
    4*((s+t)^2*ev r t) + 8*((s+t)*ev q t) - 256*ev q t + (1-4*(n:ℝ)^2)*ev p t := by
  simp only [farRes, ev_add, ev_scale, ev_times]; push_cast; ring

/-- One stretch: the error at its start and the residual bound the error. -/
theorem far_from {n s ρ : ℕ} (hn : n < 2) {a b ε : ℝ} (a8 : 8 ≤ a) (cover : ∀ x ∈ Icc a b, |32/x-s| ≤ 1)
    (ok : farOk n s ρ (star n s) = true)
    (start : |2*(G n a - S n s a) + (G' n a - S' n s a)| + |G' n a - S' n s a| ≤ ε) {x : ℝ} (hx : x ∈ Icc a b) :
    |G n x - S n s x| ≤ 1.05*(ε + 2*(ρ/2^100)*(1/a)) ∧ |G' n x - S' n s x| ≤ 1.05*(ε + 2*(ρ/2^100)*(1/a)) := by
  have a0 : 0 < a := by linarith
  have n1 : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  simp only [farOk, AsIf.Cell.forceInts_eq] at ok
  have H := liouville_near (d := fun x => G n x - S n s x) (d' := fun x => G' n x - S' n s x)
    (r := fun x => -(ev (farRes n s (star n s) (der (star n s)) (der (der (star n s)))) (32/x-s))/4/2^100)
    (κ := 1/4-(n:ℝ)^2) (β := 3/8) (ρ := ρ/2^100) (b := b) a0
    (by rw [abs_le]; constructor <;> nlinarith) (by positivity)
    (fun y hy => (hasDerivAt_G n (lt_of_lt_of_le a0 hy.1)).1.sub (hasDerivAt_S n s (lt_of_lt_of_le a0 hy.1).ne').1)
    (fun y hy => ?_) (fun y hy => ?_) hx
  · have x0 : 0 < x := lt_of_lt_of_le a0 hx.1
    have i1 : 1/a - 1/x ≤ 1/a := by linarith [show 0 < 1/x by positivity]
    have i0 : 0 ≤ 1/a - 1/x := sub_nonneg.mpr (one_div_le_one_div_of_le a0 hx.1)
    have i2 : 1/a ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) a8
    have e : exp (3/8*(1/a-1/x)) ≤ 1.05 := by
      have e1 : exp (3/8*(1/a-1/x)) ≤ exp (3/64) := exp_le_exp.mpr (by linarith)
      have e2 := add_one_le_exp (-(3/64) : ℝ)
      have e3 : exp (3/64:ℝ)*exp (-(3/64)) = 1 := by rw [← exp_add]; norm_num
      have e4 := exp_pos (3/64:ℝ)
      nlinarith
    have s0 : 0 ≤ ε := le_trans (by positivity) start
    have B : exp (3/8*(1/a-1/x))*((|2*(G n a - S n s a) + (G' n a - S' n s a)| + |G' n a - S' n s a|) +
        2*(ρ/2^100)*(1/a-1/x)) ≤ 1.05*(ε + 2*(ρ/2^100)*(1/a)) := by gcongr
    exact ⟨H.1.trans B, H.2.trans B⟩
  · have y0 : 0 < y := lt_of_lt_of_le a0 hy.1
    refine ((hasDerivAt_G n y0).2.sub (hasDerivAt_S n s y0.ne').2).congr_deriv ?_
    simp only [ev_farRes, S, S']
    rw [show (s:ℝ) + (32/y - s) = 32/y by ring]
    generalize ev (star n s) (32/y-s) = p
    generalize ev (der (star n s)) (32/y-s) = q
    generalize ev (der (der (star n s))) (32/y-s) = r
    generalize G n y = g
    generalize G' n y = g'
    generalize (2:ℝ)^100 = N
    rcases eq_or_ne N 0 with h | h
    · rw [h]; simp only [div_zero]; ring
    · field_simp; ring
  · have := below_sound ok (cover y hy)
    rw [abs_div, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 4 by norm_num), abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    gcongr
    rw [div_le_iff₀ (by norm_num)]
    refine this.trans (le_of_eq ?_)
    simp only [ev]; push_cast; ring

theorem root8 : √(2*π)*√8 = 4*√π := by
  rw [← sqrt_mul (by positivity), show 2*π*8 = 4^2*π by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]

theorem G8 : |G 0 8 - value0/2^100| ≤ 1/2^85 ∧ |G 1 8 - value1/2^100| ≤ 1/2^85 := by
  have e (n : ℕ) : G n 8 = 4*√π*exp (-8)*besselI n 8 := by
    unfold G; rw [one_mul, ← root8]; ring
  rw [e, e]
  exact ⟨scaled_near values8.1 (by decide +kernel) (by decide +kernel) value_ok.1,
    scaled_near values8.2 (by decide +kernel) (by decide +kernel) value_ok.2⟩

theorem slope8 : G' 0 8 = G 1 8 - 15/16*G 0 8 ∧ G' 1 8 = G 0 8 - 17/16*G 1 8 := by
  have := besselI_step 0 (show (8:ℝ) ≠ 0 by norm_num)
  norm_num at this
  constructor
  · unfold G G'; norm_num; ring
  · unfold G G'; rw [this]; norm_num; ring

theorem start8 {n : ℕ} (hn : n < 2) :
    |2*(G n 8 - S n 3 8) + (G' n 8 - S' n 3 8)| + |G' n 8 - S' n 3 8| ≤ 1/2^79 := by
  obtain ⟨g0, g1⟩ := G8
  obtain ⟨s0, s1⟩ := slope8
  obtain ⟨k0, k1⟩ := start_ok
  have k0 : (((32*(value0 - eval (star 0 3) 1) + (16*value1 - 15*value0 + 8*eval (der (star 0 3)) 1)).natAbs +
      (16*value1 - 15*value0 + 8*eval (der (star 0 3)) 1).natAbs : ℕ) : ℝ) ≤ (2^24 : ℕ) := Nat.cast_le.mpr k0
  have k1 : (((32*(value1 - eval (star 1 3) 1) + (16*value0 - 17*value1 + 8*eval (der (star 1 3)) 1)).natAbs +
      (16*value0 - 17*value1 + 8*eval (der (star 1 3)) 1).natAbs : ℕ) : ℝ) ≤ (2^24 : ℕ) := Nat.cast_le.mpr k1
  have cast (a b : ℤ) : ((a.natAbs + b.natAbs : ℕ) : ℝ) = |(a:ℝ)| + |(b:ℝ)| := by
    rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  rw [cast] at k0 k1
  have S8 (n : ℕ) : S n 3 8 = (eval (star n 3) 1 : ℤ)/2^100 := by
    unfold S; rw [← ev_int]; norm_num
  have S8' (n : ℕ) : S' n 3 8 = -(eval (der (star n 3)) 1 : ℤ)/2^101 := by
    unfold S'; rw [← ev_int]; norm_num; ring
  -- The errors of the values at 8 add at most four units.
  have fin {A B a b p q c0 : ℝ} (ha : |A - a/2^100| ≤ 1/2^85) (hb : |B - b/2^100| ≤ 1/2^85) (h0 : 0 ≤ c0)
      (h1 : c0 ≤ 17/16) (h2 : 15/16 ≤ c0) (h : |32*(a-p) + (16*b - 16*c0*a + 8*q)| + |16*b - 16*c0*a + 8*q| ≤ 2^24) :
      |2*(A - p/2^100) + (B - c0*A - -q/2^101)| + |B - c0*A - -q/2^101| ≤ 1/2^79 := by
    obtain ⟨a1, a2⟩ := abs_le.mp ha
    obtain ⟨b1, b2⟩ := abs_le.mp hb
    obtain ⟨x, hx⟩ : ∃ x, x = A - a/2^100 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = B - b/2^100 := ⟨_, rfl⟩
    have e1 : 2*(A - p/2^100) + (B - c0*A - -q/2^101) = (32*(a-p) + (16*b - 16*c0*a + 8*q))/2^104 + ((2-c0)*x + y) := by
      rw [hx, hy]; ring
    have e2 : B - c0*A - -q/2^101 = (16*b - 16*c0*a + 8*q)/2^104 + (y - c0*x) := by rw [hx, hy]; ring
    rw [e1, e2]
    rw [← hx] at ha
    rw [← hy] at hb
    have m1 : |(2-c0)*x + y| ≤ (17/16+1)*(1/2^85) := by
      have := abs_add_le ((2-c0)*x) y
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2-c0 by linarith)] at this
      have : (2-c0) * |x| ≤ 17/16*(1/2^85) := by gcongr; linarith
      linarith
    have m2 : |y - c0*x| ≤ (17/16+1)*(1/2^85) := by
      have := abs_sub y (c0*x)
      rw [abs_mul, abs_of_nonneg h0] at this
      have : c0 * |x| ≤ 17/16*(1/2^85) := by gcongr
      linarith
    have t1 := abs_add_le ((32*(a-p) + (16*b - 16*c0*a + 8*q))/2^104) ((2-c0)*x + y)
    have t2 := abs_add_le ((16*b - 16*c0*a + 8*q)/2^104) (y - c0*x)
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^104 by positivity)] at t1 t2
    have := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 2^104 by positivity)
    rw [add_div] at this
    refine (add_le_add t1 t2).trans ?_
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  push_cast at k0 k1
  interval_cases n
  · rw [s0, S8, S8']
    refine fin g0 g1 (by norm_num) (by norm_num) (by norm_num) (le_trans (le_of_eq ?_) (k0.trans (by norm_num)))
    norm_num
  · rw [s1, S8, S8']
    refine fin g1 g0 (by norm_num) (by norm_num) (by norm_num) (le_trans (le_of_eq ?_) (k1.trans (by norm_num)))
    norm_num

/-- `√(2πx)*e^(-x)*I_n x` is a polynomial in `1/x`. -/
theorem far_near {n : ℕ} (hn : n < 2) {x : ℝ} : (8 ≤ x → x ≤ 16 → |G n x - S n 3 x| ≤ 1/2^69) ∧
    (16 ≤ x → |G n x - S n 1 x| ≤ 1/2^67) := by
  obtain ⟨r3, r1⟩ := rho_ok
  have r3 : (rho 3 : ℝ) ≤ 2^32 := by exact_mod_cast r3
  have r1 : (rho 1 : ℝ) ≤ 2^33 := by exact_mod_cast r1
  have oks : farOk n 3 (rho 3) (star n 3) = true ∧ farOk n 1 (rho 1) (star n 1) = true := by
    obtain ⟨a, b, c, d⟩ := star_ok
    interval_cases n
    · exact ⟨a, b⟩
    · exact ⟨c, d⟩
  have first {x : ℝ} (hx : x ∈ Icc (8:ℝ) 16) : |G n x - S n 3 x| ≤ 1.1/2^70 ∧ |G' n x - S' n 3 x| ≤ 1.1/2^70 := by
    have h := far_from hn (b := 16) le_rfl (fun y hy => by
      have y0 : 0 < y := by linarith [hy.1]
      have h1 : 32/y ≤ 4 := by rw [div_le_iff₀ y0]; linarith [hy.1]
      have h2 : 2 ≤ 32/y := by rw [le_div_iff₀ y0]; linarith [hy.2]
      push_cast; rw [abs_le]; constructor <;> linarith) oks.1 (start8 hn) hx
    have b : 1.05*(1/2^79 + 2*((rho 3 : ℝ)/2^100)*(1/8)) ≤ 1.1/2^70 := by
      calc 1.05*(1/2^79 + 2*((rho 3 : ℝ)/2^100)*(1/8)) ≤ 1.05*(1/2^79 + 2*(2^32/2^100)*(1/8)) := by gcongr
        _ ≤ _ := by norm_num
    exact ⟨h.1.trans b, h.2.trans b⟩
  refine ⟨fun h1 h2 => (first ⟨h1, h2⟩).1.trans (by norm_num), fun h => ?_⟩
  obtain ⟨m1, m2⟩ := first (x := 16) ⟨by norm_num, le_rfl⟩
  have j1 := natAbs_le (join_ok.1 n hn)
  have j2 := natAbs_le (join_ok.2 n hn)
  have e1 : S n 3 16 - S n 1 16 = ((eval (star n 3) (-1) - eval (star n 1) 1 : ℤ) : ℝ)/2^100 := by
    unfold S; push_cast; rw [← ev_int, ← ev_int]; norm_num; ring
  have e2 : S' n 3 16 - S' n 1 16 = -((eval (der (star n 3)) (-1) - eval (der (star n 1)) 1 : ℤ) : ℝ)/2^103 := by
    unfold S'; push_cast; rw [← ev_int, ← ev_int]; norm_num; ring
  have d1 : |S n 3 16 - S n 1 16| ≤ 1/2^80 := by
    rw [e1, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    calc _ ≤ ((2^20 : ℕ) : ℝ)/2^100 := by gcongr
      _ = _ := by norm_num
  have d2 : |S' n 3 16 - S' n 1 16| ≤ 1/2^80 := by
    rw [e2, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2^103 by positivity)]
    calc _ ≤ ((2^23 : ℕ) : ℝ)/2^103 := by gcongr
      _ = _ := by norm_num
  have st : |2*(G n 16 - S n 1 16) + (G' n 16 - S' n 1 16)| + |G' n 16 - S' n 1 16| ≤ 4.5/2^70 := by
    have a1 : |G n 16 - S n 1 16| ≤ 1.1/2^70 + 1/2^80 := (abs_sub_le _ (S n 3 16) _).trans (add_le_add m1 d1)
    have a2 : |G' n 16 - S' n 1 16| ≤ 1.1/2^70 + 1/2^80 := (abs_sub_le _ (S' n 3 16) _).trans (add_le_add m2 d2)
    have a3 := abs_add_le (2*(G n 16 - S n 1 16)) (G' n 16 - S' n 1 16)
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at a3
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  have h := (far_from hn (b := x) (by norm_num) (fun y hy => by
    have y0 : 0 < y := by linarith [hy.1]
    have h1 : 32/y ≤ 2 := by rw [div_le_iff₀ y0]; linarith [hy.1]
    have h2 : 0 ≤ 32/y := by positivity
    push_cast; rw [abs_le]; constructor <;> linarith) oks.2 st ⟨h, le_rfl⟩).1
  refine h.trans ?_
  calc 1.05*(4.5/2^70 + 2*((rho 1 : ℝ)/2^100)*(1/16)) ≤ 1.05*(4.5/2^70 + 2*(2^33/2^100)*(1/16)) := by gcongr
    _ ≤ _ := by norm_num

/-! ### The tables of the C code -/

theorem tableOk_sound {T : List DF} {δ : ℕ} {p : List ℤ} (h : tableOk T δ p = true) {t : ℝ} (ht : |t| ≤ 1) :
    |Erf.poly T t - ev p t/2^100| ≤ (δ:ℝ)/2^149 := by
  simp only [tableOk, AsIf.Cell.forceInts_eq] at h
  have := below_sound h ht
  rw [ev_sub, ev_ints, ev_scale] at this
  simp only [ev] at this
  push_cast at this
  rw [show Erf.poly T t - ev p t/2^100 = (Erf.poly T t*2^149 - 2^49*ev p t)/2^149 by
    rw [show (2:ℝ)^149 = 2^49*2^100 by norm_num]; field_simp, abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
  gcongr
  exact le_trans (le_of_eq (by norm_num)) (this.trans (le_of_eq (by ring)))

theorem seriesOk_sound {T : List DF} {k δ : ℕ} {p : List ℤ} (h : seriesOk T k δ p = true) {t : ℝ} (ht : |t| ≤ 1) :
    |Erf.poly T t - 2^k*ev p t/2^149| ≤ (δ:ℝ)/2^149 := by
  simp only [seriesOk, AsIf.Cell.forceInts_eq] at h
  have := below_sound h ht
  rw [ev_sub, ev_ints, ev_scale] at this
  simp only [ev] at this
  push_cast at this
  rw [show Erf.poly T t - 2^k*ev p t/2^149 = (Erf.poly T t*2^149 - 2^k*ev p t)/2^149 by field_simp,
    abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity)]
  gcongr
  linarith

/-- The polynomials of the C code in `32/x-s`. -/
theorem far_table {n : ℕ} (hn : n < 2) {x : ℝ} :
    (8 ≤ x → x ≤ 16 → |Erf.poly (farT n 3) (32/x-3) - G n x| ≤ 0.51/2^48) ∧
    (16 ≤ x → |Erf.poly (farT n 1) (32/x-1) - G n x| ≤ 0.51/2^48) := by
  obtain ⟨t3, t1⟩ := table_far n hn
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · have x0 : 0 < x := by linarith
    have a := tableOk_sound t3 (t := 32/x-3) (by
      have h1 : 32/x ≤ 4 := by rw [div_le_iff₀ x0]; linarith
      have h2 : 2 ≤ 32/x := by rw [le_div_iff₀ x0]; linarith
      rw [abs_le]; constructor <;> linarith)
    have b := (far_near hn).1 h1 h2
    unfold S at b
    rw [abs_sub_comm] at b
    refine (abs_sub_le _ _ _).trans ((add_le_add a b).trans ?_)
    norm_num
  · have x0 : 0 < x := by linarith
    have a := tableOk_sound t1 (t := 32/x-1) (by
      have h1 : 32/x ≤ 2 := by rw [div_le_iff₀ x0]; linarith
      have h2 : 0 ≤ 32/x := by positivity
      rw [abs_le]; constructor <;> linarith)
    have b := (far_near hn).2 h
    unfold S at b
    rw [Nat.cast_one, abs_sub_comm] at b
    refine (abs_sub_le _ _ _).trans ((add_le_add a b).trans ?_)
    norm_num

theorem even_length (l : List ℤ) : (even l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [even, List.length_cons, ih]; ring

theorem besFrom_length (n N k d : ℕ) : (besFrom n N k d).length = N := by
  induction N generalizing k d with
  | zero => rfl
  | succ N ih => simp only [besFrom, List.length_cons, ih]

theorem ev_oddList (v : ℝ) : ev oddList v = 4*v*ev (besList 1) (v^2) := by
  rw [oddList, ev, ev_even, ev_scale]; push_cast; ring

/-- A zoomed list, in units of `2^-130`. -/
theorem zoom_near {l : List ℤ} (hl : l.length ≤ 128) {c : ℤ} {t : ℝ} (ht : |t| ≤ 1) :
    |ev (zoom 3 c l) t/2^130 - ev l ((t+c)/8)/2^130| ≤ 1/2^123 := by
  have h := ev_zoom 3 c l ht
  rw [show (2:ℝ)^3 = 8 by norm_num] at h
  rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^130 by positivity)]
  have : (l.length : ℝ) ≤ 128 := by exact_mod_cast hl
  calc _ ≤ (128:ℝ)/2^130 := by gcongr; exact h.trans this
    _ = _ := by norm_num

/-- `I_0 x` and `I_1 x/x` in `u = x^2/8-1`. -/
theorem near_table {u : ℝ} (hu : |u| ≤ 1) : |Erf.poly T04 u - F 0 (2*(u+1))| ≤ 0.64/2^48 ∧
    |Erf.poly U04 u - F 1 (2*(u+1))/2| ≤ 0.12/2^48 := by
  have hw : |(u+((1:ℤ):ℝ))/8| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.mp hu
    push_cast; rw [abs_le]; constructor <;> linarith
  have len (n : ℕ) : (besList n).length ≤ 128 := by rw [besList, besFrom_length]; norm_num
  have a0 := seriesOk_sound table04 hu
  have a1 := seriesOk_sound table04' hu
  have b0 := zoom_near (len 0) (c := 1) hu
  have b1 := zoom_near (len 1) (c := 1) hu
  have c0 := besList_near (n := 0) (by norm_num) hw
  have c1 := besList_near (n := 1) (by norm_num) hw
  have d0 : ((63*2^101/100 : ℕ) : ℝ) ≤ 63*2^101/100 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 63*2^101) (n := 100)
  have d1 : ((11*2^101/100 : ℕ) : ℝ) ≤ 11*2^101/100 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 11*2^101) (n := 100)
  rw [show 16*((u+((1:ℤ):ℝ))/8) = 2*(u+1) by push_cast; ring] at c0 c1
  generalize ev (zoom 3 1 (besList 0)) u = z0 at *
  generalize ev (zoom 3 1 (besList 1)) u = z1 at *
  generalize ev (besList 0) _ = y0 at *
  generalize ev (besList 1) _ = y1 at *
  generalize ((63*2^101/100 : ℕ) : ℝ) = n0 at *
  generalize ((11*2^101/100 : ℕ) : ℝ) = n1 at *
  constructor
  · obtain ⟨a, a'⟩ := abs_le.mp a0
    obtain ⟨b, b'⟩ := abs_le.mp b0
    obtain ⟨c, c'⟩ := abs_le.mp c0
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  · obtain ⟨a, a'⟩ := abs_le.mp a1
    obtain ⟨b, b'⟩ := abs_le.mp b1
    obtain ⟨c, c'⟩ := abs_le.mp c1
    rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- The two segments of `I_0`. -/
theorem seg_table {x : ℝ} : (4 ≤ x → x ≤ 6 → |Erf.poly T46 (x-5) - besselI 0 x| ≤ 4.5/2^48) ∧
    (6 ≤ x → x ≤ 8 → |Erf.poly T68 (x-7) - besselI 0 x| ≤ 40/2^48) := by
  have len : (even (besList 0)).length ≤ 128 := by rw [even_length, besList, besFrom_length]; norm_num
  have go {T : List DF} {N : ℕ} {c : ℤ} (ok : seriesOk T 19 N (zoom 3 c (even (besList 0))) = true) (h0 : 0 ≤ x) (h8 : x ≤ 8)
      (hx : |x-c| ≤ 1) : |Erf.poly T (x-c) - besselI 0 x| ≤ (N:ℝ)/2^149 + 1/2^122 := by
    have a := seriesOk_sound ok hx
    have b := zoom_near len (c := c) hx
    have s := I0_series (v := x/8) (by positivity) (by linarith)
    rw [show (x-c+c)/8 = x/8 by ring, ev_even] at b
    rw [show 8*(x/8) = x by ring] at s
    have e : (2:ℝ)^19*ev (zoom 3 c (even (besList 0))) (x-c)/2^149 = ev (zoom 3 c (even (besList 0))) (x-c)/2^130 := by
      rw [show (2:ℝ)^149 = 2^19*2^130 by norm_num]; field_simp
    rw [e] at a
    refine (abs_sub_le _ _ _).trans ((add_le_add a ((abs_sub_le _ _ _).trans (add_le_add b s))).trans ?_)
    norm_num
  have d0 : ((44*2^101/10 : ℕ) : ℝ) ≤ 44*2^101/10 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 44*2^101) (n := 10)
  have d1 : ((395*2^101/10 : ℕ) : ℝ) ≤ 395*2^101/10 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 395*2^101) (n := 10)
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have h := go table46 (by linarith) (by linarith) (by push_cast; rw [abs_le]; constructor <;> linarith)
    push_cast at h
    refine h.trans ?_
    generalize ((44*2^101/10 : ℕ) : ℝ) = N at *
    norm_num at *
  · have h := go table68 (by linarith) (by linarith) (by push_cast; rw [abs_le]; constructor <;> linarith)
    push_cast at h
    refine h.trans ?_
    generalize ((395*2^101/10 : ℕ) : ℝ) = N at *
    norm_num at *

/-- The two segments of `I_1`. -/
theorem seg_table' {x : ℝ} : (4 ≤ x → x ≤ 6 → |Erf.poly U46 (x-5) - besselI 1 x| ≤ 3.6/2^48) ∧
    (6 ≤ x → x ≤ 8 → |Erf.poly U68 (x-7) - besselI 1 x| ≤ 22/2^48) := by
  have len : oddList.length ≤ 128 := by decide +kernel
  have go {T : List DF} {N : ℕ} {c : ℤ} (ok : seriesOk T 19 N (zoom 3 c oddList) = true) (h0 : 0 ≤ x) (h8 : x ≤ 8)
      (hx : |x-c| ≤ 1) : |Erf.poly T (x-c) - besselI 1 x| ≤ (N:ℝ)/2^149 + 1/2^121 := by
    have a := seriesOk_sound ok hx
    have b := zoom_near len (c := c) hx
    have s := I1_series (v := x/8) (by positivity) (by linarith)
    rw [show (x-c+c)/8 = x/8 by ring, ev_oddList] at b
    rw [show 8*(x/8) = x by ring, ← mul_div_assoc] at s
    have e : (2:ℝ)^19*ev (zoom 3 c oddList) (x-c)/2^149 = ev (zoom 3 c oddList) (x-c)/2^130 := by
      rw [show (2:ℝ)^149 = 2^19*2^130 by norm_num]; field_simp
    rw [e] at a
    have s' : x/8/2^122 ≤ 1/2^122 := by gcongr; linarith
    refine (abs_sub_le _ _ _).trans ((add_le_add a ((abs_sub_le _ _ _).trans (add_le_add b (s.trans s')))).trans ?_)
    norm_num
  have d0 : ((35*2^101/10 : ℕ) : ℝ) ≤ 35*2^101/10 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 35*2^101) (n := 10)
  have d1 : ((215*2^101/10 : ℕ) : ℝ) ≤ 215*2^101/10 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 215*2^101) (n := 10)
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have h := go table46' (by linarith) (by linarith) (by push_cast; rw [abs_le]; constructor <;> linarith)
    push_cast at h
    refine h.trans ?_
    generalize ((35*2^101/10 : ℕ) : ℝ) = N at *
    norm_num at *
  · have h := go table68' (by linarith) (by linarith) (by push_cast; rw [abs_le]; constructor <;> linarith)
    push_cast at h
    refine h.trans ?_
    generalize ((215*2^101/10 : ℕ) : ℝ) = N at *
    norm_num at *

end AsIfReal.BesselI
