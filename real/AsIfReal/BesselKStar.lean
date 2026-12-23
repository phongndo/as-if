import AsIfReal.BesselKFar
import AsIfReal.BesselICells
import AsIfReal.TrigPi
import AsIf.MathCore.BesselKStar

/-!
`√(2x/π)*e^x*K_n x` is a polynomial in `1/x` from 2 to infinity, up to tiny errors. The errors are controlled from infinity
down. The tables of the C code are near these polynomials.
-/

namespace AsIfReal.BesselK
open Real Set Filter Topology
open AsIf AsIf.Erf AsIf.BesselK AsIf.Poly AsIfReal.Erf
open AsIf.BesselI (der times)
open BesselI (ev_add ev_scale ev_times hasDerivAt_ev tableOk_sound)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

theorem root_pos : 0 < √(π/2) := sqrt_pos.mpr (by positivity)

/-- `√(2x/π)*e^x*K_n x` and its derivative. -/
noncomputable def G (n : ℕ) (x : ℝ) : ℝ := U n x/√(π/2)
noncomputable def G' (n : ℕ) (x : ℝ) : ℝ := U' n x/√(π/2)

theorem hasDerivAt_G {n : ℕ} (hn : n < 2) {x : ℝ} (hx : 0 < x) : HasDerivAt (G n) (G' n x) x ∧
    HasDerivAt (G' n) (2*G' n x - (1/4-(n:ℝ)^2)/x^2*G n x) x := by
  obtain ⟨a, b⟩ := hasDerivAt_U n (by omega) hx
  exact ⟨a.div_const _, (b.div_const _).congr_deriv (by unfold G G'; ring)⟩

theorem tendsto_G {n : ℕ} (hn : n < 2) : Tendsto (G n) atTop (𝓝 1) ∧ Tendsto (G' n) atTop (𝓝 0) := by
  obtain ⟨a, b⟩ := tendsto_U n (by omega)
  have a := a.div_const √(π/2)
  have b := b.div_const √(π/2)
  rw [div_self root_pos.ne'] at a
  rw [zero_div] at b
  exact ⟨a, b⟩

/-- The value from the scaled one. -/
theorem G_eq (n : ℕ) {x : ℝ} (hx : 0 < x) : exp x*besselK n x = G n x*√(π/2)/√x := by
  have := root_pos
  have s := sqrt_pos.mpr hx
  unfold G U
  rw [show -(-1*x) = x by ring]
  field_simp

/-! ### The polynomials -/

/-- The polynomial for `G`. -/
noncomputable def S (n r : ℕ) (x : ℝ) : ℝ := ev (star n r) (starC r/x-starS r)/2^100
noncomputable def S' (n r : ℕ) (x : ℝ) : ℝ := -(starC r/x^2)*ev (der (star n r)) (starC r/x-starS r)/2^100

theorem hasDerivAt_S (n r : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (S n r) (S' n r x) x ∧
    HasDerivAt (S' n r) ((2*starC r/x^3*ev (der (star n r)) (starC r/x-starS r) +
      (starC r/x^2)^2*ev (der (der (star n r))) (starC r/x-starS r))/2^100) x := by
  unfold S S'
  generalize (starC r : ℝ) = c
  generalize (starS r : ℝ) = s
  generalize star n r = p
  have t : HasDerivAt (fun x : ℝ => c/x-s) (-(c/x^2)) x := by
    have := ((hasDerivAt_const x c).div (hasDerivAt_id x) hx).sub_const s
    exact this.congr_deriv (by simp only [id]; ring)
  have u : HasDerivAt (fun x : ℝ => -(c/x^2)) (2*c/x^3) x := by
    have := ((hasDerivAt_const x c).div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)).neg
    refine this.congr_deriv ?_
    simp only [id, Pi.pow_apply]; field_simp; norm_num; ring
  have p1 : HasDerivAt (fun x : ℝ => ev p (c/x-s)) (ev (der p) (c/x-s)*(-(c/x^2))) x := (hasDerivAt_ev p (c/x-s)).comp x t
  have p2 : HasDerivAt (fun x : ℝ => ev (der p) (c/x-s)) (ev (der (der p)) (c/x-s)*(-(c/x^2))) x :=
    (hasDerivAt_ev (der p) (c/x-s)).comp x t
  have d1 : HasDerivAt (fun x : ℝ => ev p (c/x-s)/2^100) (ev (der p) (c/x-s)*(-(c/x^2))/2^100) x := p1.div_const _
  have d2 : HasDerivAt (fun x : ℝ => -(c/x^2)*ev (der p) (c/x-s)/2^100)
      ((2*c/x^3*ev (der p) (c/x-s) + -(c/x^2)*(ev (der (der p)) (c/x-s)*(-(c/x^2))))/2^100) x := (u.mul p2).div_const _
  exact ⟨d1.congr_deriv (by ring), d2.congr_deriv (by ring)⟩

theorem ev_starRes (n c s : ℕ) (p q r : List ℤ) (t : ℝ) : ev (starRes n c s p q r) t =
    4*((s+t)^2*ev r t) + 8*((s+t)*ev q t) + 8*c*ev q t + (1-4*(n:ℝ)^2)*ev p t := by
  simp only [starRes, ev_add, ev_scale, ev_times]; push_cast; ring

/-- The equation of the difference. -/
theorem diff_eq {n r : ℕ} (hn : n < 2) {x : ℝ} (x0 : 0 < x) :
    HasDerivAt (fun x => G n x - S n r x) (G' n x - S' n r x) x ∧
    HasDerivAt (fun x => G' n x - S' n r x) (2*(G' n x - S' n r x) - (1/4-(n:ℝ)^2)/x^2*(G n x - S n r x) +
      -(ev (starRes n (starC r) (starS r) (star n r) (der (star n r)) (der (der (star n r)))) (starC r/x-starS r))/4/2^100/x^2) x := by
  refine ⟨(hasDerivAt_G hn x0).1.sub (hasDerivAt_S n r x0.ne').1, ?_⟩
  refine ((hasDerivAt_G hn x0).2.sub (hasDerivAt_S n r x0.ne').2).congr_deriv ?_
  simp only [ev_starRes, S, S']
  rw [show (starS r : ℝ) + (starC r/x - starS r) = starC r/x by ring]
  generalize ev (star n r) (starC r/x-starS r) = p
  generalize ev (der (star n r)) (starC r/x-starS r) = q
  generalize ev (der (der (star n r))) (starC r/x-starS r) = t
  generalize G n x = g
  generalize G' n x = g'
  generalize (starC r : ℝ) = c
  generalize (2:ℝ)^100 = N
  rcases eq_or_ne N 0 with h | h
  · rw [h]; simp only [div_zero]; ring
  · field_simp; ring

theorem res_small {n r ρ : ℕ} (ok : starOk n (starC r) (starS r) ρ (star n r) = true) (small : ρ ≤ 2^15) {x : ℝ}
    (cover : |starC r/x-starS r| ≤ 1) :
    |-(ev (starRes n (starC r) (starS r) (star n r) (der (star n r)) (der (der (star n r)))) (starC r/x-starS r))/4/2^100| ≤
      1/2^85 := by
  simp only [starOk, AsIf.Cell.forceInts_eq] at ok
  have := below_sound ok cover
  rw [abs_div, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 4 by norm_num), abs_of_pos (show (0:ℝ) < 2^100 by positivity),
    div_div, div_le_iff₀ (by positivity)]
  refine this.trans ?_
  have : (ρ:ℝ) ≤ 2^15 := by exact_mod_cast small
  simp only [ev]; push_cast; norm_num; linarith

theorem kappa_le {n : ℕ} (hn : n < 2) : |1/4-(n:ℝ)^2| ≤ 2*(3/8) := by
  have n1 : (n:ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]; constructor <;> nlinarith

/-- From 8 to infinity. -/
theorem star_top {n : ℕ} (hn : n < 2) (ok : starOk n 16 1 (starRho 0) (star n 0) = true) {x : ℝ} (hx : 8 ≤ x) :
    |G n x - S n 0 x| ≤ 1/2^83/x ∧ |G' n x - S' n 0 x| ≤ 1/2^83/x := by
  have cov {y : ℝ} (hy : 8 ≤ y) : |(starC 0 : ℝ)/y-starS 0| ≤ 1 := by
    have y0 : 0 < y := by linarith
    have h1 : 16/y ≤ 2 := by rw [div_le_iff₀ y0]; linarith
    have h2 : 0 ≤ 16/y := by positivity
    simp only [starC, starS]
    norm_num
    rw [abs_le]; constructor <;> linarith
  have lim : Tendsto (fun x : ℝ => (starC 0 : ℝ)/x-starS 0) atTop (𝓝 (-1)) := by
    have h : Tendsto (fun x : ℝ => (starC 0 : ℝ)/x-starS 0) atTop (𝓝 (0-starS 0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).sub_const _
    simpa [starS] using h
  have l1 : Tendsto (S n 0) atTop (𝓝 1) := by
    have h := (((hasDerivAt_ev (star n 0) (-1)).continuousAt.tendsto.comp lim).div_const (2^100))
    have e : ev (star n 0) (-1) = 2^100 := by
      have := star_one n hn
      have : ((eval (star n 0) (-1) : ℤ) : ℝ) = 2^100 := by rw [this]; norm_num
      rw [← this, ← ev_int]; norm_num
    rw [e, div_self (by positivity)] at h
    exact h
  have l2 : Tendsto (S' n 0) atTop (𝓝 0) := by
    have a : Tendsto (fun x : ℝ => -((starC 0 : ℝ)/x^2)) atTop (𝓝 (-0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).neg
    have h := (a.mul ((hasDerivAt_ev (der (star n 0)) (-1)).continuousAt.tendsto.comp lim)).div_const (2^100)
    rw [neg_zero, zero_mul, zero_div] at h
    exact h
  obtain ⟨t1, t2⟩ := tendsto_G hn
  have t1 := t1.sub l1
  have t2 := t2.sub l2
  rw [sub_self] at t1 t2
  have H := liouville_top (d := fun x => G n x - S n 0 x) (d' := fun x => G' n x - S' n 0 x)
    (r := fun x => -(ev (starRes n (starC 0) (starS 0) (star n 0) (der (star n 0)) (der (der (star n 0)))) (starC 0/x-starS 0))/4/2^100)
    (a := 8) (β := 3/8) (ρ := 1/2^85) (by norm_num) (kappa_le hn) (by positivity)
    (fun y hy => (diff_eq hn (lt_of_lt_of_le (by norm_num) (mem_Ici.mp hy))).1)
    (fun y hy => (diff_eq hn (lt_of_lt_of_le (by norm_num) (mem_Ici.mp hy))).2) (fun y hy => res_small ok rho_ok.1 (cov hy)) t1 t2 hx
  have x0 : 0 < x := by linarith
  have e : exp (3/8/x)*(2*(1/2^85)/x) ≤ 1/2^83/x := by
    have h : exp (3/8/x) ≤ 2 := by
      have a : 3/8/x ≤ 1/2 := by rw [div_le_iff₀ x0]; linarith
      have b := add_one_le_exp (-(1/2) : ℝ)
      have c : exp (1/2:ℝ)*exp (-(1/2)) = 1 := by rw [← exp_add]; norm_num
      have d := exp_pos (1/2:ℝ)
      have := exp_le_exp.mpr a
      nlinarith
    calc _ ≤ 2*(2*(1/2^85)/x) := by gcongr
      _ = _ := by ring
  exact ⟨H.1.trans e, H.2.trans e⟩

/-- One range, from its right end. -/
theorem star_step {n r ρ : ℕ} (hn : n < 2) {a b ε : ℝ} (a2 : 2 ≤ a) (cover : ∀ x ∈ Icc a b, |(starC r : ℝ)/x-starS r| ≤ 1)
    (ok : starOk n (starC r) (starS r) ρ (star n r) = true) (small : ρ ≤ 2^15)
    (s0 : |G n b - S n r b| ≤ ε) (s1 : |G' n b - S' n r b| ≤ ε) {x : ℝ} (hx : x ∈ Icc a b) :
    |G n x - S n r x| ≤ 1.3*(4*ε + 1/2^85) ∧ |G' n x - S' n r x| ≤ 1.3*(4*ε + 1/2^85) := by
  have a0 : 0 < a := by linarith
  have x0 : 0 < x := a0.trans_le hx.1
  have b0 : 0 < b := x0.trans_le hx.2
  have H := liouville_down (d := fun x => G n x - S n r x) (d' := fun x => G' n x - S' n r x)
    (r := fun x => -(ev (starRes n (starC r) (starS r) (star n r) (der (star n r)) (der (der (star n r)))) (starC r/x-starS r))/4/2^100)
    (β := 3/8) (ρ := 1/2^85) a0 (kappa_le hn) (by positivity)
    (fun y hy => (diff_eq hn (a0.trans_le hy.1)).1) (fun y hy => (diff_eq hn (a0.trans_le hy.1)).2)
    (fun y hy => res_small ok small (cover y hy)) hx
  have i1 : 1/x ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (a2.trans hx.1)
  have i2 : 0 < 1/b := by positivity
  have i3 : 1/b ≤ 1/x := one_div_le_one_div_of_le x0 hx.2
  have e : exp (3/8*(1/x-1/b)) ≤ 1.3 := by
    have a : 3/8*(1/x-1/b) ≤ 3/16 := by linarith
    have b := add_one_le_exp (-(3/16) : ℝ)
    have c : exp (3/16:ℝ)*exp (-(3/16)) = 1 := by rw [← exp_add]; norm_num
    have d := exp_pos (3/16:ℝ)
    have := exp_le_exp.mpr a
    nlinarith
  have st : |2*(G n b - S n r b) - (G' n b - S' n r b)| + |G' n b - S' n r b| ≤ 4*ε := by
    have t := abs_sub (2*(G n b - S n r b)) (G' n b - S' n r b)
    rw [abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)] at t
    linarith
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans s0
  have B : exp (3/8*(1/x-1/b))*((|2*(G n b - S n r b) - (G' n b - S' n r b)| + |G' n b - S' n r b|) +
      2*(1/2^85)*(1/x-1/b)) ≤ 1.3*(4*ε + 1/2^85) := by
    refine mul_le_mul e ?_ (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) (by norm_num)
    have : 2*(1/2^85)*(1/x-1/b) ≤ 2*(1/2^85)*(1/2:ℝ) := by gcongr; linarith
    linarith
  exact ⟨H.1.trans B, H.2.trans B⟩

/-- The polynomials meet. -/
theorem meet {p q : List ℤ} {u v : ℝ} {a b : ℤ} (hu : u = a) (hv : v = b) {N : ℕ} (h : (eval p a - eval q b).natAbs ≤ N) :
    |ev p u - ev q v| ≤ N := by
  rw [hu, hv, ev_int, ev_int]
  have : ((eval p a - eval q b).natAbs : ℝ) ≤ N := by exact_mod_cast h
  rw [Nat.cast_natAbs] at this
  push_cast at this
  exact this

theorem star_near {n : ℕ} (hn : n < 2) {x : ℝ} : (8 ≤ x → |G n x - S n 0 x| ≤ 1/2^83/x) ∧
    (4 ≤ x → x ≤ 8 → |G n x - S n 1 x| ≤ 1/2^77) ∧ (2 ≤ x → x ≤ 4 → |G n x - S n 2 x| ≤ 1/2^77) := by
  have oks : starOk n 16 1 (starRho 0) (star n 0) = true ∧ starOk n 16 3 (starRho 1) (star n 1) = true ∧
      starOk n 8 3 (starRho 2) (star n 2) = true := by
    interval_cases n
    · exact star_ok0
    · exact star_ok1
  obtain ⟨-, r1, r2⟩ := rho_ok
  have at8 := star_top hn oks.1 (le_refl (8:ℝ))
  have second {x : ℝ} (hx : x ∈ Icc (4:ℝ) 8) : |G n x - S n 1 x| ≤ 1/2^82 ∧ |G' n x - S' n 1 x| ≤ 1/2^82 := by
    obtain ⟨j0, j1⟩ := star_join8 n hn
    have j0 := meet (u := 16/8-1) (v := 16/8-3) (by norm_num) (by norm_num) j0
    have j1 := meet (u := 16/8-1) (v := 16/8-3) (by norm_num) (by norm_num) j1
    have d0 : |S n 0 8 - S n 1 8| ≤ 1/2^92 := by
      unfold S
      rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), div_le_iff₀ (by positivity)]
      simp only [starC, starS]
      norm_num [-abs_nonneg] at j0 ⊢
      exact j0
    have d1 : |S' n 0 8 - S' n 1 8| ≤ 1/2^87 := by
      have e : S' n 0 8 - S' n 1 8 = -(ev (der (star n 0)) (16/8-1) - ev (der (star n 1)) (16/8-3))/2^102 := by
        unfold S'; simp only [starC, starS]; norm_num; ring
      rw [e, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2^102 by positivity), div_le_iff₀ (by positivity)]
      refine j1.trans ?_
      norm_num
    have h := star_step (ρ := starRho 1) (ε := 1/2^85) hn (by norm_num) (fun y hy => by
        have y0 : 0 < y := by linarith [hy.1]
        have h1 : 16/y ≤ 4 := by rw [div_le_iff₀ y0]; linarith [hy.1]
        have h2 : 2 ≤ 16/y := by rw [le_div_iff₀ y0]; linarith [hy.2]
        simp only [starC, starS]; norm_num
        rw [abs_le]; constructor <;> linarith) oks.2.1 r1
      ((abs_sub_le _ (S n 0 8) _).trans ((add_le_add at8.1 d0).trans (by norm_num)))
      ((abs_sub_le _ (S' n 0 8) _).trans ((add_le_add at8.2 d1).trans (by norm_num))) hx
    exact ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩
  refine ⟨fun h => (star_top hn oks.1 h).1, fun h1 h2 => (second ⟨h1, h2⟩).1.trans (by norm_num), fun h1 h2 => ?_⟩
  have at4 := second (x := 4) ⟨le_rfl, by norm_num⟩
  obtain ⟨j0, j1⟩ := star_join4 n hn
  have j0 := meet (u := 16/4-3) (v := 8/4-3) (by norm_num) (by norm_num) j0
  have j1 : |2*ev (der (star n 1)) (16/4-3) - ev (der (star n 2)) (8/4-3)| ≤ 2^15 := by
    rw [show (16/4-3:ℝ) = ((1:ℤ):ℝ) by norm_num, show (8/4-3:ℝ) = ((-1:ℤ):ℝ) by norm_num, ev_int, ev_int]
    have : ((2*eval (der (star n 1)) 1 - eval (der (star n 2)) (-1)).natAbs : ℝ) ≤ (2^15 : ℕ) := by exact_mod_cast j1
    rw [Nat.cast_natAbs] at this
    push_cast at this
    exact this.trans (by norm_num)
  have d0 : |S n 1 4 - S n 2 4| ≤ 1/2^92 := by
    unfold S
    rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), div_le_iff₀ (by positivity)]
    simp only [starC, starS]
    norm_num [-abs_nonneg] at j0 ⊢
    exact j0
  have d1 : |S' n 1 4 - S' n 2 4| ≤ 1/2^86 := by
    have e : S' n 1 4 - S' n 2 4 = -(2*ev (der (star n 1)) (16/4-3) - ev (der (star n 2)) (8/4-3))/2^101 := by
      unfold S'; simp only [starC, starS]; norm_num; ring
    rw [e, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2^101 by positivity), div_le_iff₀ (by positivity)]
    refine j1.trans ?_
    norm_num
  have h := star_step (ρ := starRho 2) (r := 2) (ε := 1.1/2^82) hn (by norm_num) (fun y hy => by
      have y0 : 0 < y := by linarith [hy.1]
      have h1 : 8/y ≤ 4 := by rw [div_le_iff₀ y0]; linarith [hy.1]
      have h2 : 2 ≤ 8/y := by rw [le_div_iff₀ y0]; linarith [hy.2]
      simp only [starC, starS]; norm_num
      rw [abs_le]; constructor <;> linarith) oks.2.2 r2
    ((abs_sub_le _ (S n 1 4) _).trans ((add_le_add at4.1 d0).trans (by norm_num)))
    ((abs_sub_le _ (S' n 1 4) _).trans ((add_le_add at4.2 d1).trans (by norm_num))) ⟨h1, h2⟩
  exact h.1.trans (by norm_num)

/-! ### The tables of the C code -/

/-- The range of `r`. -/
def InRange (r : ℕ) (x : ℝ) : Prop := (r = 0 ∧ 8 ≤ x) ∨ (r = 1 ∧ 4 ≤ x ∧ x ≤ 8) ∨ (r = 2 ∧ 2 ≤ x ∧ x ≤ 4)

theorem InRange.arg {r : ℕ} {x : ℝ} (h : InRange r x) : 2 ≤ x ∧ |(starC r : ℝ)/x-starS r| ≤ 1 := by
  have x2 : 2 ≤ x := by rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> linarith
  have x0 : 0 < x := by linarith
  refine ⟨x2, ?_⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ <;> simp only [starC, starS]
  · have h1 : 16/x ≤ 2 := by rw [div_le_iff₀ x0]; linarith
    have h2 : 0 ≤ 16/x := by positivity
    norm_num; rw [abs_le]; constructor <;> linarith
  · have h1 : 16/x ≤ 4 := by rw [div_le_iff₀ x0]; linarith
    have h2 : 2 ≤ 16/x := by rw [le_div_iff₀ x0]; linarith
    norm_num; rw [abs_le]; constructor <;> linarith
  · have h1 : 8/x ≤ 4 := by rw [div_le_iff₀ x0]; linarith
    have h2 : 2 ≤ 8/x := by rw [le_div_iff₀ x0]; linarith
    norm_num; rw [abs_le]; constructor <;> linarith

theorem far_table {n r : ℕ} (hn : n < 2) {x : ℝ} (h : InRange r x) :
    |Erf.poly (farT n r) (starC r/x-starS r) - G n x| ≤ 0.51/2^48 := by
  obtain ⟨t0, t1, t2⟩ := table_far n hn
  obtain ⟨s0, s1, s2⟩ := star_near hn (x := x)
  have t : AsIf.BesselI.tableOk (farT n r) (2^100) (star n r) = true := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have s : |G n x - S n r x| ≤ 1/2^77 := by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩
    · refine (s0 h).trans ?_
      rw [div_le_iff₀ (by linarith)]
      calc (1:ℝ)/2^83 ≤ 1/2^77*8 := by norm_num
        _ ≤ _ := by gcongr
    · exact s1 h h'
    · exact s2 h h'
  have a := tableOk_sound t h.arg.2
  unfold S at s
  rw [abs_sub_comm] at s
  refine (abs_sub_le _ _ _).trans ((add_le_add a s).trans ?_)
  norm_num

end AsIfReal.BesselK
