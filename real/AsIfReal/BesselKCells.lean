import AsIfReal.BesselKFar
import AsIfReal.BesselITools
import AsIf.MathCore.BesselKCells

/-!
What the chain of cells of `AsIf/MathCore/BesselKCells.lean` proves about `K_0` and `K_1`: an approximate solution that is good
at the right end of a cell is good on the whole cell, because errors hardly grow towards smaller `x`.
-/

namespace AsIfReal.BesselK
open Real Set
open AsIf AsIf.Erf AsIf.BesselK AsIf.Poly AsIfReal.Erf
open AsIf.BesselI (der times)
open AsIf.Cell (forceInts_eq)
open AsIf.Sweep (forceNat_eq)
open AsIf.EFT.Lane (forceInt_eq)
open BesselI (ev_add ev_scale ev_times hasDerivAt_ev sqrt_shift abs_le_pair system_down)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### The functions -/

/-- `e^x*K_n x` for `v = true`, and `K_n x` for `v = false`. -/
noncomputable def Y (v : Bool) (n : ℕ) (x : ℝ) : ℝ := cond v (exp x) 1*besselK n x
noncomputable def sg (v : Bool) : ℝ := cond v 1 0

theorem factor_pos (v : Bool) (x : ℝ) : 0 < cond v (exp x) 1 := by cases v <;> simp [exp_pos]

theorem hasDerivAt_factor (v : Bool) (x : ℝ) : HasDerivAt (fun x => cond v (exp x) 1) (sg v*cond v (exp x) 1) x := by
  cases v
  · simpa [sg] using hasDerivAt_const x (1:ℝ)
  · simpa [sg] using Real.hasDerivAt_exp x

theorem hasDerivAt_Y0 (v : Bool) {x : ℝ} (hx : 0 < x) : HasDerivAt (Y v 0) (sg v*Y v 0 x - Y v 1 x) x :=
  ((hasDerivAt_factor v x).mul (hasDerivAt_K0 hx)).congr_deriv (by unfold Y; ring)

theorem hasDerivAt_Y1 (v : Bool) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Y v 1) (sg v*Y v 1 x - Y v 0 x - Y v 1 x/x) x :=
  ((hasDerivAt_factor v x).mul (hasDerivAt_K1 hx)).congr_deriv (by unfold Y; ring)

theorem Y0_pos (v : Bool) {x : ℝ} (hx : 0 < x) : 0 < Y v 0 x := mul_pos (factor_pos v x) (K0_pos hx)
theorem Y1_pos (v : Bool) {x : ℝ} (hx : 0 < x) : 0 < Y v 1 x := mul_pos (factor_pos v x) (K1_pos hx)
theorem Y0_le_Y1 (v : Bool) {x : ℝ} (hx : 0 < x) : Y v 0 x ≤ Y v 1 x :=
  mul_le_mul_of_nonneg_left (K0_le_K1 hx) (factor_pos v x).le

theorem sg_le (v : Bool) : 0 ≤ sg v ∧ sg v ≤ 1 := by cases v <;> simp [sg]

theorem Y0_anti (v : Bool) : AntitoneOn (Y v 0) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun y hy => (hasDerivAt_Y0 v hy).continuousAt.continuousWithinAt)
    (fun y hy => ?_) fun y hy => ?_ <;> rw [interior_Ioi, mem_Ioi] at hy
  · exact (hasDerivAt_Y0 v hy).differentiableAt.differentiableWithinAt
  · rw [(hasDerivAt_Y0 v hy).deriv]
    have := mul_le_of_le_one_left (Y0_pos v hy).le (sg_le v).2
    linarith [Y0_le_Y1 v hy]

/-- `x*K_1 x` does not vanish at 0. -/
theorem Y1_ge (v : Bool) {x : ℝ} (hx : 0 < x) (h2 : x ≤ 2) : 1/(8*x) ≤ Y v 1 x := by
  have k := (K1_near hx).1
  have e : 1/8 ≤ cond v (exp x) 1*exp (-x) := by
    cases v
    · have a : exp (-2) ≤ exp (-x) := exp_le_exp.mpr (by linarith)
      have b := exp_one_lt_d9
      have c : exp 2 * exp (-2) = 1 := by rw [← exp_add]; norm_num
      have d : exp 2 = exp 1*exp 1 := by rw [← exp_add]; norm_num
      have p := exp_pos (1:ℝ)
      have p2 := exp_pos (-2:ℝ)
      have u : exp 2 ≤ 8 := by rw [d]; nlinarith
      rw [Bool.cond_false, one_mul]
      nlinarith
    · rw [Bool.cond_true, ← exp_add, add_neg_cancel, exp_zero]; norm_num
  calc 1/(8*x) = 1/8/x := by field_simp
    _ ≤ cond v (exp x) 1*exp (-x)/x := by gcongr
    _ = cond v (exp x) 1*(exp (-x)/x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k (factor_pos v x).le

/-! ### Errors from the right to the left -/

/-- The errors `d` and `e` of an approximate solution for `Y v 0` and `Y v 1`. The residual is `r`. -/
structure Err (σ : ℝ) (d e r : ℝ → ℝ) (l b M : ℝ) : Prop where
  d' : ∀ x ∈ Icc l b, HasDerivAt d (σ*d x - e x) x
  e' : ∀ x ∈ Icc l b, HasDerivAt e (σ*e x - d x - e x/x + r x) x
  small : ∀ x ∈ Icc l b, |x*r x| ≤ M

theorem exp_le_inv {u : ℝ} (h : u < 1) : exp u ≤ 1/(1-u) := by
  have := add_one_le_exp (-u)
  rw [exp_neg] at this
  have p := exp_pos u
  rw [le_div_iff₀ (by linarith)]
  calc exp u*(1-u) ≤ exp u*(exp u)⁻¹ := mul_le_mul_of_nonneg_left (by linarith) p.le
    _ = 1 := mul_inv_cancel₀ p.ne'

/-- `K_n x` for large `x`. -/
theorem Err.plain {d e r : ℝ → ℝ} {l b M : ℝ} (h : Err 0 d e r l b M) (l0 : 0 < l) (M0 : 0 ≤ M) {x : ℝ} (hx : x ∈ Icc l b) :
    √(d x^2+e x^2) ≤ exp ((1+1/l)*(b-l))*(√(d b^2+e b^2) + M*(b-l)/l) := by
  have S := system_down (β := 1+1/l) (ρ := M/l) h.d' h.e' (by positivity) (by positivity) (fun y hy => by
    have y0 : 0 < y := l0.trans_le hy.1
    have s : |r y| ≤ M/l := by
      have := h.small y hy
      rw [abs_mul, abs_of_pos y0] at this
      rw [le_div_iff₀ l0]
      nlinarith [abs_nonneg (r y), hy.1]
    have w : -(e y*r y) ≤ M/l*√(d y^2+e y^2) := by
      have h := neg_abs_le (e y*r y)
      rw [abs_mul] at h
      have := mul_le_mul s (abs_le_pair (d y) (e y)).2 (abs_nonneg _) (div_nonneg M0 l0.le)
      linarith
    have g : e y^2/y ≤ e y^2/l := by gcongr; exact hy.1
    have g2 : 0 ≤ d y^2/l := by positivity
    have q : 2*(d y*e y) ≤ d y^2 + e y^2 := by nlinarith [sq_nonneg (d y - e y)]
    have : -(d y*(0*d y - e y) + e y*(0*e y - d y - e y/y + r y)) = 2*(d y*e y) + e y^2/y + -(e y*r y) := by ring
    rw [this, show (1+1/l)*(d y^2+e y^2) = d y^2 + e y^2 + d y^2/l + e y^2/l by ring]
    linarith) hx
  have k : b - x ≤ b - l := by linarith [hx.1]
  have k0 : 0 ≤ b - x := by linarith [hx.2]
  refine S.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left k (by positivity))) ?_ (by positivity) (exp_pos _).le)
  have : M/l*(b-x) ≤ M*(b-l)/l := by rw [div_mul_eq_mul_div]; gcongr
  linarith

/-- `e^x*K_n x` for large `x`. The bound hardly grows with the weight `√x`. -/
theorem Err.scaled {d e r : ℝ → ℝ} {l b M : ℝ} (h : Err 1 d e r l b M) (l0 : 0 < l) (M0 : 0 ≤ M) {x : ℝ} (hx : x ∈ Icc l b) :
    √(d x^2+e x^2) ≤ exp ((b-l)/(8*l^2))*(√(b/l)*(√(d b^2+e b^2) + M*(b-l)/l)) := by
  have hb : l ≤ b := hx.1.trans hx.2
  have b0 := l0.trans_le hb
  have x0 := l0.trans_le hx.1
  have rl := sqrt_pos.mpr l0
  have dw {f : ℝ → ℝ} {f' y : ℝ} (y0 : 0 < y) (hf : HasDerivAt f f' y) :
      HasDerivAt (fun y => √y*f y) (1/(2*√y)*f y + √y*f') y := (hasDerivAt_sqrt y0.ne').mul hf
  have join (y : ℝ) (y0 : 0 ≤ y) : (√y*d y)^2 + (√y*e y)^2 = y*(d y^2+e y^2) := by
    rw [mul_pow, mul_pow, sq_sqrt y0]; ring
  have S := system_down (d := fun y => √y*d y) (e := fun y => √y*e y) (β := 1/(8*l^2)) (ρ := M/√l)
    (fun y hy => dw (l0.trans_le hy.1) (h.d' y hy)) (fun y hy => dw (l0.trans_le hy.1) (h.e' y hy)) (by positivity)
    (by positivity) (fun y hy => by
      have y0 : 0 < y := l0.trans_le hy.1
      have ry := sqrt_pos.mpr y0
      have r2 := sq_sqrt y0.le
      rw [join y y0.le, sqrt_mul y0.le]
      have e1 : -(√y*d y*(1/(2*√y)*d y + √y*(1*d y - e y)) + √y*e y*(1/(2*√y)*e y + √y*(1*e y - d y - e y/y + r y))) =
          (e y^2 - d y^2)/2 - y*(d y - e y)^2 - e y*(y*r y) := by
        have a1 : √y*d y*(1/(2*√y)*d y) = d y^2/2 := by field_simp
        have a2 : √y*e y*(1/(2*√y)*e y) = e y^2/2 := by field_simp
        have a3 : √y*√y = y := by rw [← sq, r2]
        calc _ = -(√y*d y*(1/(2*√y)*d y) + √y*e y*(1/(2*√y)*e y) + (√y*√y)*(d y*(1*d y - e y) + e y*(1*e y - d y - e y/y + r y))) := by ring
          _ = _ := by rw [a1, a2, a3]; field_simp; ring
      rw [e1]
      have k1 : (e y^2 - d y^2)/2 - y*(d y - e y)^2 ≤ 1/(8*l^2)*(y*(d y^2+e y^2)) := by
        have c1 : (e y^2 - d y^2)/2 - y*(d y - e y)^2 ≤ (d y^2+e y^2)/(8*y) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (4*y*(e y - d y) - (e y + d y)), sq_nonneg (e y - d y)]
        refine c1.trans ?_
        have c2 : 1/(8*y) ≤ 1/(8*l^2)*y := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hy.1]
        calc (d y^2+e y^2)/(8*y) = 1/(8*y)*(d y^2+e y^2) := by ring
          _ ≤ 1/(8*l^2)*y*(d y^2+e y^2) := mul_le_mul_of_nonneg_right c2 (by positivity)
          _ = _ := by ring
      have k2 : -(e y*(y*r y)) ≤ M/√l*(√y*√(d y^2+e y^2)) := by
        have a := neg_abs_le (e y*(y*r y))
        rw [abs_mul] at a
        have b1 : |e y| * |y*r y| ≤ √(d y^2+e y^2)*M :=
          mul_le_mul (abs_le_pair (d y) (e y)).2 (h.small y hy) (abs_nonneg _) (sqrt_nonneg _)
        have b2 : M ≤ M/√l*√y := by
          rw [div_mul_eq_mul_div, le_div_iff₀ rl]
          exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hy.1) M0
        have b3 := mul_le_mul_of_nonneg_left b2 (sqrt_nonneg (d y^2+e y^2))
        linarith [show M/√l*(√y*√(d y^2+e y^2)) = √(d y^2+e y^2)*(M/√l*√y) by ring]
      linarith) hx
  rw [join x x0.le, join b b0.le, sqrt_mul x0.le, sqrt_mul b0.le] at S
  have rx := sqrt_pos.mpr x0
  have rb := sqrt_pos.mpr b0
  have lx := sqrt_le_sqrt hx.1
  have k : b - x ≤ b - l := by linarith [hx.1]
  have k0 : 0 ≤ b - x := by linarith [hx.2]
  have N0 := sqrt_nonneg (d b^2+e b^2)
  have one : 1 ≤ √b/√l := by rw [le_div_iff₀ rl, one_mul]; exact sqrt_le_sqrt hb
  have m1 : √l*√(d x^2+e x^2) ≤ exp ((b-l)/(8*l^2))*(√b*√(d b^2+e b^2) + M/√l*(b-l)) := by
    calc _ ≤ √x*√(d x^2+e x^2) := mul_le_mul_of_nonneg_right lx (sqrt_nonneg _)
      _ ≤ _ := S
      _ ≤ _ := by
        refine mul_le_mul (exp_le_exp.mpr ?_) ?_ (by positivity) (exp_pos _).le
        · rw [div_mul_eq_mul_div, one_mul]; gcongr
        · have : M/√l*(b-x) ≤ M/√l*(b-l) := by gcongr
          linarith
  have m2 : √b*√(d b^2+e b^2) + M/√l*(b-l) ≤ √l*(√b/√l*(√(d b^2+e b^2) + M*(b-l)/l)) := by
    have c1 : √l*(√b/√l*(√(d b^2+e b^2) + M*(b-l)/l)) = √b*√(d b^2+e b^2) + √b*(M*(b-l)/l) := by field_simp
    have c2 : M/√l*(b-l) = √l*(M*(b-l)/l) := by
      have : (√l)^2 = l := sq_sqrt l0.le
      field_simp
      rw [this]
    rw [c1, c2]
    have : 0 ≤ M*(b-l)/l := div_nonneg (mul_nonneg M0 (by linarith)) l0.le
    have := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hb) this
    linarith
  rw [sqrt_div b0.le]
  refine le_of_mul_le_mul_left (m1.trans ?_) rl
  calc _ ≤ exp ((b-l)/(8*l^2))*(√l*(√b/√l*(√(d b^2+e b^2) + M*(b-l)/l))) := mul_le_mul_of_nonneg_left m2 (exp_pos _).le
    _ = _ := by ring

/-- Below 2, with the weight `4x` for the second function. -/
theorem Err.low {σ : ℝ} (σ0 : 0 ≤ σ) {d e r : ℝ → ℝ} {l b M : ℝ} (h : Err σ d e r l b M) (l0 : 0 < l) (M0 : 0 ≤ M)
    {x : ℝ} (hx : x ∈ Icc l b) :
    √(d x^2+(4*x*e x)^2) ≤ exp ((1/(8*l) + 2*b)*(b-l))*(√(d b^2+(4*b*e b)^2) + 4*M*(b-l)) := by
  have b0 : 0 < b := l0.trans_le (hx.1.trans hx.2)
  have S := system_down (e := fun y => 4*y*e y) (e' := fun y => 4*1*e y + 4*y*(σ*e y - d y - e y/y + r y)) (β := 1/(8*l) + 2*b)
    (ρ := 4*M) h.d' (fun y hy => (((hasDerivAt_id y).const_mul 4).mul (h.e' y hy))) (by positivity) (by positivity) (fun y hy => by
      have y0 : 0 < y := l0.trans_le hy.1
      obtain ⟨f, hf⟩ : ∃ f, f = 4*y*e y := ⟨_, rfl⟩
      have ey : e y = f/(4*y) := by rw [hf]; field_simp
      have e1 : -(d y*(σ*d y - e y) + 4*y*e y*(4*1*e y + 4*y*(σ*e y - d y - e y/y + r y))) =
          -(σ*(d y^2+f^2)) + d y*f*(1/(4*y)+4*y) - f*(4*(y*r y)) := by
        rw [← hf, ey]; field_simp; ring
      rw [e1, ← hf]
      have q : d y*f ≤ (d y^2+f^2)/2 := by nlinarith [sq_nonneg (d y - f)]
      have k1 : d y*f*(1/(4*y)+4*y) ≤ (1/(8*l) + 2*b)*(d y^2+f^2) := by
        have g : 1/(4*y)+4*y ≤ 2*(1/(8*l) + 2*b) := by
          have : 1/(4*y) ≤ 1/(4*l) := by gcongr; exact hy.1
          have t : 2*(1/(8*l)) = 1/(4*l) := by field_simp; norm_num
          linarith [hy.2]
        calc _ ≤ (d y^2+f^2)/2*(1/(4*y)+4*y) := mul_le_mul_of_nonneg_right q (by positivity)
          _ ≤ (d y^2+f^2)/2*(2*(1/(8*l) + 2*b)) := mul_le_mul_of_nonneg_left g (by positivity)
          _ = _ := by ring
      have k2 : -(f*(4*(y*r y))) ≤ 4*M*√(d y^2+f^2) := by
        have a := neg_abs_le (f*(4*(y*r y)))
        rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 4 by norm_num)] at a
        have b1 : |f| * (4 * |y*r y|) ≤ √(d y^2+f^2)*(4*M) :=
          mul_le_mul (abs_le_pair (d y) f).2 (by linarith [h.small y hy]) (by positivity) (sqrt_nonneg _)
        linarith
      have : 0 ≤ σ*(d y^2+f^2) := by positivity
      linarith) hx
  have k : b - x ≤ b - l := by linarith [hx.1]
  have k0 : 0 ≤ b - x := by linarith [hx.2]
  exact S.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left k (by positivity)))
    (by have := mul_le_mul_of_nonneg_left k (show 0 ≤ 4*M by positivity); linarith) (by positivity) (exp_pos _).le)

/-! ### One cell -/

/-- The width of a cell. -/
noncomputable def wid (s : ℕ) : ℝ := 2^s/2^53

theorem wid_eq (s : ℕ) : wid s = (zA s : ℝ)/zC s ∧ (0:ℝ) < zA s ∧ (0:ℝ) < zC s ∧ (s ≤ 53 → zA s = 1) := by
  refine ⟨?_, by unfold zA; positivity, by unfold zC; positivity, fun h => by unfold zA; rw [Nat.sub_eq_zero_of_le h, pow_zero]⟩
  unfold wid zA zC; push_cast
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]; congr 1; omega

theorem ev_res (v : Bool) (a A C : ℕ) (p q r : List ℤ) (t : ℝ) : ev (res v a A C p q r) t =
    cond v (2*C*((a+t)*ev r t + ev q t) - A*(2*((a+t)*ev q t) + ev p t)) (4*C^2*((a+t)*ev r t + ev q t) - (a+t)*ev p t) := by
  cases v
  · rw [res, Bool.cond_false, Bool.cond_false, ev_add, ev_scale, ev_add, ev_scale, ev_times, ev_times]; push_cast; ring
  · rw [res, Bool.cond_true, Bool.cond_true, ev_add, ev_scale, ev_add, ev_scale, ev_add, ev_scale, ev_times, ev_times]; push_cast; ring

/-- The second function of a cell. -/
noncomputable def second (v : Bool) (s : ℕ) (p : List ℤ) (t : ℝ) : ℝ := sg v*ev p t - 2/wid s*ev (der p) t

theorem cell_err {v : Bool} {a s R : ℕ} (a17 : 17 ≤ a) (hs : v = true ∨ s ≤ 53) {p : List ℤ}
    (hR : total (res v a (zA s) (zC s) p (der p) (der (der p))) ≤ R) (κ : ℝ) :
    Err (sg v) (fun x => ev p (2*x/wid s-a) - κ*Y v 0 x) (fun x => second v s p (2*x/wid s-a) - κ*Y v 1 x)
      (fun x => -(ev (res v a (zA s) (zC s) p (der p) (der (der p))) (2*x/wid s-a))/(cond v (zA s) (2*zC s)*x))
      (wid s*(a-1)/2) (wid s*(a+1)/2) (R/cond v (zA s) (2*zC s)) := by
  obtain ⟨e, A0, C0, A1⟩ := wid_eq s
  have a0 : (17:ℝ) ≤ a := by exact_mod_cast a17
  have z0 : 0 < wid s := by rw [e]; positivity
  have pos {x : ℝ} (hx : x ∈ Icc (wid s*(a-1)/2) (wid s*(a+1)/2)) : 0 < x :=
    lt_of_lt_of_le (by have : (0:ℝ) < a-1 := by linarith
                       positivity) hx.1
  have lin (x : ℝ) : HasDerivAt (fun x : ℝ => 2*x/wid s-a) (2/wid s) x := by
    have h : HasDerivAt (fun x : ℝ => 2*x/wid s-a) (2*1/wid s) x := (((hasDerivAt_id x).const_mul 2).div_const (wid s)).sub_const (a:ℝ)
    exact h.congr_deriv (by ring)
  have dp (x : ℝ) : HasDerivAt (fun x => ev p (2*x/wid s-a)) (ev (der p) (2*x/wid s-a)*(2/wid s)) x := (hasDerivAt_ev p _).comp x (lin x)
  have dq (x : ℝ) : HasDerivAt (fun x => ev (der p) (2*x/wid s-a)) (ev (der (der p)) (2*x/wid s-a)*(2/wid s)) x :=
    (hasDerivAt_ev (der p) _).comp x (lin x)
  have D0 : (0:ℝ) < ((cond v (zA s) (2*zC s) : ℕ) : ℝ) := by
    cases v
    · rw [Bool.cond_false]; push_cast; linarith
    · exact A0
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact ((dp x).sub ((hasDerivAt_Y0 v (pos hx)).const_mul κ)).congr_deriv (by unfold second; ring)
  · have x0 := pos hx
    have h := (((dp x).const_mul (sg v)).sub ((dq x).const_mul (2/wid s))).sub ((hasDerivAt_Y1 v x0).const_mul κ)
    refine h.congr_deriv ?_
    rw [ev_res, show (a:ℝ) + (2*x/wid s-a) = 2*x/wid s by ring]
    unfold second
    generalize ev (der (der p)) (2*x/wid s-a) = r'
    generalize ev (der p) (2*x/wid s-a) = q'
    generalize ev p (2*x/wid s-a) = p'
    rw [e]
    rcases hs with rfl | hs
    · simp only [sg, Bool.cond_true]
      field_simp; ring
    · rw [A1 hs]
      cases v
      · simp only [sg, Bool.cond_false]; push_cast
        field_simp; ring
      · simp only [sg, Bool.cond_true]; push_cast
        field_simp; ring
  · have x0 := pos hx
    have t1 : |2*x/wid s-a| ≤ 1 := by
      have u1 : (a:ℝ)-1 ≤ 2*x/wid s := by rw [le_div_iff₀ z0]; linarith [hx.1]
      have u2 : 2*x/wid s ≤ a+1 := by rw [div_le_iff₀ z0]; linarith [hx.2]
      rw [abs_le]; constructor <;> linarith
    have h := (ev_total (res v a (zA s) (zC s) p (der p) (der (der p))) t1).trans (Nat.cast_le.mpr hR)
    rw [show ∀ N D : ℝ, x*(-N/(D*x)) = -(N/D) by intro N D; field_simp, abs_neg, abs_div, abs_of_pos D0]
    gcongr

/-- The state at a point: the values from the polynomials and a bound of their errors. -/
def Hold (low v : Bool) (U : ℕ) (x : ℝ) (P Q : ℤ) (E : ℕ) : Prop :=
  √((P - 2^U*Y v 0 x)^2 + (cond low (4*x) 1*(Q - 2^U*Y v 1 x))^2) ≤ E

/-- The polynomials of a cell are within `2^-72` of the functions. -/
def CellOk (v : Bool) (U a s : ℕ) (c d : ℤ) : Prop := ∀ x ∈ Icc (wid s*(a-1)/2) (wid s*(a+1)/2),
  |ev (AsIf.BesselK.poly v a s c d) (2*x/wid s-a) - 2^U*Y v 0 x| ≤ 2^U*Y v 0 x/2^72 ∧
  |ev (poly1 v a s c d) (2*x/wid s-a)/zA s - 2^U*Y v 1 x| ≤ 2^U*Y v 1 x/2^72

theorem nat_div_lt (m n : ℕ) (h : 0 < n) : (m:ℝ)/n ≤ ((m/n : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast h)]
  exact_mod_cast (Nat.lt_div_mul_add h |>.le.trans (by rw [Nat.add_mul, Nat.one_mul]))

/-- The growth over a cell, as the kernel counts it. `N` is the error at the right end with the jumps. -/
theorem grown_low {v : Bool} {n s E J I R : ℕ} (n16 : 16 ≤ n) (n30 : n ≤ 30) (hs : s ≤ 50) {N : ℝ}
    (hN : N ≤ E + J + 2*(n+1+1)*I/zC s) :
    exp ((1/(8*(wid s*(((n+1 : ℕ) : ℝ)-1)/2)) + 2*(wid s*(((n+1 : ℕ) : ℝ)+1)/2))*(wid s*(((n+1 : ℕ) : ℝ)+1)/2-wid s*(((n+1 : ℕ) : ℝ)-1)/2))*
      (N + 4*(R/cond v (zA s) (2*zC s))*(wid s*(((n+1 : ℕ) : ℝ)+1)/2-wid s*(((n+1 : ℕ) : ℝ)-1)/2)) ≤
      grown true v (n+1) (zA s) (zC s) E J I R := by
  obtain ⟨e, -, C0, A1⟩ := wid_eq s
  have A1 := A1 (by omega)
  have C8 : 8 ≤ zC s := by
    unfold zC; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) (show 3 ≤ 53-s by omega))
  rw [A1] at e
  unfold grown
  rw [A1, Bool.cond_true, Nat.add_sub_cancel]
  generalize wid s = z at *
  generalize zC s = C at *
  subst e
  have n16' : (16:ℝ) ≤ n := by exact_mod_cast n16
  have np : (0:ℝ) < n := by linarith
  have C8' : (8:ℝ) ≤ C := by exact_mod_cast C8
  have big : 4*n*(n+1+1) < (4*n-1)*(C*C) := by
    have : 64 ≤ C*C := Nat.mul_le_mul C8 C8
    calc 4*n*(n+1+1) ≤ 4*n*32 := Nat.mul_le_mul_left _ (by omega)
      _ < (4*n-1)*64 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have den : (((4*n-1)*(C*C) - 4*n*(n+1+1) : ℕ) : ℝ) = (4*n-1)*C^2 - 4*n*(n+2) := by
    rw [Nat.cast_sub big.le, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have den0 : (0:ℝ) < (4*n-1)*C^2 - 4*n*(n+2) := by rw [← den]; exact_mod_cast Nat.sub_pos_of_lt big
  have ue : (1/(8*(((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)-1)/2)) + 2*(((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)+1)/2))*
      (((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)+1)/2-((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)-1)/2) = 1 - ((4*n-1)*C^2 - 4*n*(n+2))/(4*n*C^2) := by
    push_cast; simp only [add_sub_cancel_right]; field_simp; ring
  have w : ((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)+1)/2-((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)-1)/2 = 1/C := by push_cast; field_simp; ring
  rw [ue, w]
  have ex := exp_le_inv (u := 1 - ((4*n-1)*C^2 - 4*n*(n+2))/(4*n*C^2)) (by
    have : 0 < ((4*n-1)*C^2 - 4*n*(n+2))/(4*n*(C:ℝ)^2) := by positivity
    linarith)
  rw [sub_sub_cancel, one_div_div] at ex
  have i1 := nat_div_lt (2*(n+1+1)*I) C (by omega)
  have i2 : 4*((R:ℝ)/((cond v 1 (2*C) : ℕ) : ℝ))*(1/C) ≤ ((cond v (4*R/C) (2*R/(C*C)) : ℕ) : ℝ) + 1 := by
    cases v
    · have := nat_div_lt (2*R) (C*C) (by positivity)
      simp only [Bool.cond_false]
      refine le_trans (le_of_eq ?_) this
      push_cast; field_simp; ring
    · have := nat_div_lt (4*R) C (by omega)
      simp only [Bool.cond_true]
      refine le_trans (le_of_eq ?_) this
      push_cast; field_simp
  generalize cond v (4*R/C) (2*R/(C*C)) = X at *
  generalize 4*((R:ℝ)/((cond v 1 (2*C) : ℕ) : ℝ))*(1/C) = X' at *
  have i3 := nat_div_lt ((E + J + 2*(n+1+1)*I/C + X + 3)*(4*n*(C*C))) ((4*n-1)*(C*C) - 4*n*(n+1+1)) (Nat.sub_pos_of_lt big)
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ i3
  rw [den]
  have sum : N + X' ≤ ((E + J + 2*(n+1+1)*I/C + X + 3 : ℕ) : ℝ) := by push_cast at i1 ⊢; linarith
  calc _ ≤ exp (1 - ((4*n-1)*C^2 - 4*n*(n+2))/(4*n*C^2))*((E + J + 2*(n+1+1)*I/C + X + 3 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left sum (exp_pos _).le
    _ ≤ 4*n*C^2/((4*n-1)*C^2 - 4*n*(n+2))*((E + J + 2*(n+1+1)*I/C + X + 3 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right ex (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

theorem grown_scaled {n s E J I R : ℕ} (n16 : 16 ≤ n) (hs : 51 ≤ s) {N : ℝ} (N0 : 0 ≤ N) (hN : N ≤ E + J + I + 1) :
    exp ((wid s*(((n+1 : ℕ) : ℝ)+1)/2-wid s*(((n+1 : ℕ) : ℝ)-1)/2)/(8*(wid s*(((n+1 : ℕ) : ℝ)-1)/2)^2))*
      (√(wid s*(((n+1 : ℕ) : ℝ)+1)/2/(wid s*(((n+1 : ℕ) : ℝ)-1)/2))*
        (N + R/zA s*(wid s*(((n+1 : ℕ) : ℝ)+1)/2-wid s*(((n+1 : ℕ) : ℝ)-1)/2)/(wid s*(((n+1 : ℕ) : ℝ)-1)/2))) ≤
      grown false true (n+1) (zA s) (zC s) E J I R := by
  obtain ⟨e, A0, C0, -⟩ := wid_eq s
  have C4 : zC s ≤ 4 := by unfold zC; exact Nat.pow_le_pow_right (by decide) (show 53-s ≤ 2 by omega)
  have A1 : 1 ≤ zA s := Nat.one_le_two_pow
  unfold grown
  rw [Bool.cond_false, Bool.cond_true, Nat.add_sub_cancel]
  generalize wid s = z at *
  generalize zC s = C at *
  generalize zA s = A at *
  subst e
  have n0 : (16:ℝ) ≤ n := by exact_mod_cast n16
  have np : (0:ℝ) < n := by linarith
  have big : C < 2*A*(n*n) := by
    have : 256 ≤ n*n := Nat.mul_le_mul n16 n16
    calc C < 2*1*256 := by omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ A1) this
  have den : ((2*A*(n*n) - C : ℕ) : ℝ) = 2*A*n^2 - C := by rw [Nat.cast_sub big.le]; push_cast; ring
  have den0 : (0:ℝ) < 2*A*n^2 - C := by rw [← den]; exact_mod_cast Nat.sub_pos_of_lt big
  have ue : ((A:ℝ)/C*(((n+1 : ℕ) : ℝ)+1)/2-A/C*(((n+1 : ℕ) : ℝ)-1)/2)/(8*(A/C*(((n+1 : ℕ) : ℝ)-1)/2)^2) =
      1 - (2*A*n^2 - C)/(2*A*n^2) := by push_cast; simp only [add_sub_cancel_right]; field_simp; ring
  have ue2 : (A:ℝ)/C*(((n+1 : ℕ) : ℝ)+1)/2/(A/C*(((n+1 : ℕ) : ℝ)-1)/2) = (n+2)/n := by push_cast; simp only [add_sub_cancel_right]; field_simp; ring
  have ue3 : (R:ℝ)/A*(A/C*(((n+1 : ℕ) : ℝ)+1)/2-A/C*(((n+1 : ℕ) : ℝ)-1)/2)/(A/C*(((n+1 : ℕ) : ℝ)-1)/2) = R/A*(2/n) := by
    push_cast; simp only [add_sub_cancel_right]; field_simp; ring
  rw [ue, ue2, ue3]
  have ex := exp_le_inv (u := 1 - (2*A*n^2 - C)/(2*A*(n:ℝ)^2)) (by
    have : 0 < (2*A*n^2 - C)/(2*A*(n:ℝ)^2) := by positivity
    linarith)
  rw [sub_sub_cancel, one_div_div] at ex
  have rt : √(((n:ℝ)+2)/n) ≤ (n+1)/n := by
    rw [sqrt_le_left (by positivity), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have i2 : (R:ℝ)/A*(2/n) ≤ ((R/(8*A) : ℕ) : ℝ) + 1 := by
    refine le_trans ?_ (nat_div_lt R (8*A) (by omega))
    have : (2:ℝ)/n ≤ 1/8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc (R:ℝ)/A*(2/n) ≤ R/A*(1/8) := by gcongr
      _ = _ := by push_cast; field_simp
  have i3 := nat_div_lt ((E + J + I + R/(8*A) + 3)*(2*A*n*(n+1))) (2*A*(n*n) - C) (Nat.sub_pos_of_lt big)
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ i3
  rw [den]
  have sum : N + R/A*(2/n) ≤ ((E + J + I + R/(8*A) + 3 : ℕ) : ℝ) := by push_cast at i2 ⊢; linarith
  have R0 : 0 ≤ (R:ℝ)/A*(2/n) := by positivity
  calc _ ≤ (2*A*(n:ℝ)^2)/(2*A*n^2 - C)*((n+1)/n*((E + J + I + R/(8*A) + 3 : ℕ) : ℝ)) :=
        mul_le_mul ex (mul_le_mul rt sum (by linarith) (by positivity)) (by positivity) (by positivity)
    _ = _ := by push_cast; field_simp

theorem grown_plain {n s E J I R : ℕ} (n16 : 16 ≤ n) (hs : 51 ≤ s) (hs' : s ≤ 53) {N : ℝ} (N0 : 0 ≤ N) (hN : N ≤ E + J + I + 1) :
    exp ((1+1/(wid s*(((n+1 : ℕ) : ℝ)-1)/2))*(wid s*(((n+1 : ℕ) : ℝ)+1)/2-wid s*(((n+1 : ℕ) : ℝ)-1)/2))*
        (N + R/((2*zC s : ℕ) : ℝ)*(wid s*(((n+1 : ℕ) : ℝ)+1)/2-wid s*(((n+1 : ℕ) : ℝ)-1)/2)/(wid s*(((n+1 : ℕ) : ℝ)-1)/2)) ≤
      grown false false (n+1) (zA s) (zC s) E J I R := by
  obtain ⟨e, -, C0, A1⟩ := wid_eq s
  have A1 := A1 hs'
  have C3 : zC s = 1 ∨ zC s = 2 ∨ zC s = 4 := by unfold zC; interval_cases s <;> simp
  rw [A1] at e
  unfold grown
  rw [Bool.cond_false, Bool.cond_false, Nat.add_sub_cancel, show n+1-3 = n-2 by omega]
  generalize wid s = z at *
  generalize zC s = C at *
  subst e
  have n0 : (16:ℝ) ≤ n := by exact_mod_cast n16
  have np : (0:ℝ) < n := by linarith
  have n2 : ((n-2 : ℕ) : ℝ) = n-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have ue : (1+1/(((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)-1)/2))*(((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)+1)/2-((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)-1)/2) =
      1/C + 2/n := by push_cast; simp only [add_sub_cancel_right]; field_simp; ring
  have ue3 : (R:ℝ)/((2*C : ℕ) : ℝ)*(((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)+1)/2-((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)-1)/2)/(((1:ℕ):ℝ)/C*(((n+1 : ℕ) : ℝ)-1)/2) =
      R/(C*n) := by push_cast; simp only [add_sub_cancel_right]; field_simp; ring
  rw [ue, ue3]
  have e2 : exp (2/n) ≤ n/(n-2) := by
    have h := exp_le_inv (u := 2/(n:ℝ)) (by rw [div_lt_one (by linarith)]; linarith)
    refine h.trans (le_of_eq ?_)
    have : (n:ℝ)-2 ≠ 0 := by linarith
    field_simp
  have e1 : exp (1/C) ≤ ((cond (Nat.beq C 1) 2719 (cond (Nat.beq C 2) 1649 1285) : ℕ) : ℝ)/1000 := by
    have one := exp_one_lt_d9
    rcases C3 with rfl | rfl | rfl
    · norm_num [Nat.beq]; linarith
    · have h : exp ((1:ℝ)/2)^2 = exp 1 := by rw [← exp_natCast_mul]; norm_num
      have p := exp_pos ((1:ℝ)/2)
      norm_num [Nat.beq] at *; nlinarith
    · have h : exp ((1:ℝ)/4)^4 = exp 1 := by rw [← exp_natCast_mul]; norm_num
      have p := exp_pos ((1:ℝ)/4)
      by_contra c
      have c : (1285:ℝ)/1000 < exp (1/4) := by norm_num [Nat.beq] at c ⊢; linarith
      have := pow_lt_pow_left₀ c (by norm_num) (show 4 ≠ 0 by norm_num)
      norm_num at *; linarith
  generalize cond (Nat.beq C 1) 2719 (cond (Nat.beq C 2) 1649 1285) = G at *
  have i2 : (R:ℝ)/(C*n) ≤ ((R/(16*C) : ℕ) : ℝ) + 1 := by
    have : 0 < C := by omega
    refine le_trans ?_ (nat_div_lt R (16*C) (by omega))
    push_cast; rw [mul_comm (16:ℝ)]; gcongr
  have i3 := nat_div_lt ((E + J + I + R/(16*C) + 3)*(G*n)) (1000*(n-2)) (by omega)
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ i3
  have sum : N + R/(C*n) ≤ ((E + J + I + R/(16*C) + 3 : ℕ) : ℝ) := by push_cast at i2 ⊢; linarith
  have R0 : 0 ≤ (R:ℝ)/(C*n) := by positivity
  have n2' : (0:ℝ) < n-2 := by linarith
  rw [exp_add]
  calc _ ≤ (G:ℝ)/1000*(n/(n-2))*((E + J + I + R/(16*C) + 3 : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul e1 e2 (exp_pos _).le (by positivity)) sum (by linarith) (by positivity)
    _ = _ := by push_cast [n2]; field_simp

/-- The shape of the cells that the three chains use. -/
def Shape (low v : Bool) (a s : ℕ) : Prop :=
  17 ≤ a ∧ cond low (a ≤ 31 ∧ s ≤ 50) (51 ≤ s ∧ (v = true ∨ s ≤ 53))

theorem ev_poly1 (v : Bool) (a s : ℕ) (c d : ℤ) (t : ℝ) : ev (poly1 v a s c d) t/zA s = second v s (AsIf.BesselK.poly v a s c d) t := by
  obtain ⟨e, A0, C0, -⟩ := wid_eq s
  rw [poly1, ev_add, ev_scale, second, e]
  cases v
  · simp only [Bool.cond_false, sg, ev]; push_cast; field_simp; ring
  · simp only [Bool.cond_true, sg, ev_scale]; push_cast; field_simp; ring

set_option maxHeartbeats 1000000 in
theorem step_sound {low v : Bool} {U a s E : ℕ} {c d P Q : ℤ} {f : ℤ → ℤ → ℕ → Bool} (h : step low v U a s c d P Q E f = true)
    (sh : Shape low v a s) (start : Hold low v U (wid s*(a+1)/2) P Q E) :
    CellOk v U a s c d ∧ ∃ P' Q' E', f P' Q' E' = true ∧ Hold low v U (wid s*(a-1)/2) P' Q' E' := by
  obtain ⟨a17, sh⟩ := sh
  obtain ⟨ez, A0, C0, A1⟩ := wid_eq s
  have A0' : 0 < zA s := by exact_mod_cast A0
  have z0 : 0 < wid s := by rw [ez]; positivity
  have a0 : (17:ℝ) ≤ a := by exact_mod_cast a17
  simp only [step, forceNat_eq, polyI_eq, forceInts_eq, totalN_eq, Arc.evalI_eq, forceInt_eq, add_zero, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs : v = true ∨ s ≤ 53 := by
    cases low
    · exact sh.2
    · exact .inr (by have := sh.2; omega)
  have p1 := ev_poly1 v a s c d
  unfold CellOk
  generalize AsIf.BesselK.poly v a s c d = p at *
  generalize hR : total (res v a (zA s) (zC s) p (der p) (der (der p))) = R at *
  have err := cell_err a17 hs hR.le (2^U)
  obtain ⟨l, hl⟩ : ∃ l, l = wid s*(a-1)/2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = wid s*(a+1)/2 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; have : (0:ℝ) < a-1 := by linarith
                        positivity
  have lb : l ≤ b := by rw [hl, hb]; have : wid s*(a-1) ≤ wid s*(a+1) := mul_le_mul_of_nonneg_left (by linarith) z0.le
                        linarith
  have b0 := l0.trans_le lb
  have tb : 2*b/wid s-a = 1 := by rw [hb]; field_simp; ring
  have tl : 2*l/wid s-a = -1 := by rw [hl]; field_simp; ring
  have M0 : 0 ≤ (R:ℝ)/cond v (zA s) (2*zC s) := div_nonneg (Nat.cast_nonneg _) (by cases v <;> simp)
  have at1 : ev p 1 = (eval p 1 : ℤ) := by rw [← ev_int]; norm_num
  have at2 : ev (der p) 1 = (eval (der p) 1 : ℤ) := by rw [← ev_int]; norm_num
  have at3 : ev p (-1) = (eval p (-1) : ℤ) := by rw [← ev_int]; norm_num
  have at4 : ev (der p) (-1) = (eval (der p) (-1) : ℤ) := by rw [← ev_int]; norm_num
  -- `other` is the second function, rounded down
  have oth (u w : ℤ) (t : ℝ) (hu : ev p t = u) (hw : ev (der p) t = w) :
      |(other v (zA s) (zC s) u w : ℝ) - second v s p t| ≤ cond low 0 1 := by
    have e : second v s p t = ((cond v u 0 : ℤ) : ℝ) + ((-((2*zC s : ℕ) : ℤ)*w : ℤ) : ℝ)/zA s := by
      unfold second; rw [hu, hw, ez]
      cases v <;> simp only [sg, Bool.cond_true, Bool.cond_false] <;> push_cast <;> field_simp <;> ring
    rw [e, other, Int.cast_add, add_sub_add_left_eq_sub]
    cases low
    · exact floor_near _ A0'
    · rw [A1 (by have := sh.2; omega)]; simp
  have o1 := oth _ _ _ at1 at2
  have o2 := oth _ _ _ at3 at4
  generalize eval p 1 = u at *
  generalize eval (der p) 1 = w at *
  generalize eval p (-1) = u' at *
  generalize eval (der p) (-1) = w' at *
  generalize other v (zA s) (zC s) u w = o at *
  generalize other v (zA s) (zC s) u' w' = o' at *
  -- the errors at the right end
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = cond low (4*b) 1 := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; cases low <;> simp; linarith
  have N1 : √((u - 2^U*Y v 0 b)^2 + (W*(second v s p 1 - 2^U*Y v 1 b))^2) ≤
      E + (P-u).natAbs + W*((Q-o).natAbs + cond low 0 1) := by
    unfold Hold at start
    rw [← hb, ← hW] at start
    have t := sqrt_shift (P - 2^U*Y v 0 b) (W*(Q - 2^U*Y v 1 b)) (u - P) (W*(second v s p 1 - Q))
    rw [show (P:ℝ) - 2^U*Y v 0 b + (u - P) = u - 2^U*Y v 0 b by ring,
      show W*(Q - 2^U*Y v 1 b) + W*(second v s p 1 - Q) = W*(second v s p 1 - 2^U*Y v 1 b) by ring, abs_mul, abs_of_pos W0] at t
    have g1 : |(u:ℝ) - P| = ((P-u).natAbs : ℝ) := by rw [abs_sub_comm, Nat.cast_natAbs]; push_cast; rfl
    have g2 : |second v s p 1 - Q| ≤ ((Q-o).natAbs : ℝ) + cond low 0 1 := by
      have a := abs_sub_le (second v s p 1) (o:ℝ) Q
      rw [abs_sub_comm (second v s p 1) (o:ℝ), abs_sub_comm (o:ℝ) (Q:ℝ)] at a
      rw [Nat.cast_natAbs]; push_cast; linarith
    have := mul_le_mul_of_nonneg_left g2 W0.le
    linarith
  generalize (P-u).natAbs = J at *
  generalize (Q-o).natAbs = I at *
  generalize hG : grown low v a (zA s) (zC s) E J I R = E' at *
  -- the errors on the cell
  have key : ∀ x ∈ Icc l b, √((ev p (2*x/wid s-a) - 2^U*Y v 0 x)^2 +
      (cond low (4*x) 1*(second v s p (2*x/wid s-a) - 2^U*Y v 1 x))^2) ≤ E' := by
    intro x hx
    obtain ⟨n, rfl⟩ : ∃ n, a = n+1 := ⟨a-1, by omega⟩
    rw [← hG]
    rw [← hl, ← hb] at err
    cases low
    · simp only [Bool.cond_false, one_mul] at N1 hW ⊢
      rw [hW, one_mul] at N1
      simp only [one_mul] at N1
      cases v
      · have e := err.plain l0 M0 hx
        simp only [tb, at1] at e
        refine e.trans ?_
        rw [hl, hb]
        exact grown_plain (by omega) sh.1 (by simpa using sh.2) (sqrt_nonneg _) (by rw [← hb]; linarith)
      · have e := err.scaled l0 M0 hx
        simp only [tb, at1] at e
        refine e.trans ?_
        rw [hl, hb]
        exact grown_scaled (by omega) sh.1 (sqrt_nonneg _) (by rw [← hb]; linarith)
    · simp only [Bool.cond_true] at N1 hW ⊢
      rw [hW, add_zero] at N1
      have e := err.low (sg_le v).1 l0 M0 hx
      simp only [tb, at1] at e
      refine e.trans ?_
      have h1 := sh.1
      rw [hl, hb]
      rw [hb] at N1
      refine grown_low (by omega) (by omega) sh.2 (N1.trans (le_of_eq ?_))
      rw [ez, A1 (by have := sh.2; omega)]; push_cast; field_simp; ring
  have hE : (E':ℝ)*2^73 ≤ u := by exact_mod_cast h1
  have parts {x : ℝ} (hx : x ∈ Icc l b) := key x hx
  refine ⟨fun x hx => ?_, u', o', E'+1, h3, ?_⟩
  · rw [← hl, ← hb] at hx
    have x0 := l0.trans_le hx.1
    have k := key x hx
    obtain ⟨k0, k1⟩ := abs_le_pair (ev p (2*x/wid s-a) - 2^U*Y v 0 x)
      (cond low (4*x) 1*(second v s p (2*x/wid s-a) - 2^U*Y v 1 x))
    have k0 := k0.trans k
    have k1 := k1.trans k
    have kb := (abs_le_pair (ev p (2*b/wid s-a) - 2^U*Y v 0 b)
      (cond low (4*b) 1*(second v s p (2*b/wid s-a) - 2^U*Y v 1 b))).1.trans (key b ⟨lb, le_rfl⟩)
    rw [tb, at1] at kb
    have mono : (2:ℝ)^U*Y v 0 b ≤ 2^U*Y v 0 x :=
      mul_le_mul_of_nonneg_left (Y0_anti v (mem_Ioi.mpr x0) (mem_Ioi.mpr b0) hx.2) (by positivity)
    have E0 : (0:ℝ) ≤ E' := Nat.cast_nonneg _
    have least : (E':ℝ) ≤ 2^U*Y v 0 x/2^72 := by
      rw [le_div_iff₀ (by positivity)]
      have := (abs_le.mp kb).2
      have : (E':ℝ)*2^73 = E'*2^72 + E'*2^72 := by ring
      have : (E':ℝ) ≤ E'*2^72 := le_mul_of_one_le_right E0 (by norm_num)
      linarith
    refine ⟨k0.trans least, ?_⟩
    rw [p1]
    cases low
    · rw [Bool.cond_false, one_mul] at k1
      refine (k1.trans least).trans ?_
      gcongr
      exact Y0_le_Y1 v x0
    · rw [Bool.cond_true, abs_mul, abs_of_pos (show 0 < 4*x by positivity)] at k1
      have x2 : x ≤ 2 := by
        refine hx.2.trans ?_
        have a31 : (a:ℝ) ≤ 31 := by exact_mod_cast sh.1
        have : wid s ≤ 1/8 := by
          unfold wid
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          calc (2:ℝ)^s*8 ≤ 2^50*8 := by gcongr; norm_num; exact sh.2
            _ = _ := by norm_num
        rw [hb]; nlinarith
      have u1 : (E':ℝ)*2^73 ≤ 2^U := by
        have := h2; rw [Bool.cond_true, Nat.ble_eq] at this; exact_mod_cast this
      have y := Y1_ge v x0 x2
      have : 4*x*|second v s p (2*x/wid s-a) - 2^U*Y v 1 x| ≤ 4*x*(2^U*Y v 1 x/2^72) := by
        refine k1.trans ?_
        have : (2:ℝ)^U*(1/(8*x)) ≤ 2^U*Y v 1 x := mul_le_mul_of_nonneg_left y (by positivity)
        calc (E':ℝ) = E'*2^73/2^73 := by field_simp
          _ ≤ 2^U/2^73 := by gcongr
          _ = 4*x*(2^U*(1/(8*x))/2^72) := by field_simp; norm_num
          _ ≤ _ := by gcongr
      exact le_of_mul_le_mul_left this (by positivity)
  · have k := key l ⟨le_rfl, lb⟩
    unfold Hold
    rw [← hl]
    rw [tl, at3] at k
    have t := sqrt_shift (u' - 2^U*Y v 0 l) (cond low (4*l) 1*(second v s p (-1) - 2^U*Y v 1 l)) 0
      (cond low (4*l) 1*(o' - second v s p (-1)))
    rw [add_zero, abs_zero, add_zero, ← mul_add,
      show second v s p (-1) - 2^U*Y v 1 l + (o' - second v s p (-1)) = o' - 2^U*Y v 1 l by ring] at t
    have g : |cond low (4*l) 1*((o':ℝ) - second v s p (-1))| ≤ 1 := by
      cases low
      · simpa using o2
      · have : (o':ℝ) - second v s p (-1) = 0 := abs_eq_zero.mp (le_antisymm o2 (abs_nonneg _))
        rw [this, mul_zero, abs_zero]; exact zero_le_one
    push_cast
    linarith

/-! ### The chain -/

/-- The cells `i, i-1, ...` lie next to each other. -/
theorem cell_next (v : Bool) {i : ℕ} (h : v = false → i < 520) :
    wid (cellS v (i+1))*(cellA v (i+1)-1)/2 = wid (cellS v i)*(cellA v i+1)/2 := by
  have low {i : ℕ} : wid ((i+1)/8)*(((17+2*((i+1)%8) : ℕ) : ℝ)-1)/2 = wid (i/8)*(((17+2*(i%8) : ℕ) : ℝ)+1)/2 := by
    unfold wid
    rcases (show (i+1)/8 = i/8 ∧ (i+1)%8 = i%8+1 ∨ (i+1)/8 = i/8+1 ∧ (i+1)%8 = 0 ∧ i%8 = 7 by omega) with ⟨a, b⟩ | ⟨a, b, c⟩
    · rw [a, b]; push_cast; ring
    · rw [a, b, c, pow_succ]; push_cast; ring
  unfold cellS cellA
  cases v
  · rcases Nat.lt_trichotomy i 423 with c | rfl | c
    · rw [Bool.false_or, Bool.false_or, Nat.blt_eq.mpr (by omega), Nat.blt_eq.mpr (by omega)]
      simp only [Bool.cond_true]; exact low
    · norm_num [wid, Nat.blt, Nat.ble]
    · have a : Nat.blt i 424 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
      have b : Nat.blt (i+1) 424 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
      rw [Bool.false_or, Bool.false_or, a, b]
      simp only [Bool.cond_false]
      rw [show i+1-416 = i-416+1 by omega]; push_cast; ring
  · simp only [Bool.true_or, Bool.cond_true]; exact low

theorem cells_sound {low v : Bool} {U : ℕ} {f : ℤ → ℤ → ℕ → Bool} {l : List (ℤ × ℤ)} {i E : ℕ} {P Q : ℤ}
    (h : cells low v U i l P Q E f = true) (len : l.length ≤ i+1)
    (sh : ∀ j ≤ i, i < j + l.length → Shape low v (cellA v j) (cellS v j)) (hv : v = false → i < 520)
    (start : Hold low v U (wid (cellS v i)*(cellA v i+1)/2) P Q E) :
    (∀ j c, l[j]? = some c → CellOk v U (cellA v (i-j)) (cellS v (i-j)) c.1 c.2) ∧
    ∃ P' Q' E', f P' Q' E' = true ∧ (l = [] ∨ Hold low v U (wid (cellS v (i+1-l.length))*(cellA v (i+1-l.length)-1)/2) P' Q' E') := by
  induction l generalizing i P Q E with
  | nil => exact ⟨fun j c hc => by simp at hc, P, Q, E, h, .inl rfl⟩
  | cons w l ih =>
    simp only [cells, forceNat_eq] at h
    rw [List.length_cons] at len
    obtain ⟨ok, P', Q', E', h', hold⟩ := step_sound h (sh i le_rfl (by rw [List.length_cons]; omega)) start
    rcases l with _ | ⟨w', l⟩
    · refine ⟨fun j c hc => ?_, P', Q', E', h', .inr hold⟩
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc; exact ok
      · simp at hc
    · rw [List.length_cons] at len
      obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
      rw [Nat.add_sub_cancel] at h'
      obtain ⟨all, P2, Q2, E2, h2, hold2⟩ := ih h' (by rw [List.length_cons]; omega)
        (fun j hj hj' => sh j (by omega) (by rw [List.length_cons]; omega)) (fun e => by have := hv e; omega)
        (by rw [← cell_next v (fun e => by have := hv e; omega)]; exact hold)
      refine ⟨fun j c hc => ?_, P2, Q2, E2, h2, .inr ?_⟩
      · rcases j with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc; exact ok
        · rw [List.getElem?_cons_succ] at hc
          have := all j c hc
          rwa [show k+1-(j+1) = k-j by omega]
      · rcases hold2 with c | c
        · simp at c
        · rwa [show k+1+1-(w::w'::l).length = k+1-(w'::l).length by simp only [List.length_cons]; omega]

end AsIfReal.BesselK
