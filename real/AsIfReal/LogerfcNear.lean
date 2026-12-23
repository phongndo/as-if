import AsIfReal.Erfcx
import AsIfReal.Softplus
import AsIfReal.Logcosh
import AsIfReal.Asinh
import AsIfReal.Exprel
import AsIf.MathCore.LogerfcModel
import AsIf.MathCore.LogerfcLog

/-!
The makers of `LogerfcModel.lean` enclose their functions, and the errors of the two logarithm functions of the code.
`Logerfc.lean` and `Logndtr.lean` use both.
-/

set_option autoImplicit false

namespace AsIfReal.Logerfc
open AsIf AsIf.Sigmoid1 AsIf.Logerfc AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Poly Real Softsign AsIfReal.Erf AsIfReal.Sigmoid1
open AsIf.Sweep (forceNat_eq)
open AsIf.Erfcx (oddFact)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Makers -/

section Makers
variable {R n : ℕ} {y v w : ℝ} {t u : Near} {f : Near → Bool}

theorem times_is (h : |y| ≤ 1) (ht : Is y t v) {a c x : ℕ} (hc : 0 < c) {V : ℝ} (hV : |V - v*(a/c)| * 2^100 ≤ x)
    (ok : times a c x t f = true) : ∃ m, Is y m V ∧ f m = true := by
  rw [AsIf.Logerfc.times, hold_eq] at ok
  refine ⟨_, ?_, ok⟩
  unfold Is at *
  dsimp only
  have d := line_div hc h (scaleP (a:ℤ) t.p)
  rw [line_scale, show (scaleP (a:ℤ) t.p).length = t.p.length by simp [scaleP], Int.cast_natCast] at d
  have g := floor_div (a := t.e*a) (b := c) hc
  have C : (0:ℝ) < c := by exact_mod_cast hc
  generalize line (divP c (scaleP (a:ℤ) t.p)) y = D at *
  generalize line t.p y = L at *
  have e : V*2^100 - D = (V - v*(a/c))*2^100 + (v*2^100 - L)*(a/c) + (a*L/c - D) := by field_simp; ring
  have b1 : |(V - v*(a/c))*2^100| ≤ (x:ℝ) := by rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]; exact hV
  have b2 : |(v*2^100 - L)*((a:ℝ)/c)| ≤ (t.e:ℝ)*a/c := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (a:ℝ)/c by positivity), mul_div_assoc]; gcongr
  have s1 := abs_add_le ((V - v*(a/c))*2^100 + (v*2^100 - L)*(a/c)) (a*L/c - D)
  have s2 := abs_add_le ((V - v*(a/c))*2^100) ((v*2^100 - L)*(a/c))
  rw [e]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at g ⊢
  linarith

theorem polyAt_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) (l : List ℤ) {f : Near → Bool}
    (ok : polyAt R n t l f = true) : ∃ m, Is y m (ev l v/2^110) ∧ f m = true := by
  induction l generalizing f with
  | nil => rw [polyAt] at ok; exact ⟨_, by unfold Is; simp [line, ev], ok⟩
  | cons c l ih =>
    rw [polyAt] at ok
    obtain ⟨u, hu, ok⟩ := ih ok
    obtain ⟨m, hm, ok⟩ := mul_is h hR ht hu ok
    rw [hold_eq] at ok
    refine ⟨_, ?_, ok⟩
    unfold Is at *
    dsimp only
    rw [line_add]
    simp only [line, mul_zero, add_zero]
    have g := Erf.floor_near c (M := 2^10) (by decide)
    rw [show ((2^10 : ℕ) : ℝ) = 2^10 by norm_num] at g
    generalize ((c/((2^10 : ℕ) : ℤ) : ℤ) : ℝ) = q at *
    generalize line m.p y = L at *
    have e : ev (c::l) v/2^110*2^100 - (q + L) = (v*(ev l v/2^110)*2^100 - L) - (q - c/2^10) := by
      rw [ev]; ring
    rw [e]
    have s := abs_sub (v*(ev l v/2^110)*2^100 - L) (q - c/2^10)
    rw [Nat.cast_add, Nat.cast_one]
    linarith

theorem logAt_is (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ht : Is y t v) {l : ℕ} (ok : logAt R n l t f = true) :
    0 < v ∧ ∃ m, Is y m (Real.log v) ∧ f m = true := by
  rw [logAt, forceNat_eq] at ok
  exact Softplus.log_is h hR ht ok

/-- A model with a larger bound. -/
theorem widen {m : Near} {e : ℕ} {V : ℝ} (hm : Is y m v) (h : |V - v| * 2^100 ≤ e) : Is y ⟨m.p, m.e + e⟩ V := by
  unfold Is at *
  dsimp only
  have s := abs_add_le ((V - v)*2^100) (v*2^100 - line m.p y)
  rw [show (V - v)*2^100 + (v*2^100 - line m.p y) = V*2^100 - line m.p y by ring, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^100 by positivity)] at s
  rw [Nat.cast_add]; linarith

theorem negate_is {m : Near} (hm : Is y m v) : Is y ⟨scaleP (-1) m.p, m.e⟩ (-v) := by
  unfold Is at *
  dsimp only
  rw [line_scale, show -v*2^100 - ((-1 : ℤ) : ℝ)*line m.p y = -(v*2^100 - line m.p y) by push_cast; ring, abs_neg]
  exact hm

end Makers

/-- The number `c/2^k` as a model. -/
theorem exact_is {y V : ℝ} {c : ℤ} {e : ℕ} (h : |V*2^100 - (c:ℝ)| ≤ (e:ℝ)) : Is y ⟨[c], e⟩ V := by
  unfold Is
  simp only [line, mul_zero, add_zero]
  exact h

/-! ### The tail around the points of the table -/

theorem cellAt_is {R n c : ℕ} {y : ℝ} (hR : R ≤ 2^79) (h : |y| ≤ R/2^80) {z : ℤ} {f : Near → ℕ → Bool}
    (ok : cellAt c R n z f = true) : ∃ (i : ℕ) (s : ℝ) (m : Near), i ≤ limOf c ∧ |s| ≤ 1 ∧ (z:ℝ)/2^80 + y = i/32 + s/32 ∧
      Is y m (ev (tailPoly c i) s/2^110) ∧ f m i = true := by
  rw [cellAt, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨hi, ok⟩ := ok
  generalize ((2*z + ((2^75 : ℕ) : ℤ))/((2^76 : ℕ) : ℤ)).toNat = i at *
  rw [hold_eq, Bool.and_eq_true, Nat.ble_eq, tailI_eq] at ok
  obtain ⟨nt, ok⟩ := ok
  have ht : Is y ⟨[(z - ((i*2^75 : ℕ) : ℤ))*((2^25 : ℕ) : ℤ), ((2^105 : ℕ) : ℤ)], 0⟩ (32*(z/2^80 + y) - i) := by
    unfold Is
    simp only [line]
    have e : (32*((z:ℝ)/2^80 + y) - i)*2^100 - ((((z - ((i*2^75 : ℕ) : ℤ))*((2^25 : ℕ) : ℤ) : ℤ) : ℝ) +
        y*((((2^105 : ℕ) : ℤ) : ℝ) + y*0)) = 0 := by
      push_cast; ring
    rw [e]; simp
  have s1 := is_norm h ht
  have nt : ((AsIf.Sigmoid1.norm R [(z - ((i*2^75 : ℕ) : ℤ))*((2^25 : ℕ) : ℤ), ((2^105 : ℕ) : ℤ)] : ℕ) : ℝ) ≤
      ((2^100 : ℕ) : ℝ) := Nat.cast_le.mpr nt
  dsimp only at s1 nt
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)] at s1
  rw [show ((2^100 : ℕ) : ℝ) = 2^100 by norm_num] at nt
  obtain ⟨m, hm, ok⟩ := polyAt_is h hR ht _ ok
  refine ⟨i, _, m, hi, ?_, by ring, hm, ok⟩
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^100 by positivity)
  rw [Nat.cast_zero, add_zero] at s1
  rw [one_mul]
  exact s1.trans nt

/-- The Gaussian relative to a point of the table is at most `e`. -/
theorem bell_top {c i : ℕ} (hc : c = 1 ∨ c = 2) (hi : i ≤ limOf c) {s : ℝ} (hs : |s| ≤ 1) : bell c i (i/32+s/32) ≤ 3 := by
  have top : c*(limOf c+1) ≤ 1024 := by rcases hc with rfl | rfl <;> decide
  have t1 := abs_le.mp hs
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  refine (exp_le_exp.mpr (?_ : _ ≤ (1:ℝ))).trans (by linarith [exp_one_lt_d9])
  have cc : (c:ℝ)*(i+1) ≤ 1024 := by exact_mod_cast (show c*(i+1) ≤ 1024 by nlinarith)
  have sq : -(s*(2*i+s)) ≤ 2*(i+1) := by nlinarith
  have := mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ c by positivity)
  rw [show -((c:ℝ)*((i/32+s/32)^2-(i/32)^2))/2 = c*(-(s*(2*i+s)))/2048 by ring]
  linarith

/-- The tail in terms of the point of the table. -/
theorem tailAt_bell (c i : ℕ) (q x : ℝ) : tailAt c q x = bell c i x*mills c x*q*exp (-(c*(i/32)^2)/2) := by
  unfold tailAt bell
  rw [show q*(exp (-(c*x^2)/2)*mills c x) = q*mills c x*exp (-(c*x^2)/2) by ring,
    show -((c:ℝ)*x^2)/2 = -(c*(x^2-(i/32)^2))/2 + -(c*(i/32)^2)/2 by ring, exp_add]
  ring

/-- **`-log` of a tail.** -/
theorem fall_makes {c K : ℕ} {q : ℝ} (hc : c = 1 ∨ c = 2) (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 < q) (q2 : q ≤ 2) (n l : ℕ) :
    Makes (fallAt c K n l) (fun x => 0 ≤ x) (fun x => -Real.log (tailAt c q x)) := by
  intro R z f hR ok y hy x0
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  have c0 : 0 < c := by omega
  unfold fallAt at ok
  obtain ⟨i, s, v, hi, hs, ex, hv, ok⟩ := cellAt_is hR hy ok
  rw [ex] at x0 ⊢
  have T := tail_near hc hi hs
  have G := bell_top hc hi hs
  have G0 : 0 < bell c i (i/32+s/32) := exp_pos _
  have M0 := mills_pos c0 (i/32+s/32 : ℝ)
  have M2 := mills_two c0 x0
  dsimp only
  rw [tailAt_bell c i]
  generalize bell c i (i/32+s/32) = g at *
  generalize mills c (i/32+s/32) = μ at *
  generalize ev (tailPoly c i) s/2^110 = P at *
  have B0 : 0 < g*μ := mul_pos G0 M0
  have B6 : g*μ ≤ 3*2 := mul_le_mul G M2 M0.le (by norm_num)
  obtain ⟨w, hw, ok⟩ := times_is y1 hv (V := g*μ*q) (c := 2^98) (by decide) (by
    rw [Nat.cast_pow, Nat.cast_ofNat, show g*μ*q - P*(K/2^98) = -((P - g*μ)*(K/2^98)) + g*μ*(q - K/2^98) by ring]
    have k3 : |(K:ℝ)/2^98| ≤ 3 := by
      have := abs_sub q (q - K/2^98)
      rw [sub_sub_cancel, abs_of_pos q0] at this
      linarith [show (1:ℝ)/2^97 ≤ 1 by norm_num]
    have a := Erf.mul_le_abs T k3
    have b := Erf.mul_le_abs (show |g*μ| ≤ 6 by rw [abs_of_pos B0]; linarith) hq
    have s := abs_add_le (-((P - g*μ)*(K/2^98))) (g*μ*(q - K/2^98))
    rw [abs_neg] at s
    refine (mul_le_mul_of_nonneg_right (s.trans (add_le_add a b)) (by positivity)).trans ?_
    norm_num) ok
  obtain ⟨-, L, hL, ok⟩ := logAt_is hy hR hw ok
  rw [hold_eq] at ok
  refine ⟨_, 0, ?_, ok⟩
  have E : -Real.log (g*μ*q*exp (-(c*(i/32)^2)/2)) = -Real.log (g*μ*q) + c*i^2/2048 := by
    rw [Real.log_mul (mul_pos B0 q0).ne' (exp_pos _).ne', Real.log_exp]; ring
  rw [E, zpow_zero, div_one]
  have nl := negate_is hL
  unfold Is at nl ⊢
  dsimp only at nl ⊢
  rw [line_add]
  simp only [line, mul_zero, add_zero]
  rw [show (-Real.log (g*μ*q) + c*i^2/2048)*2^100 - (((c*i^2*2^89 : ℕ) : ℤ) + line (scaleP (-1) L.p) y) =
    -Real.log (g*μ*q)*2^100 - line (scaleP (-1) L.p) y by push_cast; ring]
  exact nl

/-- The tail itself, relative to `2^-e`. -/
theorem massAt_is {R n c K : ℕ} {y q : ℝ} (hR : R ≤ 2^79) (h : |y| ≤ R/2^80) (hc : c = 1 ∨ c = 2) (hq : |q - K/2^98| ≤ 1/2^97)
    (q0 : 0 < q) (q2 : q ≤ 2) {z : ℤ} (x0 : 0 ≤ (z:ℝ)/2^80 + y) {f : Near → ℕ → Bool} (ok : massAt c K R n z f = true) :
    ∃ m e, Is y m (2^e*tailAt c q (z/2^80 + y)) ∧ f m e = true := by
  have y1 : |y| ≤ 1 := (small_of h hR).trans (by norm_num)
  unfold massAt at ok
  obtain ⟨i, s, v, hi, hs, ex, hv, ok⟩ := cellAt_is hR h ok
  rw [ex] at x0 ⊢
  rw [forceNat_eq] at ok
  obtain ⟨T, Y⟩ := gauss_tail hc hi hs x0
  unfold tailAt
  generalize exp (-(c*(i/32+s/32)^2)/2)*mills c (i/32+s/32) = V at *
  generalize ev (tailPoly c i) s/2^110 = P at *
  obtain ⟨w, hw, ok⟩ := times_is y1 hv (V := 2^(gaussAt c i).2*(q*V)) (c := 2^208) (by decide) (by
    generalize (gaussAt c i).1 = a at *
    generalize (2:ℝ)^(gaussAt c i).2 = E at *
    rw [show (((K*a : ℕ) : ℝ))/((2^208 : ℕ) : ℝ) = K/2^98*(a/2^110) by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^208 = 2^98*2^110 by rw [← pow_add]]; field_simp]
    rw [show E*(q*V) - P*(K/2^98*(a/2^110)) = -((a/2^110*P - E*V)*q) + a/2^110*P*(q - K/2^98) by ring]
    have A := Erf.mul_le_abs T (show |q| ≤ 2 by rwa [abs_of_pos q0])
    have B := Erf.mul_le_abs Y hq
    have s := abs_add_le (-((a/2^110*P - E*V)*q)) (a/2^110*P*(q - K/2^98))
    rw [abs_neg] at s
    refine (mul_le_mul_of_nonneg_right (s.trans (add_le_add A B)) (by positivity)).trans ?_
    norm_num) ok
  rw [forceNat_eq] at ok
  exact ⟨w, _, hw, ok⟩

theorem two_is (y : ℝ) : Is y (const ((2^101 : ℕ) : ℤ)) 2 := by
  have h := const_is ((2^101 : ℕ) : ℤ) y
  rwa [show (((2^101 : ℕ) : ℤ) : ℝ)/2^100 = 2 by push_cast; norm_num] at h
theorem unit_is (y : ℝ) : Is y (const ((2^100 : ℕ) : ℤ)) 1 := by
  have h := const_is ((2^100 : ℕ) : ℤ) y
  rwa [show (((2^100 : ℕ) : ℤ) : ℝ)/2^100 = 1 by push_cast; norm_num] at h

/-- Undoes the scaling of a tail. -/
theorem unscale {e : ℕ} (V : ℝ) : |V - 2^e*V*(((1 : ℕ) : ℝ)/((2^e : ℕ) : ℝ))| * 2^100 ≤ ((0 : ℕ) : ℝ) := by
  rw [show V - 2^e*V*(((1 : ℕ) : ℝ)/((2^e : ℕ) : ℝ)) = 0 by push_cast; field_simp; ring]; simp

/-- **`log (2 - T)`**, for negative arguments of `erfc`. -/
theorem rise_makes {K : ℕ} {q : ℝ} (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 < q) (q2 : q ≤ 2) (n l : ℕ) :
    Makes (riseAt K n l) (fun x => 0 ≤ x) (fun x => Real.log (2 - tailAt 2 q x)) := by
  intro R z f hR ok y hy x0
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold riseAt at ok
  obtain ⟨w, e, hw, ok⟩ := massAt_is hR hy (.inr rfl) hq q0 q2 x0 ok
  dsimp only
  generalize tailAt 2 q (z/2^80 + y) = T at *
  obtain ⟨u, hu, ok⟩ := times_is y1 hw (V := T) (c := 2^e) (by positivity) (unscale T) ok
  obtain ⟨v, hv, ok⟩ := sub_is (two_is y) hu ok
  obtain ⟨-, L, hL, ok⟩ := logAt_is hy hR hv ok
  exact ⟨L, 0, by rwa [zpow_zero, div_one], ok⟩

/-- One step of a nested sum with rounded coefficients. -/
theorem nest {a : ℤ} {r p s T : ℝ} (h : |a/2^110 - r| ≤ 1/2^110) (ih : |p/2^110 - s| ≤ 2/2^110) (T0 : 0 ≤ T) (T1 : T ≤ 1/2) :
    |(a+T*p)/2^110 - (r + T*s)| ≤ 2/2^110 := by
  rw [show (a+T*p)/2^110 - (r + T*s) = (a/2^110 - r) + T*(p/2^110 - s) by ring]
  refine (abs_add_le _ _).trans ?_
  have m : |T*(p/2^110 - s)| ≤ 1/2*(2/2^110) := by
    rw [abs_mul, abs_of_nonneg T0]; exact mul_le_mul T1 ih (abs_nonneg _) (by norm_num)
  linarith

theorem loss_series {T : ℝ} (T0 : 0 < T) (T1 : T ≤ 1/2^11) : |-Real.log (1-T)/T - ev inverses T/2^110| ≤ 16/2^100 := by
  have b := Real.abs_log_sub_add_sum_range_le (show |T| < 1 by rw [abs_of_pos T0]; exact T1.trans_lt (by norm_num)) 9
  rw [abs_of_pos T0] at b
  have T2 : T ≤ 1/2 := T1.trans (by norm_num)
  have i : inverses = [2^110, 2^110/2, 2^110/3, 2^110/4, 2^110/5, 2^110/6, 2^110/7, 2^110/8, 2^110/9] := by decide +kernel
  have c : |ev inverses T/2^110 - (1 + T*(1/2 + T*(1/3 + T*(1/4 + T*(1/5 + T*(1/6 + T*(1/7 + T*(1/8 + T*(1/9 + T*0)))))))))| ≤ 2/2^110 := by
    rw [i]
    simp only [ev]
    refine nest ?_ (nest ?_ (nest ?_ (nest ?_ (nest ?_ (nest ?_ (nest ?_ (nest ?_ (nest ?_ (by norm_num) T0.le T2) T0.le T2)
      T0.le T2) T0.le T2) T0.le T2) T0.le T2) T0.le T2) T0.le T2) T0.le T2 <;>
      · rw [abs_le]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at b
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + T*(1/2 + T*(1/3 + T*(1/4 + T*(1/5 + T*(1/6 + T*(1/7 + T*(1/8 + T*(1/9 + T*0)))))))) := ⟨_, rfl⟩
  rw [← hS] at c
  have b : |T*S + Real.log (1-T)| ≤ T^10/(1-T) := by
    refine le_of_eq_of_le ?_ b
    congr 1; rw [hS]; push_cast; ring
  have d : |-Real.log (1-T)/T - S| ≤ 8/2^100 := by
    rw [show -Real.log (1-T)/T - S = -((T*S + Real.log (1-T))/T) by field_simp; ring, abs_neg, abs_div, abs_of_pos T0,
      div_le_iff₀ T0]
    refine b.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have p : T^9 ≤ (1/2^11)^9 := pow_le_pow_left₀ T0.le T1 9
    have p : T^9 ≤ 4/2^100 := p.trans (by norm_num)
    calc T^10 = T^9*T := by ring
      _ ≤ 4/2^100*T := by gcongr
      _ = 8/2^100*T*(1/2) := by ring
      _ ≤ 8/2^100*T*(1-T) := by gcongr; linarith
  have s := abs_sub (-Real.log (1-T)/T - S) (ev inverses T/2^110 - S)
  rw [sub_sub_sub_cancel_right] at s
  refine s.trans ((add_le_add d c).trans (by norm_num))

/-- **`-log (1 - T)`.** -/
theorem loss_makes {K : ℕ} {q : ℝ} (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 < q) (q2 : q ≤ 2) (n l : ℕ) :
    Makes (lossAt K n l) (fun x => 0 ≤ x) (fun x => -Real.log (1 - tailAt 1 q x)) := by
  intro R z f hR ok y hy x0
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold lossAt at ok
  obtain ⟨w, e, hw, ok⟩ := massAt_is hR hy (.inl rfl) hq q0 q2 x0 ok
  have T0 : 0 < tailAt 1 q (z/2^80 + y) := mul_pos q0 (mul_pos (exp_pos _) (mills_pos (by decide) _))
  dsimp only
  generalize tailAt 1 q (z/2^80 + y) = T at *
  obtain ⟨u, hu, ok⟩ := times_is y1 hw (V := T) (c := 2^e) (by positivity) (unscale T) ok
  cases c : Nat.blt e 12
  · rw [c, cond_f, Bool.and_eq_true, Nat.ble_eq] at ok
    obtain ⟨small, ok⟩ := ok
    have nu := is_norm hy hu
    have T1 : T ≤ 1/2^11 := by
      have : ((AsIf.Sigmoid1.norm R u.p + u.e : ℕ) : ℝ) ≤ ((2^89 : ℕ) : ℝ) := Nat.cast_le.mpr small
      rw [Nat.cast_add] at this
      have := (le_abs_self _).trans (nu.trans this)
      refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) (show (0:ℝ) < 2^100 by positivity)
      norm_num
    obtain ⟨S, hS, ok⟩ := polyAt_is hy hR hu _ ok
    rw [hold_eq] at ok
    have hS := widen (V := -Real.log (1-T)/T) (e := 16) hS (by
      refine (mul_le_mul_of_nonneg_right (loss_series T0 T1) (by positivity)).trans (le_of_eq ?_)
      norm_num)
    obtain ⟨r, hr, ok⟩ := mul_is hy hR hw hS ok
    refine ⟨r, _, ?_, ok⟩
    have e1 : -Real.log (1-T)/(2:ℝ)^(-(e:ℤ)) = 2^e*T*(-Real.log (1-T)/T) := by
      rw [zpow_neg, zpow_natCast]; field_simp
    rwa [e1]
  · rw [c, cond_t] at ok
    obtain ⟨v, hv, ok⟩ := sub_is (unit_is y) hu ok
    obtain ⟨-, L, hL, ok⟩ := logAt_is hy hR hv ok
    rw [hold_eq] at ok
    exact ⟨_, 0, by rw [zpow_zero, div_one]; exact negate_is hL, ok⟩

/-! ### Large arguments -/

/-- **The asymptotic series.** -/
theorem asymptotic_near {c : ℕ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    |c*x*mills c x - ev asymptotic (1/(c*x^2))/2^110| ≤ 316234143225*(1/(c*x^2))^12 := by
  have c0 : (0:ℝ) < c := by exact_mod_cast hc
  obtain ⟨s, hs⟩ : ∃ s, s = √((c:ℝ)/2) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr (by positivity)
  have ss : (c:ℝ) = 2*s^2 := by rw [hs, sq_sqrt (by positivity)]; ring
  obtain ⟨u, hu⟩ : ∃ u, u = s*x := ⟨_, rfl⟩
  have u0 : 0 < u := hu ▸ mul_pos s0 hx
  have m2 : mills 2 u = √π/2*erfcx u := by unfold mills; norm_num
  have m : c*x*mills c x = 2*u*mills 2 u := by
    rw [m2]; unfold mills; rw [← hs, ← hu, ss]; field_simp; rw [hu]; ring
  obtain ⟨w, hw⟩ : ∃ w, w = 1/(c*x^2) := ⟨_, rfl⟩
  have wu : w = u⁻¹^2/2 := by rw [hw, hu, ss]; field_simp
  have one : u*u⁻¹ = 1 := mul_inv_cancel₀ u0.ne'
  have t (n : ℕ) : 2*u*Erfcx.term n u = (-1)^n*oddFact n*w^n := by
    rw [Erfcx.term, wu, div_pow, ← pow_mul, pow_succ u⁻¹, pow_succ (2:ℝ) n]
    linear_combination ((-1)^n*(oddFact n)/2^n*u⁻¹^(2*n))*one
  have near := Erfcx.series_near 12 u0
  have sum : 2*u*Erfcx.series 12 u = ev asymptotic w/2^110 := by
    rw [Erfcx.series, Finset.mul_sum, Finset.sum_congr rfl fun n _ => t n]
    have o : oddFact 0 = 1 ∧ oddFact 1 = 1 ∧ oddFact 2 = 3 ∧ oddFact 3 = 15 ∧ oddFact 4 = 105 ∧ oddFact 5 = 945 ∧
      oddFact 6 = 10395 ∧ oddFact 7 = 135135 ∧ oddFact 8 = 2027025 ∧ oddFact 9 = 34459425 ∧ oddFact 10 = 654729075 ∧
      oddFact 11 = 13749310575 := by decide
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := o
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, asymptotic,
      List.map_cons, List.map_nil, ev]
    push_cast
    ring
  have last : 2*u*(oddFact 12/2^(12+1)*u⁻¹^(2*12+1)) = 316234143225*w^12 := by
    have h := t 12
    rw [Erfcx.term, show oddFact 12 = 316234143225 by decide] at h
    rw [show oddFact 12 = 316234143225 by decide]
    norm_num at h ⊢
    linarith
  rw [← hw, m, ← sum, ← mul_sub, abs_mul, abs_of_pos (show 0 < 2*u by positivity), ← last]
  gcongr

theorem ln2_is (y : ℝ) (k : ℕ) : Is y ⟨[(((k+2)*ln2N : ℕ) : ℤ)], 2*(k+2)⟩ ((k+2)*Real.log 2) := by
  refine exact_is ?_
  have h := ln2N_near
  rw [show ((k:ℝ)+2)*Real.log 2*2^100 - (((((k+2)*ln2N : ℕ) : ℤ)) : ℝ) = (k+2)*(Real.log 2*2^100 - ln2N) by push_cast; ring,
    abs_mul, abs_of_pos (show (0:ℝ) < k+2 by positivity)]
  push_cast
  calc _ ≤ ((k:ℝ)+2)*2 := by gcongr
    _ = _ := by ring

/-- **`-log` of a tail at `2^k*X`.** -/
theorem far_makes {c Q e : ℕ} {q : ℝ} (hc : c = 1 ∨ c = 2) (hq : |c/q - Q/2^100| ≤ 1/2^98) (q0 : 0 < q) (k n l : ℕ) :
    Makes (farAt c Q e k n l) (fun X => 1 ≤ X ∧ X ≤ 2) (fun X => -Real.log (tailAt c q (2^k*X))) := by
  intro R z f hR ok y hy X12
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  have c0 : 0 < c := by omega
  have cr : (0:ℝ) < c := by exact_mod_cast c0
  unfold farAt at ok
  have hX := argument_is z y
  change Is y (argumentAt z) _ at hX
  dsimp only
  generalize (z:ℝ)/2^80 + y = X at *
  obtain ⟨X1, X2⟩ := X12
  have X0 : 0 < X := by linarith
  have K0 : (0:ℝ) < 2^k := by positivity
  have K2 : (2:ℝ)^(2*k) = (2^k)^2 := by rw [mul_comm, pow_mul]
  obtain ⟨s, hs, ok⟩ := mul_is hy hR hX hX ok
  obtain ⟨t, ht, ok⟩ := times_is y1 hs (V := c*(2^k*X)^2) (c := 1) (by decide) (by
    rw [show (c:ℝ)*(2^k*X)^2 - X*X*(((c*2^(2*k) : ℕ) : ℝ)/((1 : ℕ) : ℝ)) = 0 by push_cast; rw [K2]; ring]; simp) ok
  obtain ⟨-, w, hw, ok⟩ := div_is hy (unit_is y) ht ok
  rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
  obtain ⟨⟨small, -⟩, ok⟩ := ok
  have nw := is_norm hy hw
  rw [← Nat.cast_add] at nw
  have near := asymptotic_near c0 (mul_pos K0 X0)
  have x0 : 0 < 2^k*X := mul_pos K0 X0
  have M0 := mills_pos c0 (2^k*X)
  have log1 : -Real.log (tailAt c q (2^k*X)) = c/2*(2^k*X)^2 + (Real.log (X*(c/q)/4) - Real.log (c*(2^k*X)*mills c (2^k*X)) +
      (k+2)*Real.log 2) := by
    have e : tailAt c q (2^k*X) = c*(2^k*X)*mills c (2^k*X)/((X*(c/q)/4)*2^(k+2))*exp (-(c*(2^k*X)^2)/2) := by
      unfold tailAt; rw [pow_add]; field_simp; norm_num
    have p1 : 0 < c*(2^k*X)*mills c (2^k*X) := by positivity
    have p2 : 0 < X*(c/q)/4 := by positivity
    rw [e, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp, Real.log_div p1.ne' (by positivity),
      Real.log_mul p2.ne' (by positivity), Real.log_pow]
    push_cast; ring
  rw [log1]
  clear log1
  obtain ⟨S, hS⟩ : ∃ S, S = c*(2^k*X)*mills c (2^k*X) := ⟨_, rfl⟩
  rw [← hS] at near ⊢
  obtain ⟨p, hp, ok⟩ := polyAt_is hy hR hw _ ok
  generalize AsIf.Sigmoid1.norm R w.p + w.e = N at *
  have w0 : 0 < 1/(c*(2^k*X)^2) := by positivity
  generalize 1/(c*(2^k*X)^2) = W at *
  rw [hold_eq] at ok
  have hp := widen (V := S) (e := e) hp (by
    refine (mul_le_mul_of_nonneg_right near (by positivity)).trans ?_
    have nw : W ≤ (N:ℝ)/2^100 := by
      rw [le_div_iff₀ (by positivity)]; exact (le_abs_self _).trans nw
    have small : ((N^12*316234143225 : ℕ) : ℝ) ≤ ((e*2^1100 : ℕ) : ℝ) := Nat.cast_le.mpr small
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at small
    have p : W^12 ≤ ((N:ℝ)/2^100)^12 := pow_le_pow_left₀ w0.le nw 12
    have r : 316234143225*((N:ℝ)/2^100)^12*2^100 = (N:ℝ)^12*316234143225/2^1100 := by
      rw [div_pow, ← pow_mul, show (2:ℝ)^(100*12) = 2^1100*2^100 by rw [← pow_add]]; field_simp
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by norm_num)) (by positivity)).trans ?_
    rw [r, div_le_iff₀ (by positivity)]
    exact small)
  obtain ⟨-, A, hA, ok⟩ := logAt_is hy hR hp ok
  obtain ⟨v, hv, ok⟩ := times_is y1 hX (V := X*(c/q)/4) (c := 2^102) (by decide) (by
    rw [show X*(c/q)/4 - X*((Q:ℝ)/((2^102 : ℕ) : ℝ)) = X*((c/q - Q/2^100)/4) by push_cast; ring, abs_mul, abs_of_pos X0,
      abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    have b : X*(|c/q - Q/2^100|/4) ≤ 2*(1/2^98/4) := by gcongr
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
    norm_num) ok
  obtain ⟨-, B, hB, ok⟩ := logAt_is hy hR hv ok
  obtain ⟨d, hd, ok⟩ := sub_is hB hA ok
  obtain ⟨g, hg, ok⟩ := add_is hd (ln2_is y k) ok
  generalize Real.log (X*(c/q)/4) - Real.log S + (k+2)*Real.log 2 = D at *
  obtain ⟨r, hr, ok⟩ := times_is y1 hg (V := D/2^(2*k)) (c := 2^(2*k)) (by positivity) (by
    rw [show D/2^(2*k) - D*(((1 : ℕ) : ℝ)/((2^(2*k) : ℕ) : ℝ)) = 0 by push_cast; ring]; simp) ok
  obtain ⟨h, hh, ok⟩ := times_is y1 hs (V := c/2*(X*X)) (c := 2) (by decide) (by
    rw [show (c:ℝ)/2*(X*X) - X*X*((c:ℝ)/((2 : ℕ) : ℝ)) = 0 by push_cast; ring]; simp) ok
  obtain ⟨F, hF, ok⟩ := add_is hh hr ok
  refine ⟨F, _, ?_, ok⟩
  rw [zpow_natCast]
  have e : (c/2*(2^k*X)^2 + D)/2^(2*k) = c/2*(X*X) + D/2^(2*k) := by rw [K2]; field_simp
  rwa [e]

/-! ### Small arguments -/

/-- Sharp bounds of `2/√π`. -/
theorem factor_sharp : 1.128379 ≤ 2/√π ∧ 2/√π ≤ 1.12838 := by
  have p := pi_gt_d6
  have q := pi_lt_d6
  have s0 : 0 < √π := sqrt_pos.mpr pi_pos
  constructor
  · rw [le_div_iff₀ s0]
    have : √π ≤ (1.772454:ℝ) := by rw [sqrt_le_left (by norm_num)]; norm_num at q ⊢; linarith
    norm_num at this ⊢; linarith
  · rw [div_le_iff₀ s0]
    have : (1.772453:ℝ) ≤ √π := le_sqrt_of_sq_le (by norm_num at p ⊢; linarith)
    norm_num at this ⊢; linarith

/-- `erf` is below its tangent. -/
theorem erf_below {a : ℝ} (a0 : 0 ≤ a) : erf a ≤ 2/√π*a := by
  have d (t : ℝ) : HasDerivAt (fun t => 2/√π*t - erf t) (2/√π*(1 - exp (-t^2))) t :=
    (((hasDerivAt_id t).const_mul (2/√π)).sub (hasDerivAt_erf t)).congr_deriv (by ring)
  have m : Monotone fun t => 2/√π*t - erf t := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => by
    rw [(d t).deriv]
    have : exp (-t^2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    exact mul_nonneg factor_pos.le (by linarith)
  have := m a0
  simp only [mul_zero, erf_zero, _root_.sub_zero] at this
  linarith

/-- The first two terms of the logarithms for a very small argument, with the size of the third. -/
theorem tight_logs {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/2^26) :
    |-Real.log (1 - erf a) - (2/√π*a + (2/√π)^2/2*a^2)| ≤ 1/2*a^3 ∧ |Real.log (1 + erf a) - (2/√π*a - (2/√π)^2/2*a^2)| ≤ 1/2*a^3 := by
  have L := (abs_le.mp (erf_linear a0)).1
  have T := erf_below a0
  have q0 := factor_pos
  have q1 := factor_sharp.2
  generalize (2:ℝ)/√π = q at *
  generalize erf a = E at *
  have c0 : 0 ≤ a^3 := by positivity
  have L3 : q*(a^3/3) ≤ 1.12838*(a^3/3) := mul_le_mul_of_nonneg_right q1 (by positivity)
  have qa : q*a ≤ 1.12838*a := mul_le_mul_of_nonneg_right q1 a0
  have qa0 : 0 ≤ q*a := by positivity
  have a3 : a^3 ≤ 1/2^52*a := by
    calc a^3 = a^2*a := by ring
      _ ≤ (1/2^26)^2*a := by gcongr
      _ = 1/2^52*a := by norm_num

  have E0 : -(1/2^40*a) ≤ E := by norm_num at a3 L3 ⊢; linarith
  have E2 : |E| ≤ 1.13*a := by rw [abs_le]; constructor <;> norm_num at E0 ⊢ <;> linarith
  have E1 : |E| ≤ 1/2^25 := E2.trans (by norm_num at a1 ⊢; linarith)
  have up : E - q*a ≤ 0 := by linarith
  have low : -(0.3762*a^3) ≤ E - q*a := by norm_num at L3 ⊢; linarith
  have dist : |E - q*a| ≤ 0.3762*a^3 := abs_le.mpr ⟨low, up.trans (by positivity)⟩
  have sq : |E^2 - (q*a)^2| ≤ 1/100*a^3 := by
    rw [show E^2 - (q*a)^2 = (E - q*a)*(E + q*a) by ring, abs_mul]
    have s : |E + q*a| ≤ 3*a := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg qa0]; norm_num at qa E2 ⊢; linarith
    calc |E - q*a| * |E + q*a| ≤ 0.3762*a^3*(3*a) := mul_le_mul dist s (abs_nonneg _) (by positivity)
      _ ≤ 0.3762*a^3*(3*(1/2^26)) := by gcongr
      _ = 0.3762*3/2^26*a^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) c0
  have cu : |E|^3 ≤ 1.443*a^3 := by
    calc |E|^3 ≤ (1.13*a)^3 := pow_le_pow_left₀ (abs_nonneg _) E2 3
      _ = 1.13^3*a^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) c0
  have cl : -(1/100*a^3) ≤ E^3 := by
    have e : -(1/2^40*a)^3 ≤ E^3 := by
      rcases le_total 0 E with s | s
      · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
      · have h : (-E)^3 ≤ (1/2^40*a)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        have : (-E)^3 = -E^3 := by ring
        linarith
    have f : (1/2^40*a)^3 ≤ 1/100*a^3 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) c0
    linarith
  have ch : E^3 ≤ 1.443*a^3 := by
    have : E^3 ≤ |E^3| := le_abs_self _
    rw [abs_pow] at this; linarith
  have tail : |E|^4/(1-|E|) ≤ 1/100*a^3 := by
    rw [div_le_iff₀ (by norm_num at E1 ⊢; linarith)]
    calc |E|^4 = |E|^3 * |E| := by ring
      _ ≤ 1.443*a^3*(1/2^25) := mul_le_mul cu E1 (abs_nonneg _) (by positivity)
      _ = 1.443/2^25*a^3 := by ring
      _ ≤ 1/200*a^3 := mul_le_mul_of_nonneg_right (by norm_num) c0
      _ = 1/100*a^3*(1/2) := by ring
      _ ≤ 1/100*a^3*(1-|E|) := mul_le_mul_of_nonneg_left (by norm_num at E1 ⊢; linarith) (by positivity)
  have lt : |E| < 1 := E1.trans_lt (by norm_num)
  have s1 := (Real.abs_log_sub_add_sum_range_le lt 3).trans tail
  have s2 := (Real.abs_log_sub_add_sum_range_le (x := -E) (by rwa [abs_neg]) 3).trans
    (show |-E|^(3+1)/(1-|-E|) ≤ 1/100*a^3 by rw [abs_neg]; exact tail)
  have p1 : ∑ i ∈ Finset.range 3, E^(i+1)/((i:ℝ)+1) = E + E^2/2 + E^3/3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have p2 : ∑ i ∈ Finset.range 3, (-E)^(i+1)/((i:ℝ)+1) = -E + E^2/2 - E^3/3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [p1] at s1
  rw [p2, sub_neg_eq_add] at s2
  have s1 := abs_le.mp s1
  have s2 := abs_le.mp s2
  have sq := abs_le.mp sq
  have e : q^2/2*a^2 = (q*a)^2/2 := by ring
  rw [e]
  generalize (q*a)^2 = B at *
  generalize q*a = A at *
  generalize E^3 = C at *
  generalize E^2 = D at *
  generalize a^3 = Z at *
  norm_num at low cl ch
  constructor <;> rw [abs_le] <;> constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, sq.1, sq.2]

theorem small_logs {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/2^26) :
    |-Real.log (1 - erf a) - (2/√π*a + (2/√π)^2/2*a^2)| ≤ 2*a^3 ∧ |Real.log (1 + erf a) - (2/√π*a - (2/√π)^2/2*a^2)| ≤ 2*a^3 := by
  have L := erf_linear a0
  have q0 := factor_pos
  have q1 := factor_le
  generalize (2:ℝ)/√π = q at *
  generalize erf a = E at *
  have a2 : a^2 ≤ 1/2^26*a := by rw [pow_two]; gcongr
  have a3 : a^3 = a^2*a := by ring
  have c0 : 0 ≤ a^3 := by positivity
  have L3 : q*(a^3/3) ≤ 1.15/3*a^3 := by
    have := mul_le_mul_of_nonneg_right q1 (show 0 ≤ a^3/3 by positivity)
    linarith
  have L' := abs_le.mp (L.trans L3)
  have qa : q*a ≤ 1.15*a := mul_le_mul_of_nonneg_right q1 a0
  have qa0 : 0 ≤ q*a := by positivity
  have c1 : a^3 ≤ 1/2^50*a := by
    rw [a3]; calc a^2*a ≤ 1/2^26*a*a := by gcongr
                _ = 1/2^26*a^2 := by ring
                _ ≤ 1/2^26*(1/2^26*a) := by gcongr
                _ ≤ _ := by have : (1:ℝ)/2^26*(1/2^26*a) = 1/2^52*a := by ring
                            rw [this]; gcongr <;> norm_num
  have E2 : |E| ≤ 1.16*a := by rw [abs_le]; norm_num at c1 ⊢; constructor <;> linarith
  have E1 : |E| ≤ 1/2^20 := E2.trans (by norm_num at a1 ⊢; linarith)
  -- the squares
  have sq : |E^2 - (q*a)^2| ≤ 1/100*a^3 := by
    rw [show E^2 - (q*a)^2 = (E - q*a)*(E + q*a) by ring, abs_mul]
    have s : |E + q*a| ≤ 3*a := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg qa0]; linarith
    calc _ ≤ 1.15/3*a^3*(3*a) := mul_le_mul (L.trans L3) s (abs_nonneg _) (by positivity)
      _ ≤ 1.15/3*a^3*(3*(1/2^26)) := by gcongr
      _ ≤ _ := by norm_num; linarith
  have cube : |E|^3/(1-|E|) ≤ 1.57*a^3 := by
    rw [div_le_iff₀ (by norm_num at E1; linarith)]
    calc |E|^3 ≤ (1.16*a)^3 := by gcongr
      _ = 1.560896*a^3 := by ring
      _ ≤ 1.57*a^3*(1 - 1/2^20) := by norm_num; linarith
      _ ≤ 1.57*a^3*(1 - |E|) := by gcongr
  have lt : |E| < 1 := E1.trans_lt (by norm_num)
  have s1 := (Real.abs_log_sub_add_sum_range_le lt 2).trans cube
  have s2 := (Real.abs_log_sub_add_sum_range_le (x := -E) (by rwa [abs_neg]) 2).trans
    (show |-E|^(2+1)/(1-|-E|) ≤ 1.57*a^3 by rw [abs_neg]; exact cube)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s1 s2
  norm_num at s1 s2
  have s1 := abs_le.mp s1
  have s2 := abs_le.mp s2
  have sq := abs_le.mp sq
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

/-- `±log(1 ∓ erf x)` for a small `x`. -/
noncomputable def tinyF (neg : Bool) (x : ℝ) : ℝ := cond neg (Real.log (1 + erf x)) (-Real.log (1 - erf x))

theorem pad_is {y v : ℝ} {p : List ℤ} {e : ℕ} (h : Is y ⟨p, e⟩ v) (n : ℕ) : Is y ⟨addP p (List.replicate n 0), e⟩ v := by
  have z : line (List.replicate n 0) y = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, line, ih]; simp
  unfold Is at *
  dsimp only at *
  rwa [line_add, z, add_zero]

theorem tiny_makes (neg : Bool) {j : ℕ} (hj : 27 ≤ j) (n : ℕ) :
    Makes (tinyAt neg AsIf.Erf.kappa j n) (fun X => 1 ≤ X ∧ X ≤ 2) (fun X => tinyF neg (X/2^j)) := by
  intro R z f hR ok y hy X12
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold tinyAt at ok
  have hX := argument_is z y
  change Is y (argumentAt z) _ at hX
  dsimp only
  generalize (z:ℝ)/2^80 + y = X at *
  obtain ⟨X1, X2⟩ := X12
  have X0 : 0 < X := by linarith
  have J0 : (0:ℝ) < 2^j := by positivity
  have J1 : (2:ℝ)^27 ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
  have q0 := factor_pos
  have q1 := factor_le
  have hq := kappa_near
  have S := tight_logs (a := X/2^j) (by positivity) (by
    rw [div_le_div_iff₀ J0 (by positivity)]
    calc X*2^26 ≤ 2*2^26 := by gcongr
      _ = 1*2^27 := by norm_num
      _ ≤ _ := by gcongr)
  generalize (2:ℝ)/√π = q at *
  generalize AsIf.Erf.kappa = K at *
  have K2 : (K:ℝ)/2^98 ≤ 1.16 := by have := (abs_le.mp hq).1; norm_num at this ⊢; linarith
  have K0 : 0 ≤ (K:ℝ)/2^98 := by positivity
  obtain ⟨x, hx, ok⟩ := mul_is hy hR hX (unit_is y) ok
  rw [mul_one] at hx
  obtain ⟨s, hs, ok⟩ := mul_is hy hR hx hx ok
  obtain ⟨a, ha, ok⟩ := times_is y1 hx (V := q*X) (c := 2^98) (by decide) (by
    rw [show q*X - X*((K:ℝ)/((2^98 : ℕ) : ℝ)) = X*(q - K/2^98) by push_cast; ring, abs_mul, abs_of_pos X0]
    have b : X*|q - K/2^98| ≤ 2*(1/2^97) := by gcongr
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
    norm_num) ok
  obtain ⟨b, hb, ok⟩ := times_is y1 hs (V := q^2/2*X^2/2^j) (c := 2^(197+j)) (by positivity) (by
    rw [show q^2/2*X^2/2^j - X*X*(((K^2 : ℕ) : ℝ)/((2^(197+j) : ℕ) : ℝ)) = X^2/2*((q - K/2^98)*(q + K/2^98))/2^j by
      push_cast; rw [pow_add, show (2:ℝ)^197 = 2*(2^98)^2 by norm_num]; field_simp; ring, abs_div, abs_of_pos J0, abs_mul, abs_mul,
      abs_of_pos (show 0 < X^2/2 by positivity), abs_of_pos (show 0 < q + K/2^98 by positivity)]
    have x4 : X^2/2 ≤ 2 := by nlinarith
    have one : (1:ℝ) ≤ 2^j := le_trans (by norm_num) J1
    have b : X^2/2*(|q - K/2^98| * (q + K/2^98))/2^j ≤ 2*(1/2^97*(1.15+1.16))/1 := by gcongr
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
    norm_num) ok
  have room : 1/2*(X/2^j)^3*2^j*2^100 ≤ ((2^(102-2*j) : ℕ) : ℝ) := by
    have p : (2:ℝ)^102 ≤ 2^(102-2*j)*2^(2*j) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have x8 : X^3 ≤ 2^3 := pow_le_pow_left₀ X0.le X2 3
    have e : 1/2*(X/2^j)^3*2^j*2^100 = 1/2*X^3*2^100/2^(2*j) := by
      rw [show (2:ℝ)^(2*j) = (2^j)^2 by rw [mul_comm, pow_mul]]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    push_cast
    refine le_trans ?_ p
    calc 1/2*X^3*2^100 ≤ 1/2*2^3*2^100 := by gcongr
      _ ≤ _ := by norm_num
  cases neg
  · rw [cond_f] at ok
    obtain ⟨v, hv, ok⟩ := add_is ha hb ok
    rw [hold_eq] at ok
    refine ⟨_, _, pad_is (widen hv ?_) n, ok⟩
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
    change |-Real.log (1 - erf (X/2^j))*2^j - (q*X + q^2/2*X^2/2^j)| * 2^100 ≤ _
    rw [show -Real.log (1 - erf (X/2^j))*2^j - (q*X + q^2/2*X^2/2^j) =
      (-Real.log (1 - erf (X/2^j)) - (q*(X/2^j) + q^2/2*(X/2^j)^2))*2^j by field_simp, abs_mul, abs_of_pos J0]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right S.1 J0.le) (by positivity)).trans room
  · rw [cond_t] at ok
    obtain ⟨v, hv, ok⟩ := sub_is ha hb ok
    rw [hold_eq] at ok
    refine ⟨_, _, pad_is (widen hv ?_) n, ok⟩
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul]
    change |Real.log (1 + erf (X/2^j))*2^j - (q*X - q^2/2*X^2/2^j)| * 2^100 ≤ _
    rw [show Real.log (1 + erf (X/2^j))*2^j - (q*X - q^2/2*X^2/2^j) =
      (Real.log (1 + erf (X/2^j)) - (q*(X/2^j) - q^2/2*(X/2^j)^2))*2^j by field_simp, abs_mul, abs_of_pos J0]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right S.2 J0.le) (by positivity)).trans room


/-! ### `asif_log_df` below 1 -/

section Arithmetic
open AsIf.EFT AsIf.Alg AsIf.Model

/-- A word without the sign bit. -/
theorem val_pos {h : BitVec 32} (s : h.toNat < 2^31) : val h = (value F.n h.toNat : ℤ) := by
  have a := (val_code h).1
  have b := (val_code h).2.1 s
  rw [Nat.mod_eq_of_lt s] at a
  omega

/-- The high word with the exponent `-n`. -/
theorem high_low {h : BitVec 32} {n m : ℕ} (n26 : n ≤ 26) (code : h.toNat = (127-n)*2^23 + m) (m23 : m < 2^23) :
    real h = (1 + (m:ℝ)/2^23)/2^n := by
  have v := val_pos (h := h) (by omega)
  rw [code, value_fields (by omega),
    show ((127-n)*2^23+m) % 2^23 = m by omega, show ((127-n)*2^23+m)/2^23 - 1 = 126-n by omega] at v
  unfold real
  rw [v]
  push_cast
  rw [show (2:ℝ)^149 = 2^(126-n)*2^n*2^23 by rw [← pow_add, ← pow_add]; congr 1; omega]
  field_simp
  norm_num

/-- A small word has a small code. -/
theorem code_below {a : BitVec 32} (h : |real a| ≤ 2) : a.toNat % 2^31 < 0x71000000 := by
  by_contra n
  have le : (value F.n 0x71000000 : ℝ) ≤ value F.n (a.toNat % 2^31) := by exact_mod_cast value_le.mpr (not_lt.mp n)
  rw [← (val_code a).1, show value F.n 0x71000000 = 2^248 by decide +kernel] at le
  unfold real at h
  rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)] at h
  have := le.trans h
  norm_num at this

set_option maxHeartbeats 1000000 in
/-- **`asif_log_df` of a pair below 1.** `-n` is the exponent. -/
theorem log_low_real {y : DF} (o : Ok y) {n m : ℕ} (n1 : 1 ≤ n) (n26 : n ≤ 26) (code : y.hi.toNat = (127-n)*2^23 + m)
    (m23 : m < 2^23) (away : n = 1 → m < 8192000) :
    |dv (asif_log_df y 0#32) - log (dv y)| ≤ (15*(n+1) + 11.4)/2^49 ∧
      (1/2^7 ≤ |log (dv y)| → Ok (asif_log_df y 0#32)) := by
  obtain ⟨he, hm, hj⟩ := low_fields n1 (by omega) code m23
  obtain ⟨-, -, fk, vk, fw, vw⟩ := scales n (by omega)
  have rh := high_low n26 code m23
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have rs : real (Log2.significand m) = M := by
    rw [hM]; refine Asin.of_val vs ?_
    push_cast; ring
  rw [← hM] at rh
  have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
  have M1 : 1 ≤ M := by rw [hM]; have : 0 ≤ (m:ℝ)/2^23 := by positivity
                        linarith
  have M2 : M < 2 := by rw [hM]; have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
                        linarith
  have E0 : (0:ℝ) < 2^n := by positivity
  have E1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have M0 : 0 < M := by linarith
  have sm := o.small
  rw [rh, abs_of_pos (show 0 < M/2^n by positivity)] at sm
  have ly : |real y.lo*2^n| ≤ 1/2^24*M := by
    rw [abs_mul, abs_of_pos E0]
    calc _ ≤ 1/2^24*(M/2^n)*2^n := by gcongr
      _ = _ := by field_simp
  have ylo : |real y.lo| ≤ 2 := by
    refine (le_mul_of_one_le_right (abs_nonneg _) E1).trans ?_
    rw [abs_mul, abs_of_pos E0] at ly
    refine ly.trans ?_
    norm_num; linarith
  obtain ⟨fl, vl⟩ := shifted_word (by omega) o.lo (code_below ylo) fk vk
  have el : real (AsIf.Asinh.lowOf y) = real y.lo*2^n := by
    rw [low_word (by omega) he]; unfold real; rw [vl]; push_cast; ring
  have ol : Ok ⟨Log2.significand m, AsIf.Asinh.lowOf y⟩ := by
    refine ⟨fs, by rw [low_word (by omega) he]; exact fl, ?_⟩
    dsimp only
    rw [el, rs, abs_of_pos M0]; exact ly
  -- The table.
  obtain ⟨j, hj'⟩ : ∃ j, j = (m+2^16)/2^17 := ⟨_, rfl⟩
  have j65 : j < 65 := by omega
  rw [← hj'] at hj
  obtain ⟨t1, t2, t3⟩ := Asinh.entries j j65
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range j j65
  have tab := Log.table_near j65
  have two := Log.ln2_near
  have nc := Asinh.near_center m23
  rw [← hj'] at nc
  rw [AsIf.Asinh.log_parts, he, hm, hj, t1, t2, t3]
  generalize hc : ASIF_LOG2_INVC.getD j 0 = c at *
  have rc : real c = ((Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine Asin.of_val vc ?_
    push_cast; ring
  generalize Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have near : |M*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show M*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hM]; push_cast; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  have C1 : (1:ℝ)/2 ≤ I/256 := by linarith
  have C2 : (I:ℝ)/256 ≤ 1 := by linarith
  generalize hC : (I:ℝ)/256 = C at *
  obtain ⟨z1, z2, z3, z4, z5⟩ := Asinh.reduced_real ol rs fc rc M1 M2.le C1 C2 near
  generalize hz : Asinh.reduced ⟨Log2.significand m, AsIf.Asinh.lowOf y⟩ c = z at *
  obtain ⟨S, d, eq, fS, fd, dz, Sz, r1, r2, near'⟩ := tail_low (z := z) (Asinh.inside_small z1 z2 z3 z4) j65
    (e := -(n:ℤ)) (by omega) (by omega) (by omega) fw vw
  rw [eq]
  have dz : |real d| ≤ 1/2^10 := by
    have := Softplus.within_real dz
    rw [Rat.cast_mul, Softplus.unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at *; linarith
  have Sz : |real S| ≤ 2^10 := by
    have := Softplus.within_real Sz
    rw [Rat.cast_mul, Softplus.unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at *; linarith
  have near' := Softplus.within_real near'
  rw [Rat.cast_mul, Softplus.unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_sub, Rat.cast_add,
    ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_add, Rat.cast_add, Logf.ln_series, Rat.cast_add, ← Softsign.real_rv,
    ← Softsign.real_rv, Rat.cast_mul, Rat.cast_div, Rat.cast_div, Logf.centers_eq j j65, Logf.ln2_eq] at near'
  simp only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at near'
  rw [el] at z5
  have b0 : |real y.lo*2^n*C| ≤ 1/2^23 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < C)]
    exact (mul_le_mul ly C2 (by linarith) (by positivity)).trans (by norm_num; linarith)
  have b0' := abs_le.mp b0
  have n1' := abs_le.mp near
  have z5' := abs_le.mp z5
  obtain ⟨X, hX⟩ : ∃ X, X = (M + real y.lo*2^n)*C := ⟨_, rfl⟩
  have eX : X = M*C + real y.lo*2^n*C := by rw [hX]; ring
  rw [← hX] at z5'
  have size : |dv z| ≤ 77/2^13 := by
    rw [abs_le]; norm_num at n1' b0' z5' ⊢; constructor <;> linarith [n1'.1, n1'.2, b0'.1, b0'.2, z5'.1, z5'.2]
  have pz := Logf.ln_poly_near size
  change |dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + _ + _)| * _ ≤ _ at near'
  have ly' := abs_le.mp ly
  have Q0 : 0 < M + real y.lo*2^n := by norm_num at ly' ⊢; linarith [ly'.1]
  have C0 : 0 < C := by linarith
  have size' := abs_le.mp size
  have X0 : 99/100 ≤ X := by norm_num at n1' b0' ⊢; linarith [n1'.1, b0'.1]
  have logs := Log.log_close (a := 1 + dv z) (b := X) (d := 104/10/2^49) (B := 99/100) (by norm_num)
    (by norm_num at size' ⊢; linarith [size'.1]) X0 (by rw [← hX] at z5; rwa [show 1 + dv z - X = dv z - (X - 1) by ring])
  have value : log (dv y) = log X + -log C - n*log 2 := by
    have : dv y = X/C/2^n := by
      unfold dv
      rw [rh, hX, mul_div_assoc, div_self C0.ne', mul_one, add_div, mul_div_assoc, div_self E0.ne', mul_one]
    rw [this, Real.log_div (div_pos (hX ▸ mul_pos Q0 C0) C0).ne' E0.ne', Real.log_div (hX ▸ mul_pos Q0 C0).ne' C0.ne',
      Real.log_pow]; ring
  have ln : |(((-(n:ℤ) : ℤ)) : ℝ)*(Log.ln2/2^100) + n*log 2| ≤ 1/2^90 := by
    rw [show (((-(n:ℤ) : ℤ)) : ℝ)*(Log.ln2/2^100) + n*log 2 = n*(log 2 - Log.ln2/2^100) by push_cast; ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
    have : (n:ℝ) ≤ 26 := by exact_mod_cast n26
    exact (mul_le_mul this two (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have key : |dv (asif_df_fast2sum S d) - log (dv y)| ≤ (15*(n+1) + 11.4)/2^49 := by
    rw [← le_div_iff₀ (by positivity)] at near'
    have g : (((Logf.gap (-(n:ℤ)) + 2^109 + (2^110 + 2^63) : ℕ) : ℝ))/2^160 ≤ (15*(n+1) + 8/10)/2^49 := by
      unfold Logf.gap Logf.reach
      rw [ite_eq_right (by omega), show (1 - -(n:ℤ)).toNat = n + 1 by omega]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num; linarith
    have near' := near'.trans g
    rw [value]
    rw [show dv (asif_df_fast2sum S d) - (log X + -log C - n*log 2) =
      (dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + (Log.lnTable.getD j 0 : ℤ)/2^100 +
        ((-(n:ℤ) : ℤ) : ℝ)*(Log.ln2/2^100))) + (((log (1 + dv z) - log X) - (log (1 + dv z) - Log.poly Logf.coeffs (dv z))) +
        ((((-(n:ℤ) : ℤ) : ℝ)*(Log.ln2/2^100) + n*log 2) - (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100))) by ring]
    have a1 := abs_sub (log (1 + dv z) - log X) (log (1 + dv z) - Log.poly Logf.coeffs (dv z))
    have a2 := abs_sub (((-(n:ℤ) : ℤ) : ℝ)*(Log.ln2/2^100) + n*log 2) (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100)
    refine (abs_add_le _ _).trans ((add_le_add near' ((abs_add_le _ _).trans (add_le_add (a1.trans
      (add_le_add logs pz)) (a2.trans (add_le_add ln tab))))).trans ?_)
    rw [show (15*((n:ℝ)+1) + 11.4)/2^49 = (15*(n+1) + 8/10)/2^49 + 10.6/2^49 by ring]
    refine add_le_add le_rfl ?_
    norm_num
  refine ⟨key, fun large => ?_⟩
  refine Softplus.fast_ok fS fd dz Sz ?_
  have n26' : (n:ℝ) ≤ 26 := by exact_mod_cast n26
  have low : (15*((n:ℝ)+1) + 11.4)/2^49 ≤ 1/2^9 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have a : |log (dv y)| - |dv (asif_df_fast2sum S d)| ≤ |dv (asif_df_fast2sum S d) - log (dv y)| := by
    rw [abs_sub_comm (dv (asif_df_fast2sum S d))]; exact abs_sub_abs_le_abs_sub _ _
  have k := key.trans low
  calc (1:ℝ)/2^8 ≤ 1/2^7 - 1/2^9 := by norm_num
    _ ≤ |log (dv y)| - |dv (asif_df_fast2sum S d) - log (dv y)| := sub_le_sub large k
    _ ≤ |dv (asif_df_fast2sum S d)| := sub_le_comm.mp a


/-! ### `asif_lgamma_log_df_pos` next to 1 -/

/-- The logarithm in one cell, for the exponents 0 and -1. -/
theorem cell_real {e j m : ℕ} (ok : nearCell e j = true) (e1 : e ≤ 1) (m23 : m < 2^23) (hj : j = (m+2^16)/2^17) {h l : BitVec 32}
    (fh : finite h) (vh : val h = ((2^23+m : ℕ) : ℤ)*2^126) (fl : finite l) (vl : 2^24*(val l).natAbs ≤ (2^23+m)*2^126) :
    |dv (asif_df_add (lead j (expWord e)) (AsIf.Logcosh.logBody (AsIf.Logcosh.reduced ⟨h, l⟩ (ASIF_LOG2_INVC.getD j 0)))) -
      (log (real h + real l) - e*log 2)| ≤ 6/2^48 ∧
    (1/2^8 ≤ |log (real h + real l) - e*log 2| →
      Ok (asif_df_add (lead j (expWord e)) (AsIf.Logcosh.logBody (AsIf.Logcosh.reduced ⟨h, l⟩ (ASIF_LOG2_INVC.getD j 0))))) := by
  have j65 : j < 65 := by omega
  obtain ⟨ft, fu, entry, big, tiny⟩ := entry_of ok
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range j j65
  have tab := Log.table_near j65
  have two := Log.ln2_near
  have nc := Asinh.near_center m23
  rw [← hj] at nc
  generalize hc : ASIF_LOG2_INVC.getD j 0 = c at *
  have rc : real c = ((Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine Asin.of_val vc ?_
    push_cast; ring
  generalize Log2.reciprocals.getD j 0 = I at *
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have rh : real h = M := by
    unfold real; rw [vh, hM]; push_cast; ring
  have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
  have M2 : M < 2 := by rw [hM]; have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
                        linarith
  have rl : |real l| ≤ 1/2^24*M := by
    unfold real
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    have : (2:ℝ)^24*((val l).natAbs : ℝ) ≤ (2^23+m)*2^126 := by exact_mod_cast vl
    have e : 1/2^24*M*2^149 = (2^23+m)*2^126/2^24 := by rw [hM]; ring
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have rl := abs_le.mp (rl.trans (show 1/2^24*M ≤ 1/2^23 by norm_num; linarith))
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have nearC : |M*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show M*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hM]; push_cast; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  have C1 : (1:ℝ)/2 ≤ I/256 := by linarith
  have C2 : (I:ℝ)/256 ≤ 1 := by linarith
  generalize hC : (I:ℝ)/256 = C at *
  have rl' : |real l| ≤ 1/2^24*M := by
    unfold real
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    have : (2:ℝ)^24*((val l).natAbs : ℝ) ≤ (2^23+m)*2^126 := by exact_mod_cast vl
    have e : 1/2^24*M*2^149 = (2^23+m)*2^126/2^24 := by rw [hM]; ring
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have M1 : 1 ≤ M := by rw [hM]; have : 0 ≤ (m:ℝ)/2^23 := by positivity
                        linarith
  have n1 := abs_le.mp nearC
  have b0 : |real l*C| ≤ 1/2^23 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < C)]
    refine (mul_le_mul (abs_le.mpr rl) C2 (by linarith) (by positivity)).trans (le_of_eq (mul_one _))
  have b0 := abs_le.mp b0
  -- The product, and the difference to 1.
  have om : Ok (DF.mk h l) := ⟨fh, fl, by change |real l| ≤ 1/2^24*|real h|; rw [rh, abs_of_pos (show 0 < M by linarith)]; exact rl'⟩
  have MC : |M*C| = M*C := abs_of_pos (mul_pos (by linarith) (by linarith))
  obtain ⟨⟨x, px⟩, ph, pe⟩ := Softsign.mulf_real om fc (by
      change |real h*real c| ≤ _; rw [rh, rc, MC]; norm_num at n1 ⊢; linarith [n1.2]) (by
      change _ ≤ |real h*real c|; rw [rh, rc, MC]; norm_num at n1 ⊢; linarith [n1.1])
  change |_ - real h*real c| ≤ _*|real h*real c| at ph
  change |_ - (real h + real l)*real c| ≤ _*|real h*real c| at pe
  rw [rh, rc, MC] at ph pe
  have oP := (Softsign.ok_of_pair px).1
  have pe : |dv (asif_df_mul_f ⟨h, l⟩ c) - (M + real l)*C| ≤ 2.019/2^48 := pe.trans (by norm_num at n1 ⊢; linarith [n1.2])
  have ph := abs_le.mp (ph.trans (show 1/2^21*(M*C) ≤ 1.01/2^21 by norm_num at n1 ⊢; linarith [n1.2]))
  obtain ⟨gn, rn⟩ := Softplus.one_neg
  obtain ⟨fz, ez⟩ := addf_any (B := 1.0096) (D := 77/2^13 - 1.2/2^20) oP gn
    (by rw [abs_le]; norm_num at n1 ph ⊢; constructor <;> linarith [n1.1, n1.2, ph.1, ph.2]) (by norm_num)
    (by rw [rn, abs_le]; norm_num at n1 ph ⊢; constructor <;> linarith [n1.1, n1.2, ph.1, ph.2]) (by norm_num)
    (by rw [rn, abs_neg, abs_one]; norm_num)
  rw [rn] at ez
  change Fit _ (AsIf.Logcosh.reduced ⟨h, l⟩ c) at fz
  change |dv (AsIf.Logcosh.reduced ⟨h, l⟩ c) - _| ≤ _ at ez
  generalize AsIf.Logcosh.reduced ⟨h, l⟩ c = z at *
  have ez : |dv z - ((M + real l)*C - 1)| ≤ 4.04/2^48 := by
    have ez := abs_le.mp ez
    have pe := abs_le.mp pe
    rw [abs_le]; norm_num at ez pe ⊢; constructor <;> linarith [ez.1, ez.2, pe.1, pe.2]
  have zb := AsIf.Logcosh.body_near (Softplus.inside_small fz.hi fz.lo (fz.big.trans (by norm_num)) (fz.small.trans (by norm_num)))
  generalize AsIf.Logcosh.logBody z = b at *
  obtain ⟨fb, fd, b1, b2, bg⟩ := zb
  have b1 : |real b.hi| ≤ 78/2^13 := by
    have := Softplus.within_real b1
    rw [Rat.cast_mul, Softplus.unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at this ⊢; linarith
  have b2 : |real b.lo| ≤ 1/2^30 := by
    have := Softplus.within_real b2
    rw [Rat.cast_mul, Softplus.unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at this ⊢; linarith
  have bg := Softplus.within_real bg
  rw [Rat.cast_mul, Softplus.unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_sub, Rat.cast_add,
    Logf.ln_series, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv, ← Softsign.real_rv,
    ← le_div_iff₀ (by positivity)] at bg
  change |dv b - Log.poly Logf.coeffs (dv z)| ≤ _ at bg
  -- The entry of the table.
  generalize lead j (expWord e) = t at *
  have entry := Softplus.within_real entry
  rw [Rat.cast_mul, Softplus.unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_sub, Rat.cast_add,
    ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_div, Logf.centers_eq j j65,
    Logf.ln2_eq, ← le_div_iff₀ (by positivity)] at entry
  simp only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at entry
  change |dv t - _| ≤ _ at entry
  have t1 : |real t.hi| ≤ 352/1024 := by
    unfold real
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    have : ((val t.hi).natAbs : ℝ) ≤ 352*2^139 := by exact_mod_cast big
    exact this.trans (by norm_num)
  have t2 : |real t.lo| ≤ 352/1024/2^24 := by
    unfold real
    rw [abs_div, abs_int, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    have : (2:ℝ)^24*((val t.lo).natAbs : ℝ) ≤ 352*2^139 := by exact_mod_cast tiny
    norm_num at this ⊢; linarith
  -- The sum.
  obtain ⟨-, sum⟩ := add_fit (r := t) (s := b) (A := 352/1024) (B := 1/64) ⟨ft, fu, t1, t2.trans (by norm_num)⟩
    ⟨fb, fd, b1.trans (by norm_num), b2.trans (by norm_num)⟩ (by norm_num) (by norm_num)
  have near1 := abs_le.mp ez
  have size : |dv z| ≤ 77/2^13 := by
    rw [abs_le]; norm_num at n1 b0 near1 ⊢; constructor <;> linarith [n1.1, n1.2, b0.1, b0.2, near1.1, near1.2]
  have size' := abs_le.mp size
  have pz := Logf.ln_poly_near size
  have C0 : 0 < C := by linarith
  have P0 : 0 < M + real l := by have := rl.1; norm_num at this ⊢; linarith
  have logs := Log.log_close (a := 1 + dv z) (b := (M + real l)*C) (d := 4.04/2^48) (B := 99/100) (by norm_num)
    (by norm_num at size' ⊢; linarith [size'.1]) (by norm_num at n1 b0 ⊢; linarith [n1.1, b0.1])
    (by rwa [show 1 + dv z - (M + real l)*C = dv z - ((M + real l)*C - 1) by ring])
  rw [Real.log_mul P0.ne' C0.ne'] at logs
  have ln : |(e:ℝ)*(Log.ln2/2^100) - e*log 2| ≤ 1/2^99 := by
    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (Nat.cast_nonneg e)]
    have : (e:ℝ) ≤ 1 := by exact_mod_cast e1
    calc _ ≤ 1*(1/2^99:ℝ) := by gcongr
      _ = _ := by ring
  have key : |dv (asif_df_add t b) - (log (real h + real l) - e*log 2)| ≤ 6/2^48 := by
    rw [rh]
    have sum := abs_le.mp sum
    have bg := abs_le.mp bg
    have entry := abs_le.mp entry
    have logs := abs_le.mp logs
    have pz := abs_le.mp pz
    have ln := abs_le.mp ln
    have tab := abs_le.mp tab
    push_cast at bg entry
    rw [abs_le]
    norm_num at sum bg entry logs pz ln tab ⊢
    constructor <;> linarith [sum.1, sum.2, bg.1, bg.2, entry.1, entry.2, logs.1, logs.2, pz.1, pz.2, ln.1, ln.2, tab.1, tab.2]
  refine ⟨key, fun large => ?_⟩
  have a : |log (real h + real l) - e*log 2| - |dv (asif_df_add t b)| ≤ |dv (asif_df_add t b) - (log (real h + real l) - e*log 2)| := by
    rw [abs_sub_comm (dv (asif_df_add t b))]; exact abs_sub_abs_le_abs_sub _ _
  have s1 := abs_sub_abs_le_abs_sub (dv (asif_df_add t b)) (dv t + dv b)
  have s2 := abs_add_le (real t.hi + real b.hi) (real t.lo + real b.lo)
  rw [show real t.hi + real b.hi + (real t.lo + real b.lo) = dv t + dv b by unfold dv; ring] at s2
  have s3 := abs_add_le (real t.lo) (real b.lo)
  have k' := key.trans (show (6:ℝ)/2^48 ≤ 1/2^12 by norm_num)
  have sum' := sum.trans (show (3+1/2^6 : ℝ)/2^48*(352/1024+1/64) ≤ 1/2^12 by norm_num)
  have t2' := t2.trans (show (352:ℝ)/1024/2^24 ≤ 1/2^12 by norm_num)
  have b2' := b2.trans (show (1:ℝ)/2^30 ≤ 1/2^12 by norm_num)
  have low : (1:ℝ)/2^8 - 1/2^12 - 1/2^12 - 1/2^12 - 1/2^12 ≤ |real t.hi + real b.hi| := by linarith
  refine (Asin.df_add_real (L := 1/2^25) ft fu fb fd ?_ ?_ ?_).1
  · norm_num [-abs_nonneg] at t2 b2 ⊢; linarith
  · exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left low (by norm_num))
  · norm_num [-abs_nonneg] at t1 b1 ⊢; linarith

/-- The fields of a word from bounds of its value. -/
theorem fields_real {h : BitVec 32} (_ : finite h) {e a b : ℕ} (e1 : e ≤ 1) (ab : a < 2^23) (bb : b < 2^23)
    (lo : (2^23+a:ℝ)/2^(23+e) ≤ real h) (hi : real h ≤ (2^23+b:ℝ)/2^(23+e)) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ h.toNat = (127-e)*2^23 + m := by
  have P : (0:ℝ) < 2^149 := by positivity
  have pos : 0 < real h := lt_of_lt_of_le (by positivity) lo
  have hs : h.toNat < 2^31 := by
    by_contra n
    have c := (val_code h).2.2 (not_lt.mp n)
    have : real h ≤ 0 := by
      unfold real; rw [div_nonpos_iff]; right
      refine ⟨?_, P.le⟩
      have : val h ≤ 0 := by omega
      exact_mod_cast this
    linarith
  have r := Atan.real_of_code hs
  have code (k : ℕ) (hk : k < 2^23) : (value F.n ((127-e)*2^23+k) : ℝ)/2^149 = (2^23+k:ℝ)/2^(23+e) := by
    rw [value_fields (by omega), show ((127-e)*2^23+k) % 2^23 = k by omega, show ((127-e)*2^23+k)/2^23 - 1 = 126-e by omega,
      div_eq_div_iff P.ne' (by positivity)]
    push_cast
    rw [show (2:ℝ)^149 = 2^(126-e)*2^(23+e) by rw [← pow_add]; congr 1; omega]
    ring
  rw [r] at lo hi
  rw [← code a ab, div_le_div_iff_of_pos_right P, Nat.cast_le, value_le] at lo
  rw [← code b bb, div_le_div_iff_of_pos_right P, Nat.cast_le, value_le] at hi
  exact ⟨h.toNat - (127-e)*2^23, by omega, by omega, by omega⟩

/-- **`asif_lgamma_log_df_pos`** next to 1. -/
theorem near_one {y : DF} (o : Ok y) (h : 1.01 ≤ real y.hi ∧ real y.hi ≤ 1.285 ∨ 0.71 ≤ real y.hi ∧ real y.hi ≤ 0.99) :
    |dv (asif_lgamma_log_df_pos y) - log (dv y)| ≤ 6/2^48 ∧ (1/2^8 ≤ |log (dv y)| → Ok (asif_lgamma_log_df_pos y)) := by
  have sm := o.small
  have small {k : ℕ} (e : val y.hi = k) : 2^24*(val y.lo).natAbs ≤ k := by
    unfold real at sm
    rw [abs_div, abs_div, abs_int, abs_int, e, Int.natAbs_natCast, abs_of_pos (by positivity : (0:ℝ) < 2^149), ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by positivity), one_div_mul_eq_div, le_div_iff₀ (by positivity)] at sm
    rw [Nat.mul_comm]; exact_mod_cast sm
  rcases h with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · obtain ⟨m, m1, m2, code⟩ := fields_real o.hi (e := 0) (a := 83886) (b := 2400000) (by omega) (by omega) (by omega)
      (by norm_num at lo ⊢; linarith) (by norm_num at hi ⊢; linarith)
    have code : y.hi.toNat = 127*2^23 + m := by omega
    have v : val y.hi = ((2^23+m : ℕ) : ℤ)*2^126 := by
      have v := val_pos (h := y.hi) (by omega)
      rw [code, value_fields (by omega), show (127*2^23+m) % 2^23 = m by omega,
        show (127*2^23+m)/2^23 - 1 = 126 by omega] at v
      rw [v]; push_cast; ring
    obtain ⟨fl, el⟩ := Softplus.times_one o.lo
    have vl : val (fmul y.lo 0x3f800000#32) = val y.lo := by
      unfold real at el
      rw [div_left_inj₀ (by positivity)] at el; exact_mod_cast el
    have r := cell_real (cells_above ((m+2^16)/2^17) (by omega) (by omega)) (by omega) (by omega) rfl o.hi v fl
      (by rw [vl]; exact small (by rw [v]; push_cast; ring))
    rw [AsIf.Logcosh.log_low code (by omega)]
    rw [el, Nat.cast_zero, zero_mul, _root_.sub_zero] at r
    exact r
  · obtain ⟨m, m1, m2, code⟩ := fields_real o.hi (e := 1) (a := 3500000) (b := 8230000) (by omega) (by omega) (by omega)
      (by norm_num at lo ⊢; linarith) (by norm_num at hi ⊢; linarith)
    have code : y.hi.toNat = 126*2^23 + m := by omega
    have v : val y.hi = ((2^23+m : ℕ) : ℤ)*2^125 := by
      have v := val_pos (h := y.hi) (by omega)
      rw [code, value_fields (by omega), show (126*2^23+m) % 2^23 = m by omega,
        show (126*2^23+m)/2^23 - 1 = 125 by omega] at v
      rw [v]; push_cast; ring
    have ylo : |real y.lo| ≤ 2 := by
      refine sm.trans ?_
      rw [abs_of_pos (by linarith)]; norm_num at hi ⊢; linarith
    obtain ⟨fs, vs⟩ := twice_word o.hi (by omega)
    obtain ⟨fl, vl⟩ := twice_word o.lo (lt_trans (code_below ylo) (by norm_num))
    have v2 : val (fmul y.hi 0x40000000#32) = ((2^23+m : ℕ) : ℤ)*2^126 := by rw [vs, v]; ring
    obtain ⟨gs, ws⟩ := Log2.significand_val (show m < 2^23 by omega)
    have same : fmul y.hi 0x40000000#32 = Log2.significand m := by
      refine word_eq fs gs (v2.trans (ws.trans (by push_cast; ring)).symm) ?_
      rw [v2]; positivity
    have sc : (fmul y.hi 0x40000000#32).toNat = 127*2^23 + m := by rw [same]; exact toNat_small (by omega)
    have r := cell_real (cells_below ((m+2^16)/2^17) (by omega) (by omega)) (by omega) (by omega) rfl fs v2 fl
      (by rw [vl, Int.natAbs_mul]
          have := small (k := (2^23+m)*2^125) (by rw [v]; push_cast; ring)
          norm_num at this ⊢; omega)
    rw [below_one code (by omega) _ rfl sc]
    have e : log (real (fmul y.hi 0x40000000#32) + real (fmul y.lo 0x40000000#32)) - ((1:ℕ):ℝ)*log 2 = log (dv y) := by
      have : real (fmul y.hi 0x40000000#32) + real (fmul y.lo 0x40000000#32) = dv y*2 := by
        unfold dv real; rw [vs, vl]; push_cast; ring
      have p : 0 < dv y := by
        have := (abs_le.mp ((abs_of_pos (show 0 < real y.hi by linarith)) ▸ sm)).1
        unfold dv; norm_num at this ⊢; linarith
      rw [this, Real.log_mul p.ne' (by norm_num)]; push_cast; ring
    rw [e] at r
    exact r

end Arithmetic


/-! ### `asif_lgamma_log1p_df` -/

section Log1p
open Softplus (Rel)
variable {t : DF} {T δ : ℝ}

/-- The series of the logarithm for a small negative argument. -/
theorem slopes_minus {E : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 1/63) :
    |E*AsIfReal.poly AsIf.Logcosh.slopes E - -log (1 - E)| ≤ 0.2/2^48*E := by
  have a : |E| ≤ 1/63 := by rw [abs_of_nonneg E0]; exact E1
  have s := abs_log_sub_add_sum_range_le (show |E| < 1 by linarith) 9
  have r : |E|^(9+1)/(1 - |E|) ≤ 0.02/2^48*E := by
    rw [abs_of_nonneg E0, div_le_iff₀ (by linarith)]
    calc E^(9+1) = E^9*E := by ring
      _ ≤ (1/63)^9*E := by gcongr
      _ ≤ 0.02/2^48*0.98*E := by gcongr; norm_num
      _ = 0.02/2^48*E*0.98 := by ring
      _ ≤ 0.02/2^48*E*(1 - E) := by gcongr; linarith
  have s := abs_le.mp (s.trans r)
  have p (n : ℕ) : 0 ≤ E*E^n ∧ E*E^n ≤ E := ⟨by positivity, mul_le_of_le_one_right E0 (pow_le_one₀ E0 (by linarith))⟩
  have p2 := p 2
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p8 : 0 ≤ E*E^8 ∧ E*E^8/9 ≤ 0.127/2^48*E := by
    refine ⟨by positivity, ?_⟩
    calc E*E^8/9 ≤ E*(1/63)^8/9 := by gcongr
      _ = (1/63)^8/9*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) E0
  have e : E*AsIfReal.poly AsIf.Logcosh.slopes E - -log (1 - E) =
      (∑ i ∈ Finset.range 9, E^(i+1)/(i+1) + log (1 - E)) - E*E^8/9 + ((422550200076076467165567735125/2^100 - 1/3)*(E*E^2) +
      (253530120045645880299340641075/2^100 - 1/5)*(E*E^4) + (211275100038038233582783867563/2^100 - 1/6)*(E*E^5) +
      (181092942889747057356671886482/2^100 - 1/7)*(E*E^6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, AsIf.Logcosh.slopes, AsIfReal.poly]
    push_cast; ring
  rw [e, abs_le]
  norm_num at s p8 ⊢
  constructor <;> linarith [s.1, s.2, p2.1, p2.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p8.1, p8.2]

/-- Both signs. -/
theorem slopes_both (h : |T| ≤ 1/63) : |T*AsIfReal.poly AsIf.Logcosh.slopes (-T) - log (1 + T)| ≤ 0.2/2^48*|T| := by
  rcases le_total 0 T with s | s
  · rw [abs_of_nonneg s] at h ⊢; exact Logcosh.slopes_near s h
  · rw [abs_of_nonpos s] at h ⊢
    have k := slopes_minus (E := -T) (by linarith) h
    rw [show T*AsIfReal.poly AsIf.Logcosh.slopes (-T) - log (1 + T) =
      -(-T*AsIfReal.poly AsIf.Logcosh.slopes (-T) - -log (1 - -T)) by rw [sub_neg_eq_add 1 T]; ring, abs_neg]
    exact k

/-- The size of the logarithm next to 1. -/
theorem log_size (h : |T| ≤ 1/60) : |T| ≤ 1.017*|log (1 + T)| ∧ |log (1 + T)| ≤ 1.017*|T| := by
  have a := abs_le.mp h
  have P : 0 < 1 + T := by linarith [a.1]
  have u := log_le_sub_one_of_pos P
  have l := one_sub_inv_le_log_of_pos P
  have e : 1 - (1 + T)⁻¹ = T/(1 + T) := by field_simp; ring
  rw [e] at l
  rcases le_total 0 T with s | s
  · have b : T/1.017 ≤ T/(1 + T) := by gcongr; norm_num at a ⊢; linarith [a.2]
    have L0 : 0 ≤ log (1 + T) := le_trans (by positivity) l
    rw [abs_of_nonneg s, abs_of_nonneg L0]
    rw [div_le_iff₀ (by norm_num)] at b
    have b2 := mul_le_mul_of_nonneg_right l (show (0:ℝ) ≤ 1.017 by norm_num)
    constructor <;> linarith
  · have L0 : log (1 + T) ≤ 0 := by linarith
    rw [abs_of_nonpos s, abs_of_nonpos L0]
    have b : -T/(1 + T) ≤ -T*1.017 := by
      rw [div_le_iff₀ P]
      have : 1 ≤ 1.017*(1 + T) := by norm_num at a ⊢; linarith [a.1]
      calc -T = -T*1 := by ring
        _ ≤ -T*(1.017*(1 + T)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = _ := by ring
    rw [neg_div] at b
    constructor <;> linarith

/-- The error of the series, in units of `2^-48`. -/
noncomputable def slopeGap : ℝ := 700/64

/-- **Small arguments**: the series, with a relative error. -/
theorem log1p_small (R : Rel t T δ) (T0 : 1/2^55 ≤ |T|) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 600) (c : |real t.hi| < 1/2^6) :
    Rel (asif_lgamma_log1p_df t) (log (1 + T)) (1.03*δ + slopeGap + 6.4) := by
  have Tp : 0 < |T| := lt_of_lt_of_le (by positivity) T0
  obtain ⟨H1, H2⟩ := R.hi (δ1.trans (by norm_num))
  have err := R.err
  rw [AsIf.Logcosh.log_part]
  unfold AsIf.Logcosh.logPart
  rw [Logcosh.mag_test R.ok.hi, decide_eq_true c, cond_t]
  have T2 : |T| ≤ 1/63 := by norm_num [-abs_nonneg] at H1 c ⊢; linarith
  have lb := R.ok.small
  have within {w : W} {q : ℚ} (h : |real w| ≤ q) : AsIf.Model.Within (AsIf.Real32.rv w) q := by
    rw [Softsign.real_rv] at h; exact abs_le.mp (by exact_mod_cast h)
  obtain ⟨pr, sl⟩ := slope_sharp R.ok.hi R.ok.lo (within (by push_cast; norm_num [-abs_nonneg] at c ⊢; linarith))
    (within (by push_cast; norm_num [-abs_nonneg] at c lb ⊢; linarith))
  have sl := Softplus.within_real sl
  push_cast at sl
  rw [AsIfReal.poly_cast] at sl
  push_cast at sl
  simp only [← Softsign.real_rv] at sl
  change |dv (AsIf.Logcosh.slope t) - AsIfReal.poly AsIf.Logcosh.slopes (-dv t)| ≤ _ at sl
  have err2 : |dv t - T| ≤ δ/2^48*(1/63) := err.trans (by gcongr)
  have tiny : δ/2^48*(1/63) ≤ 1/2^40 := by
    calc δ/2^48*(1/63) ≤ 600/2^48*(1/63) := by gcongr
      _ ≤ _ := by norm_num
  have err2' := abs_le.mp (err2.trans tiny)
  have T2' := abs_le.mp T2
  have ps := (Logcosh.poly_slope (l := AsIf.Logcosh.slopes) (by decide +kernel) (u := -dv t) (v := -T)
    (by rw [abs_le]; norm_num at err2' T2' ⊢; constructor <;> linarith [err2'.1, err2'.2, T2'.1, T2'.2])
    (by rw [abs_neg]; exact T2.trans (by norm_num))).2
  rw [show -dv t - -T = -(dv t - T) by ring, abs_neg] at ps
  have sn := slopes_both (T := T) T2
  obtain ⟨s1, s2⟩ := log_size (T := T) (T2.trans (by norm_num))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = dv (AsIf.Logcosh.slope t) := ⟨_, rfl⟩
  rw [← hQ] at sl
  generalize log (1 + T) = L at *
  have near : |Q*T - L| ≤ (slopeGap + 0.02*δ + 0.2)/2^48*|T| := by
    have q : |Q - AsIfReal.poly AsIf.Logcosh.slopes (-T)| ≤ (slopeGap + 0.02*δ)/2^48 := by
      have a := abs_add_le (Q - AsIfReal.poly AsIf.Logcosh.slopes (-dv t))
        (AsIfReal.poly AsIf.Logcosh.slopes (-dv t) - AsIfReal.poly AsIf.Logcosh.slopes (-T))
      rw [sub_add_sub_cancel] at a
      have b : 1.2*(δ/2^48*(1/63)) ≤ 0.02*δ/2^48 := by
        rw [show 1.2*(δ/2^48*(1/63)) = 1.2/63*δ/2^48 by ring]; gcongr; norm_num
      unfold slopeGap
      norm_num [-abs_nonneg] at a sl ps err2 b ⊢; linarith
    have a := abs_add_le (T*(Q - AsIfReal.poly AsIf.Logcosh.slopes (-T))) (T*AsIfReal.poly AsIf.Logcosh.slopes (-T) - L)
    rw [show T*(Q - AsIfReal.poly AsIf.Logcosh.slopes (-T)) + (T*AsIfReal.poly AsIf.Logcosh.slopes (-T) - L) = Q*T - L by ring,
      abs_mul] at a
    have b := mul_le_mul_of_nonneg_left q Tp.le
    calc _ ≤ |T| * ((slopeGap + 0.02*δ)/2^48) + 0.2/2^48*|T| := by linarith
      _ = _ := by ring
  have G1 : slopeGap ≤ 11 := by unfold slopeGap; norm_num
  have G0 : 0 ≤ slopeGap := by unfold slopeGap; norm_num
  have small : (slopeGap + 0.02*δ + 0.2)/2^48 ≤ 1/2^42 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have L0 : 0 < |L| := by linarith
  -- The sizes of the product.
  have nearL : |Q*T - L| ≤ 1.017*((slopeGap + 0.02*δ + 0.2)/2^48)*|L| := by
    refine near.trans ?_
    calc _ ≤ (slopeGap + 0.02*δ + 0.2)/2^48*(1.017*|L|) := by gcongr
      _ = _ := by ring
  have rough : |Q*T - L| ≤ 1/2^41*|L| := nearL.trans (by gcongr; norm_num at small ⊢; linarith)
  have g1 := abs_sub_abs_le_abs_sub L (Q*T)
  have g2 := abs_sub_abs_le_abs_sub (Q*T) L
  rw [abs_sub_comm L] at g1
  have R1 : Rel (AsIf.Logcosh.slope t) Q 0 :=
    ⟨⟨pr.hi, pr.lo, (Expm1.pair_ratio pr).trans (le_of_eq (by ring))⟩, by rw [← hQ]; simp⟩
  have m := R1.mul (τ := 0 + δ + 6.002) R (by norm_num) (δ1.trans (by norm_num)) (by rw [zero_mul]; positivity)
    (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) (by norm_num [-abs_nonneg, -abs_mul] at *; linarith) le_rfl
  refine ⟨m.ok, ?_⟩
  have e := m.err
  have a := abs_add_le (dv (asif_df_mul (AsIf.Logcosh.slope t) t) - Q*T) (Q*T - L)
  rw [sub_add_sub_cancel] at a
  have q2 : |Q*T| ≤ (1 + 1/2^41)*|L| := by linarith
  calc _ ≤ (0 + δ + 6.002)/2^48*((1 + 1/2^41)*|L|) + 1.017*((slopeGap + 0.02*δ + 0.2)/2^48)*|L| := by
        refine a.trans (add_le_add (e.trans ?_) nearL); gcongr
    _ = ((0 + δ + 6.002)*(1 + 1/2^41) + 1.017*(slopeGap + 0.02*δ + 0.2))/2^48*|L| := by ring
    _ ≤ (1.03*δ + slopeGap + 6.4)/2^48*|L| := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num at G1 ⊢; linarith) (by positivity)) (abs_nonneg _)

/-- **Arguments from `2^-6` on**: the table, with an absolute error. -/
theorem log1p_large (R : Rel t T δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 100) (c : 1/2^6 ≤ |real t.hi|) (lo : -0.288 ≤ T) (hi : T ≤ 0.284) :
    Ok (asif_lgamma_log1p_df t) ∧
      |dv (asif_lgamma_log1p_df t) - log (1 + T)| ≤ (6.01 + 1.0002*(δ*|T| + 1.01*(1 + T + |T|))/(1 + T))/2^48 := by
  obtain ⟨H1, H2⟩ := R.hi (δ1.trans (by norm_num))
  rw [AsIf.Logcosh.log_part]
  unfold AsIf.Logcosh.logPart
  rw [Logcosh.mag_test R.ok.hi, decide_eq_false (not_lt.mpr c), cond_f]
  have T2 : 1/65 ≤ |T| := by norm_num [-abs_nonneg] at H2 c ⊢; linarith
  have T3 : |T| ≤ 0.288 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨f1, r1⟩ := AsIfReal.Sigmoid1.one_word
  have S0 : 0 < 1 + T := by linarith
  have aS : |T + 1| = 1 + T := by rw [add_comm]; exact abs_of_pos S0
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (δ*|T| + 1.01*(1 + T + |T|))/(1 + T) := ⟨_, rfl⟩
  have hτ' : τ*(1 + T) = δ*|T| + 1.01*(1 + T + |T|) := by rw [hτ, div_mul_cancel₀ _ S0.ne']
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have τ1 : τ ≤ 100 := by
    rw [hτ, div_le_iff₀ S0]
    have : δ*|T| ≤ 100*0.288 := by gcongr
    norm_num at this ⊢; linarith
  have y := R.addf (q := 0x3f800000#32) (τ := τ) f1 (δ1.trans (by norm_num)) (by rw [r1, aS]; norm_num; linarith)
    (by rw [r1, abs_one]; norm_num; linarith) (by rw [r1, aS]; exact hτ'.ge)
  rw [r1] at y
  generalize asif_df_add_f t 0x3f800000#32 = y' at *
  have err := y.err
  rw [aS] at err
  have small := y.ok.small
  obtain ⟨J1, J2⟩ := y.hi (τ1.trans (by norm_num))
  rw [aS] at J1 J2
  have rough : |dv y' - (T + 1)| ≤ 1/2^40*(1 + T) := err.trans (mul_le_mul_of_nonneg_right (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at τ1 ⊢; linarith) S0.le)
  have rough' := abs_le.mp rough
  have pos : 0 < real y'.hi := by
    by_contra n
    have n := not_lt.mp n
    have c := (abs_le.mp small).2
    rw [abs_of_nonpos n] at c
    have b := rough'.1
    unfold dv at b
    norm_num at b c; linarith
  rw [abs_of_pos pos] at J1 J2
  have side : 1.01 ≤ real y'.hi ∧ real y'.hi ≤ 1.285 ∨ 0.71 ≤ real y'.hi ∧ real y'.hi ≤ 0.99 := by
    rcases le_total 0 T with s | s
    · rw [abs_of_nonneg s] at T2
      left; norm_num at *; constructor <;> linarith
    · rw [abs_of_nonpos s] at T2
      right; norm_num at *; constructor <;> linarith
  obtain ⟨near, good⟩ := near_one y.ok side
  have cl := Log.log_close (a := dv y') (b := T + 1) (B := 0.9999*(1 + T)) (by linarith) (by norm_num at rough' ⊢; linarith [rough'.1])
    (by linarith) err
  have cl2 : τ/2^48*(1 + T)/(0.9999*(1 + T)) = τ/0.9999/2^48 := by field_simp
  rw [cl2, add_comm T 1] at cl
  have ratio : τ/0.9999 ≤ 1.0002*τ := by rw [div_le_iff₀ (by norm_num)]; linarith
  have total : |dv (asif_lgamma_log_df_pos y') - log (1 + T)| ≤ (6.01 + 1.0002*(δ*|T| + 1.01*(1 + T + |T|))/(1 + T))/2^48 := by
    have a := abs_add_le (dv (asif_lgamma_log_df_pos y') - log (dv y')) (log (dv y') - log (1 + T))
    rw [sub_add_sub_cancel] at a
    rw [mul_div_assoc, ← hτ, add_div]
    have : τ/0.9999/2^48 ≤ 1.0002*τ/2^48 := by gcongr
    norm_num [-abs_nonneg] at a near cl this ⊢; linarith
  refine ⟨good ?_, total⟩
  -- The logarithm of the pair is not small.
  have P : 0 < dv y' := by norm_num at rough' ⊢; linarith [rough'.1]
  rcases le_total 0 T with s | s
  · rw [abs_of_nonneg s] at T2
    refine le_trans ?_ (le_abs_self _)
    have b := one_sub_inv_le_log_of_pos P
    have d : (dv y')⁻¹ ≤ (1 + 1/66)⁻¹ := inv_anti₀ (by norm_num) (by norm_num at rough' ⊢; linarith [rough'.1])
    norm_num at b d ⊢; linarith
  · rw [abs_of_nonpos s] at T2
    refine le_trans ?_ (neg_le_abs _)
    have b := log_le_sub_one_of_pos P
    norm_num at rough' b ⊢; linarith [rough'.2]

end Log1p

end AsIfReal.Logerfc
