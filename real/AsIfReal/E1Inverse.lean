import AsIfReal.E1Cells
import AsIf.MathCore.E1Inverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
What the cells of `AsIf/MathCore/E1Inverse.lean` prove. `F` is `E_1` or `G`, and `X` is the polynomial of a cell. Then
`F(X(m))` is `m` up to a small error, so a word that stays away from `X(m)` has a value of `F` that stays away from `m`.
-/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real Set
open AsIf.Erf (total)
open AsIf.Arc (lineFrom)
open AsIf.E1 (Par Hit Tile fullE residX residE deadOk)
open AsIfReal.Erf (ev ev_int ev_line ev_total)

set_option maxRecDepth 10000

/-! ### Two decreasing functions -/

/-- A function with the derivative `-k(x)/x`, where `k` decreases slowly. -/
structure Curve (F k : ℝ → ℝ) : Prop where
  deriv : ∀ x, 0 < x → HasDerivAt F (-(k x/x)) x
  pos : ∀ x, 0 < x → 0 < k x
  one : ∀ x, 0 < x → k x ≤ 1
  anti : ∀ x y, 0 < x → x ≤ y → k y ≤ k x
  slow : ∀ x y, 0 < x → x ≤ y → x ≤ 2 → k x - 2*(y-x)/x ≤ k y

theorem curve_E1 : Curve E1 (fun x => exp (-x)) where
  deriv _ hx := hasDerivAt hx
  pos _ _ := exp_pos _
  one x hx := exp_le_one_iff.mpr (by linarith)
  anti x y _ h := exp_le_exp.mpr (by linarith)
  slow x y hx h x2 := by
    have a := add_one_le_exp (-(y-x))
    have b := exp_le_one_iff.mpr (show -x ≤ 0 by linarith)
    have e : exp (-y) = exp (-x)*exp (-(y-x)) := by rw [← exp_add]; congr 1; ring
    have c := mul_le_mul_of_nonneg_left a (exp_pos (-x)).le
    have d := mul_le_mul_of_nonneg_right b (show 0 ≤ y-x by linarith)
    have g : y - x ≤ 2*(y-x)/x := by rw [le_div_iff₀ hx]; nlinarith
    rw [e]; nlinarith

theorem curve_G : Curve G (fun x => 1 - x*G x) where
  deriv x hx := (hasDerivAt_G hx).congr_deriv (by field_simp; ring)
  pos x hx := by have := G_lt hx; rw [lt_div_iff₀ hx] at this; linarith
  one x hx := by have := mul_pos hx (G_pos hx); linarith
  anti x y hx h := by
    have := down (f := fun s => 1 - s*G s) (f' := fun s => -(1*G s + s*(G s - 1/s))) h
      (fun s hs _ => (((hasDerivAt_id s).mul (hasDerivAt_G (hx.trans_le hs))).const_sub 1))
      (fun s hs _ => by
        have s0 := hx.trans_le hs
        have := G_lower s0
        rw [div_le_iff₀ (by linarith)] at this
        have : s*(G s - 1/s) = s*G s - 1 := by field_simp
        linarith)
    exact this
  slow x y hx h _ := by
    have := down (f := fun s => -(1 - s*G s) - 2/x*s) (f' := fun s => 1*G s + s*(G s - 1/s) - 2/x) h
      (fun s hs _ => ((((hasDerivAt_id s).mul (hasDerivAt_G (hx.trans_le hs))).const_sub 1).neg.sub
        ((hasDerivAt_id s).const_mul (2/x))).congr_deriv (by simp only [id]; ring))
      (fun s hs _ => by
        have s0 := hx.trans_le hs
        have a := G_upper s0
        have b : 1/s ≤ 1/x := by gcongr
        have c : s*(G s - 1/s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos s0.le (by linarith)
        have d : 2/x = 1/x + 1/x := by ring
        have e : 0 < 1/x := by positivity
        linarith)
    have e : 2*(y-x)/x = 2/x*y - 2/x*x := by field_simp
    rw [e]; linarith

namespace Curve
variable {F k : ℝ → ℝ} (C : Curve F k)
include C

theorem mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : F y ≤ F x :=
  down h (fun s hs _ => C.deriv s (hx.trans_le hs))
    (fun s hs _ => by have := div_pos (C.pos s (hx.trans_le hs)) (hx.trans_le hs); linarith)

/-- Towards smaller arguments. -/
theorem left {x y : ℝ} (hy : 0 < y) (h : y ≤ x) : F x + k x/x*(x-y) ≤ F y := by
  have x0 := hy.trans_le h
  have := down (f := fun s => F s + k x/x*s) (f' := fun s => -(k s/s) + k x/x) h
    (fun s hs _ => ((C.deriv s (hy.trans_le hs)).add ((hasDerivAt_id s).const_mul (k x/x))).congr_deriv (by ring))
    (fun s hs1 hs2 => by
      have s0 := hy.trans_le hs1
      have : k x/x ≤ k s/s := div_le_div₀ (C.pos s s0).le (C.anti s x s0 hs2) s0 hs2
      linarith)
  linarith [mul_sub (k x/x) x y]

/-- Towards larger arguments. -/
theorem right {x y δ : ℝ} (hx : 0 < x) (x2 : x ≤ 2) (kx : 1/5 ≤ k x) (δ0 : 0 ≤ δ) (hδ : δ ≤ x/2^20) (h : x + δ ≤ y) :
    F y ≤ F x - k x/x*(1 - 1/2^15)*δ := by
  have low {s : ℝ} (h1 : x ≤ s) (h2 : s ≤ x+δ) : k x/x*(1 - 1/2^15) ≤ k s/s := by
    have s0 := hx.trans_le h1
    have a := C.slow x s hx h1 x2
    have b : 2*(s-x)/x ≤ 2/2^20 := by rw [div_le_iff₀ hx]; linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hx s0]
    have c : k x*(1 - 1/2^16) ≤ k s := by linarith
    have d : s ≤ x*(1 + 1/2^20) := by linarith
    have kp := C.pos x hx
    calc k x*(1 - 1/2^15)*s ≤ k x*(1 - 1/2^15)*(x*(1 + 1/2^20)) := by
          refine mul_le_mul_of_nonneg_left d (mul_nonneg kp.le (by norm_num))
      _ = k x*x*((1 - 1/2^15)*(1 + 1/2^20)) := by ring
      _ ≤ k x*x*(1 - 1/2^16) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = k x*(1 - 1/2^16)*x := by ring
      _ ≤ _ := by gcongr
  have := down (f := fun s => F s + k x/x*(1 - 1/2^15)*s) (f' := fun s => -(k s/s) + k x/x*(1 - 1/2^15))
    (show x ≤ x+δ by linarith)
    (fun s hs _ => ((C.deriv s (hx.trans_le hs)).add ((hasDerivAt_id s).const_mul (k x/x*(1 - 1/2^15)))).congr_deriv (by ring))
    (fun s hs1 hs2 => by linarith [low hs1 hs2])
  have m := C.mono (show 0 < x+δ by linarith) h
  linarith [mul_add (k x/x*(1 - 1/2^15)) x δ]

/-- The function does not change much. -/
theorem gentle {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : F x - F y ≤ (y-x)/x := by
  have := down (f := fun s => -F s - 1/x*s) (f' := fun s => k s/s - 1/x) h
    (fun s hs _ => ((C.deriv s (hx.trans_le hs)).neg.sub ((hasDerivAt_id s).const_mul (1/x))).congr_deriv (by ring))
    (fun s hs _ => by
      have s0 := hx.trans_le hs
      have : k s/s ≤ 1/x := div_le_div₀ zero_le_one (C.one s s0) hx hs
      linarith)
  have e : (y-x)/x = 1/x*y - 1/x*x := by field_simp
  rw [e]; linarith

end Curve

/-! ### Errors along a cell -/

theorem fence {Φ Φ' : ℝ → ℝ} {R η : ℝ} (R0 : 0 < R) (h : ∀ t, 0 ≤ t → t ≤ 1 → HasDerivAt Φ (Φ' t) t)
    (e : ∀ t, 0 ≤ t → t ≤ 1 → ∃ c ρ, 0 ≤ c ∧ |ρ| < R ∧ Φ' t = -c*Φ t + ρ) (s : |Φ 0| ≤ η) {t : ℝ} (h1 : 0 ≤ t)
    (h2 : t ≤ 1) : |Φ t| ≤ η + R*t := by
  have η0 := (abs_nonneg _).trans s
  have s := abs_le.mp s
  have dB (x : ℝ) : HasDerivAt (fun t : ℝ => η + R*t) R x :=
    (((hasDerivAt_id x).const_mul R).const_add η).congr_deriv (by ring)
  have one := image_le_of_deriv_right_lt_deriv_boundary (f := Φ) (f' := Φ') (a := 0) (b := 1)
    (fun x hx => (h x hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => (h x hx.1 hx.2.le).hasDerivWithinAt)
    (B := fun t => η + R*t) (B' := fun _ => R) (by simpa using s.2) dB (fun x hx eq => by
      obtain ⟨c, ρ, c0, hρ, e⟩ := e x hx.1 hx.2.le
      have : 0 ≤ c*(η + R*x) := mul_nonneg c0 (add_nonneg η0 (mul_nonneg R0.le hx.1))
      rw [e, eq]
      linarith [(abs_lt.mp hρ).2]) ⟨h1, h2⟩
  have two := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -Φ t) (f' := fun t => -Φ' t) (a := 0) (b := 1)
    (fun x hx => (h x hx.1 hx.2).neg.continuousAt.continuousWithinAt) (fun x hx => (h x hx.1 hx.2.le).neg.hasDerivWithinAt)
    (B := fun t => η + R*t) (B' := fun _ => R) (by simp only [mul_zero, add_zero]; linarith [s.1]) dB (fun x hx eq => by
      obtain ⟨c, ρ, c0, hρ, e⟩ := e x hx.1 hx.2.le
      have : 0 ≤ c*(η + R*x) := mul_nonneg c0 (add_nonneg η0 (mul_nonneg R0.le hx.1))
      have eq : Φ x = -(η + R*x) := by linarith
      rw [e, eq]
      linarith [(abs_lt.mp hρ).1]) ⟨h1, h2⟩
  rw [abs_le]; constructor <;> linarith

theorem head_tail (l : List ℤ) {t : ℝ} (ht : |t| ≤ 1) : |ev l t - (l.headD 0 : ℤ)| ≤ total l.tail := by
  cases l with
  | nil => simp [ev]
  | cons a l =>
    have := Erf.unit_mul ht (ev_total l ht)
    simpa [ev] using this

theorem alg_grow {G U : ℝ} (E E' X X' y : ℝ) (G0 : G ≠ 0) (U0 : U ≠ 0) : E'/U*y + E/U*(y*(X'/U)) =
    y*((G*E' + -1*X)/(G*U) + (G*E*X' + U*X)/(G*U*U)) := by
  field_simp
  ring

theorem alg_value {S H X R φ m g : ℝ} (S0 : S ≠ 0) (H0 : H ≠ 0) (X0 : X ≠ 0) (φ0 : φ ≠ 0) (e : φ = H*S - m*X) :
    -((1 - X/S*g)/(X/S))*((R - S*X)/φ/S) - 1/H = -((S*X - R)/(φ*S))*(g - m/H) + -(R/(S*X))/H := by
  have h : m = (H*S - φ)/X := by rw [eq_div_iff X0]; linarith
  rw [h]
  field_simp
  ring

theorem exp_small : exp (13/10 : ℝ) ≤ 4 := by
  have a := add_one_le_exp (-(3/10) : ℝ)
  have b := exp_one_lt_d9
  have c : exp (13/10 : ℝ)*exp (-(3/10)) = exp 1 := by rw [← exp_add]; norm_num
  have := exp_pos (13/10 : ℝ)
  nlinarith

/-- The two walks: `own` holds a polynomial for `e^-X`, the other one forms `1 - m*X`. -/
def Mode (own : Bool) (F k : ℝ → ℝ) : Prop :=
  (own = true ∧ F = E1 ∧ k = fun x => exp (-x)) ∨ (own = false ∧ F = G ∧ k = fun x => 1 - x*G x)

theorem Mode.curve {own : Bool} {F k : ℝ → ℝ} (h : Mode own F k) : Curve F k := by
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact curve_E1
  · exact curve_G

/-- The state at the lower end of a cell. -/
def Start (own : Bool) (F : ℝ → ℝ) (U g M x e κ η : ℕ) : Prop :=
  |F (x/2^U) - M/2^g| ≤ η/2^U ∧ (own = true → |e/2^U*exp (x/2^U) - 1| ≤ κ/2^U)

/-- What holds at every point of a cell. -/
structure At (own : Bool) (F k : ℝ → ℝ) (P : Par) (M : ℕ) (X E : List ℤ) (xl xh el κ η : ℕ) (t : ℝ) : Prop where
  lo : (xl:ℝ) ≤ ev X t
  hi : ev X t ≤ xh
  near : |F (ev X t/2^P.U) - (M+t)/2^P.g| ≤ η/2^P.U
  slope : (el:ℝ)/(2^P.g*2^P.U)*(1 - 1/2^30) ≤ k (ev X t/2^P.U)
  own : own = true → |ev E t/2^P.U*exp (ev X t/2^P.U) - 1| ≤ κ/2^P.U

set_option maxHeartbeats 1600000 in
theorem tile_at {own : Bool} {F k : ℝ → ℝ} (mode : Mode own F k) {P : Par} {list : List Hit} {skip : List ℕ}
    {M x e κ η : ℕ} {X E : List ℤ} {x1 e1 κ' η' a xl xh el : ℕ}
    (T : Tile P own list skip M x e κ η X E x1 e1 κ' η' a xl xh el) (st : Start own F P.U P.g M x e κ η)
    {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : At own F k P M X E xl xh el κ' η' t := by
  have H0 : (0:ℝ) < 2^P.g := by positivity
  have S0 : (0:ℝ) < 2^P.U := by positivity
  have unit {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : |t| ≤ 1 := abs_le.mpr ⟨by linarith, h2⟩
  have xl0 : (1:ℝ) ≤ xl := by exact_mod_cast T.xl0
  have lo {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : (xl:ℝ) ≤ ev X t := by
    have := (abs_le.mp (head_tail X (unit h1 h2))).1
    rw [T.first] at this
    have e : (xl:ℝ) + total X.tail = x := by exact_mod_cast T.xl1
    push_cast at this
    linarith
  have hi {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : ev X t ≤ xh := by
    have := (abs_le.mp (head_tail X (unit h1 h2))).2
    rw [T.first] at this
    have e : (xh:ℝ) = x + total X.tail := by exact_mod_cast T.xh1
    push_cast at this
    linarith
  have top {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : ev X t/2^P.U ≤ 13/10 := by
    have : (10*(xh:ℝ)) ≤ 13*2^P.U := by exact_mod_cast T.high
    rw [div_le_iff₀ S0]; linarith [hi h1 h2]
  have full {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : (el:ℝ) ≤ ev (fullE own P.U P.g M X E) t := by
    have := (abs_le.mp (head_tail (fullE own P.U P.g M X E) (unit h1 h2))).1
    have e : (el:ℝ) + total (fullE own P.U P.g M X E).tail = ((fullE own P.U P.g M X E).headD 0 : ℤ) := by
      exact_mod_cast T.el1
    linarith
  have el0 : (2:ℝ)^P.U*2^P.g ≤ 4*el := by rw [← pow_add]; exact_mod_cast T.el0
  have res {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) := ev_total (residX P.U X (fullE own P.U P.g M X E)) (unit h1 h2)
  have resE {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) := ev_total (residE own P.g X E) (unit h1 h2)
  have κn := T.κn
  have ηn := T.ηn
  have hres : (total (residX P.U X (fullE own P.U P.g M X E)) : ℝ)*2^50 ≤ xl*2^P.U := by exact_mod_cast T.res
  have κ1 : (κ':ℝ)*2^40 ≤ 2^P.U := by exact_mod_cast T.κ1
  have η1 : (η':ℝ)*2^40 ≤ 2^P.U := by exact_mod_cast T.η1
  generalize total (residX P.U X (fullE own P.U P.g M X E)) = q at *
  generalize total (residE own P.g X E) = p at *
  have q0 := Nat.cast_nonneg (α := ℝ) q
  have p0 := Nat.cast_nonneg (α := ℝ) p
  have κ0 := Nat.cast_nonneg (α := ℝ) κ
  have κ0' := Nat.cast_nonneg (α := ℝ) κ'
  have X0 : ev X 0 = x := by
    have : ev X 0 = (X.headD 0 : ℤ) := by cases X <;> simp [ev]
    rw [this, T.first]; simp
  -- the exponential
  have grow : own = true → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |ev E t/2^P.U*exp (ev X t/2^P.U) - 1| ≤ κ'/2^P.U := by
    rintro rfl t h1 h2
    have eE (t : ℝ) : ev (fullE true P.U P.g M X E) t = 2^P.g*ev E t := by
      rw [fullE, Bool.cond_true, ev_scaled]; push_cast; rfl
    have E0 : ev E 0 = e := by
      have hE0 : ev E 0 = (E.headD 0 : ℤ) := by cases E <;> simp [ev]
      have f := full le_rfl zero_le_one
      rw [eE, hE0] at f
      have pos : (0:ℝ) < (E.headD 0 : ℤ) := (mul_pos_iff_of_pos_left H0).mp (lt_of_lt_of_le (by linarith [show (0:ℝ) < 2^P.U*2^P.g by positivity]) f)
      have pos : 0 < E.headD 0 := by exact_mod_cast pos
      have := T.firstE rfl
      rw [hE0]
      exact_mod_cast (show E.headD 0 = (e:ℤ) by omega)
    have key := change (f := fun t => ev E t/2^P.U*exp (ev X t/2^P.U))
      (f' := fun t => exp (ev X t/2^P.U)*(ev (residE true P.g X E) t/(2^P.g*2^P.U) +
        ev (residX P.U X (fullE true P.U P.g M X E)) t/(2^P.g*2^P.U*2^P.U)))
      (C := 4*(p + q/2^P.U)/2^P.g/2^P.U) h1 (fun s _ _ => by
        refine (((hasDerivAt_ev E s).div_const _).mul ((hasDerivAt_ev X s).div_const _).exp).congr_deriv ?_
        change ev (AsIf.E1.der E) s/2^P.U*exp (ev X s/2^P.U) + ev E s/2^P.U*(exp (ev X s/2^P.U)*(ev (AsIf.E1.der X) s/2^P.U)) = _
        rw [residX, residE, Bool.cond_true, ev_plus, ev_plus, ev_times, ev_scaled, ev_scaled, ev_scaled, eE]
        push_cast
        linear_combination alg_grow (ev E s) (ev (AsIf.E1.der E) s) (ev X s) (ev (AsIf.E1.der X) s) (exp (ev X s/2^P.U)) H0.ne'
          S0.ne') (fun s hs1 hs2 => by
        have hs2 := hs2.trans h2
        have b1 : |ev (residE true P.g X E) s/(2^P.g*2^P.U)| ≤ p/(2^P.g*2^P.U) := by
          rw [abs_div, abs_of_pos (show (0:ℝ) < 2^P.g*2^P.U by positivity)]; gcongr; exact resE hs1 hs2
        have b2 : |ev (residX P.U X (fullE true P.U P.g M X E)) s/(2^P.g*2^P.U*2^P.U)| ≤ q/(2^P.g*2^P.U*2^P.U) := by
          rw [abs_div, abs_of_pos (show (0:ℝ) < 2^P.g*2^P.U*2^P.U by positivity)]; gcongr; exact res hs1 hs2
        rw [abs_mul, abs_of_pos (exp_pos _)]
        calc _ ≤ 4*((p:ℝ)/(2^P.g*2^P.U) + (q:ℝ)/(2^P.g*2^P.U*2^P.U)) := by
              refine mul_le_mul ((exp_le_exp.mpr (top hs1 hs2)).trans exp_small) ((abs_add_le _ _).trans (add_le_add b1 b2))
                (abs_nonneg _) (by norm_num)
          _ = _ := by field_simp)
    simp only [X0, E0] at key
    have st0 := st.2 rfl
    have f := floor_gt q (b := 2^P.U) (by positivity)
    have f' := floor_gt (4*(q/2^P.U + p + 2)) (b := 2^P.g) (by positivity)
    have k1 : (κ:ℝ) + 4*(p + q/2^P.U)/2^P.g ≤ κ' := by
      rw [κn]; unfold Par.nextκ
      push_cast at f f' ⊢
      have : 4*(p + (q:ℝ)/2^P.U)/2^P.g ≤ 4*(((q/2^P.U : ℕ) : ℝ) + p + 2)/2^P.g := by
        have f : (q:ℝ)/2^P.U < ((q/2^P.U : ℕ) : ℝ) + 1 := by exact_mod_cast f
        refine div_le_div_of_nonneg_right ?_ H0.le
        linarith
      linarith
    have b : 4*(p + (q:ℝ)/2^P.U)/2^P.g/2^P.U*(t-0) ≤ 4*(p + (q:ℝ)/2^P.U)/2^P.g/2^P.U :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    calc _ = |(ev E t/2^P.U*exp (ev X t/2^P.U) - e/2^P.U*exp (x/2^P.U)) + (e/2^P.U*exp (x/2^P.U) - 1)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 4*(p + (q:ℝ)/2^P.U)/2^P.g/2^P.U + κ/2^P.U := by rw [abs_sub_comm] at key; linarith
      _ = (κ + 4*(p + (q:ℝ)/2^P.U)/2^P.g)/2^P.U := by ring
      _ ≤ _ := by gcongr
  -- the value
  have qx {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) :
      |ev (residX P.U X (fullE own P.U P.g M X E)) t/(2^P.U*ev X t)| ≤ q/xl/2^P.U := by
    have l := lo h1 h2
    have x0 : 0 < ev X t := by linarith
    rw [abs_div, abs_of_pos (show 0 < 2^P.U*ev X t by positivity), div_div, mul_comm (xl:ℝ)]
    gcongr
    exact res h1 h2
  have qx1 : (q:ℝ)/xl/2^P.U ≤ 1/2^50 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have value {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) :
      |F (ev X t/2^P.U) - (M+t)/2^P.g| ≤ η/2^P.U + (2*κ' + 2*(q/xl) + 1)/(2^P.g*2^P.U)*t := by
    refine fence (Φ := fun t => F (ev X t/2^P.U) - (M+t)/2^P.g)
      (Φ' := fun t => -(k (ev X t/2^P.U)/(ev X t/2^P.U))*(ev (AsIf.E1.der X) t/2^P.U) - 1/2^P.g) (by positivity)
      (fun s hs1 hs2 => ?_) (fun s hs1 hs2 => ?_) (by simpa [X0] using st.1) h1 h2
    · have x0 : 0 < ev X s/2^P.U := div_pos (by linarith [lo hs1 hs2]) S0
      exact ((mode.curve.deriv _ x0).comp s ((hasDerivAt_ev X s).div_const _)).sub
        ((((hasDerivAt_id s).const_add (M:ℝ)).div_const _))
    · have l := lo hs1 hs2
      have x0 : 0 < ev X s := by linarith
      have f := full hs1 hs2
      have f0 : 0 < ev (fullE own P.U P.g M X E) s := by
        have : (0:ℝ) < 2^P.U*2^P.g := by positivity
        linarith
      have r := qx hs1 hs2
      have r1 := r.trans qx1
      have eR : ev (residX P.U X (fullE own P.U P.g M X E)) s =
          ev (fullE own P.U P.g M X E) s*ev (AsIf.E1.der X) s + 2^P.U*ev X s := by
        rw [residX, ev_plus, ev_times, ev_scaled]; push_cast; rfl
      obtain ⟨R, hR⟩ : ∃ R, R = ev (residX P.U X (fullE own P.U P.g M X E)) s := ⟨_, rfl⟩
      rw [← hR] at eR r r1
      have dX : ev (AsIf.E1.der X) s = (R - 2^P.U*ev X s)/ev (fullE own P.U P.g M X E) s := by
        rw [eq_div_iff f0.ne']; linarith
      have pos : (0:ℝ) < 2^P.g*2^P.U := by positivity
      rcases mode with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · -- `E_1`
        have ℓ := grow rfl s hs1 hs2
        have eE : ev (fullE true P.U P.g M X E) s = 2^P.g*ev E s := by
          rw [fullE, Bool.cond_true, ev_scaled]; push_cast; rfl
        rw [eE] at f0 dX
        have E0 : 0 < ev E s := (mul_pos_iff_of_pos_left H0).mp f0
        refine ⟨0, _, le_rfl, ?_, by rw [neg_zero, zero_mul, zero_add]⟩
        have e : -(exp (-(ev X s/2^P.U))/(ev X s/2^P.U))*(ev (AsIf.E1.der X) s/2^P.U) - 1/2^P.g =
            ((1 - ev E s/2^P.U*exp (ev X s/2^P.U)) - R/(2^P.U*ev X s))/(2^P.g*(ev E s/2^P.U*exp (ev X s/2^P.U))) := by
          rw [dX, exp_neg]
          have := (exp_pos (ev X s/2^P.U)).ne'
          generalize exp (ev X s/2^P.U) = y at *
          field_simp
          ring
        rw [e]
        have ℓ1 : (κ':ℝ)/2^P.U ≤ 1/2^40 := by rw [div_le_div_iff₀ S0 (by positivity)]; linarith
        generalize ev E s/2^P.U*exp (ev X s/2^P.U) = L at *
        have L0 : 1 - 1/2^40 ≤ L := by linarith [(abs_le.mp ℓ).1]
        have L1 : (0:ℝ) < L := by linarith
        rw [abs_div, abs_of_pos (show (0:ℝ) < 2^P.g*L by positivity), div_lt_div_iff₀ (by positivity) pos]
        have top : |1 - L - R/(2^P.U*ev X s)| ≤ (κ' + q/xl)/2^P.U := by
          have a := abs_sub (1 - L) (R/(2^P.U*ev X s))
          rw [abs_sub_comm 1 L] at a
          have : (κ' + (q:ℝ)/xl)/2^P.U = κ'/2^P.U + q/xl/2^P.U := by ring
          linarith
        have c0 : (0:ℝ) ≤ κ' + q/xl := by positivity
        calc _ ≤ (κ' + (q:ℝ)/xl)/2^P.U*(2^P.g*2^P.U) := by gcongr
          _ = (κ' + (q:ℝ)/xl)*2^P.g := by field_simp
          _ < (2*κ' + 2*((q:ℝ)/xl) + 1)*(2^P.g*L) := by
            have : κ' + (q:ℝ)/xl < (2*κ' + 2*((q:ℝ)/xl) + 1)*L := by nlinarith
            nlinarith
      · -- `G`
        have eE : ev (fullE false P.U P.g M X E) s = 2^P.g*2^P.U - (M+s)*ev X s := by
          rw [fullE, Bool.cond_false, ev_plus, ev_one, ev_scaled, ev_times, ev_two]; push_cast; rw [pow_add]; ring
        have Rx : R ≤ 2^P.U*ev X s := by
          have := (abs_le.mp r1).2
          rw [div_le_iff₀ (by positivity)] at this
          have : 0 < 2^P.U*ev X s := by positivity
          linarith
        refine ⟨(2^P.U*ev X s - R)/(ev (fullE false P.U P.g M X E) s*2^P.U), -(R/(2^P.U*ev X s))/2^P.g,
          div_nonneg (by linarith) (mul_pos f0 S0).le, ?_, ?_⟩
        · rw [abs_div, abs_neg, abs_of_pos H0]
          calc _ ≤ (q:ℝ)/xl/2^P.U/2^P.g := by gcongr
            _ = (q:ℝ)/xl/(2^P.g*2^P.U) := by field_simp
            _ < _ := by gcongr; have : (0:ℝ) ≤ (q:ℝ)/xl := by positivity
                        linarith
        · rw [dX]
          exact alg_value S0.ne' H0.ne' x0.ne' f0.ne' eE
  have near {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ 1) : |F (ev X t/2^P.U) - (M+t)/2^P.g| ≤ η'/2^P.U := by
    refine (value h1 h2).trans ?_
    have f := floor_gt q (b := xl) T.xl0
    have f' := floor_gt (3*κ' + 4*(q/xl + 1)) (b := 2^P.g) (by positivity)
    have c0 : (0:ℝ) ≤ (2*κ' + 2*(q/xl) + 1)/(2^P.g*2^P.U) := by positivity
    have k1 : (η:ℝ) + (2*κ' + 2*(q/xl) + 1)/2^P.g ≤ η' := by
      rw [ηn]; unfold Par.nextη
      push_cast at f' ⊢
      have : (2*κ' + 2*((q:ℝ)/xl) + 1)/2^P.g ≤ (3*κ' + 4*(((q/xl : ℕ) : ℝ) + 1))/2^P.g := by
        have := Nat.cast_nonneg (α := ℝ) (q/xl)
        gcongr ?_/_; linarith
      linarith
    calc _ ≤ η/2^P.U + (2*κ' + 2*((q:ℝ)/xl) + 1)/(2^P.g*2^P.U) := by linarith [mul_le_of_le_one_right c0 h2]
      _ = (η + (2*κ' + 2*((q:ℝ)/xl) + 1)/2^P.g)/2^P.U := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨lo h1 h2, hi h1 h2, near h1 h2, ?_, fun o => grow o t h1 h2⟩
  have f := full h1 h2
  have x0 : 0 < ev X t := by linarith [lo h1 h2]
  have pos : (0:ℝ) < 2^P.g*2^P.U := by positivity
  have q4 : 1/4 ≤ (el:ℝ)/(2^P.g*2^P.U) := by rw [le_div_iff₀ pos]; linarith
  rcases mode with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have ℓ := grow rfl t h1 h2
    have eE : ev (fullE true P.U P.g M X E) t = 2^P.g*ev E t := by
      rw [fullE, Bool.cond_true, ev_scaled]; push_cast; rfl
    rw [eE] at f
    have ℓ1 : (κ':ℝ)/2^P.U ≤ 1/2^40 := by rw [div_le_div_iff₀ S0 (by positivity)]; linarith
    have ℓ2 := (abs_le.mp ℓ).2
    have a : (el:ℝ)/(2^P.g*2^P.U) ≤ ev E t/2^P.U := by rw [div_le_div_iff₀ pos S0]; nlinarith
    have b : exp (ev X t/2^P.U)*exp (-(ev X t/2^P.U)) = 1 := by rw [← exp_add]; simp
    have c := exp_pos (-(ev X t/2^P.U))
    dsimp only
    have d : ev E t/2^P.U ≤ (1 + 1/2^40)*exp (-(ev X t/2^P.U)) := by
      calc ev E t/2^P.U = ev E t/2^P.U*exp (ev X t/2^P.U)*exp (-(ev X t/2^P.U)) := by rw [mul_assoc, b, mul_one]
        _ ≤ _ := by gcongr; linarith
    have e : (el:ℝ)/(2^P.g*2^P.U) ≤ (1 + 1/2^40)*exp (-(ev X t/2^P.U)) := a.trans d
    generalize exp (-(ev X t/2^P.U)) = y at *
    nlinarith
  · have eE : ev (fullE false P.U P.g M X E) t = 2^P.g*2^P.U - (M+t)*ev X t := by
      rw [fullE, Bool.cond_false, ev_plus, ev_one, ev_scaled, ev_times, ev_two]; push_cast; rw [pow_add]; ring
    rw [eE] at f
    have n := abs_le.mp (near h1 h2)
    have η2 : (η':ℝ)/2^P.U ≤ 1/2^40 := by rw [div_le_div_iff₀ S0 (by positivity)]; linarith
    have x1 : 0 < ev X t/2^P.U := by positivity
    have a : (el:ℝ)/(2^P.g*2^P.U) ≤ 1 - (M+t)/2^P.g*(ev X t/2^P.U) := by
      rw [div_le_iff₀ pos]
      calc (el:ℝ) ≤ _ := f
        _ = _ := by field_simp
    dsimp only
    have b := top h1 h2
    generalize G (ev X t/2^P.U) = g at *
    generalize ev X t/2^P.U = y at *
    generalize (M+t)/2^P.g = m at *
    have c : y*(g - m) ≤ 13/10*(1/2^40) :=
      (mul_le_mul_of_nonneg_left (by linarith [n.2]) x1.le).trans (mul_le_mul_of_nonneg_right b (by positivity))
    linarith [mul_sub y g m, mul_comm m y]

/-! ### Words near a midpoint -/

/-- A word at the distance `D` from `X` has a value that differs from `m` by `W/2^U`. -/
theorem jump {own : Bool} {F k : ℝ → ℝ} (C : Curve F k) {P : Par} {M : ℕ} {X E : List ℤ} {xl xh el κ η : ℕ} {t : ℝ}
    (A : At own F k P M X E xl xh el κ η t) (xl0 : 1 ≤ xl) (high : 10*xh ≤ 13*2^P.U) (el0 : 2^(P.U+P.g) ≤ 4*el)
    {D : ℕ} {W : ℝ} (hW : W*(xh*2^P.g*1025) ≤ D*(el*1024)) (D1 : 2^20*D ≤ xl) {n : ℕ} (n0 : 0 < n) :
    ((n:ℝ) + D ≤ ev X t → F (ev X t/2^P.U) + W*(1 + 1/2^11)/2^P.U ≤ F (n/2^P.U)) ∧
    (ev X t + D ≤ n → F (n/2^P.U) ≤ F (ev X t/2^P.U) - W*(1 + 1/2^11)/2^P.U) := by
  have H0 : (0:ℝ) < 2^P.g := by positivity
  have S0 : (0:ℝ) < 2^P.U := by positivity
  have xl0 : (1:ℝ) ≤ xl := by exact_mod_cast xl0
  have high : 10*(xh:ℝ) ≤ 13*2^P.U := by exact_mod_cast high
  have el0 : (2:ℝ)^P.U*2^P.g ≤ 4*el := by rw [← pow_add]; exact_mod_cast el0
  have D1 : 2^20*(D:ℝ) ≤ xl := by exact_mod_cast D1
  have n0 : (0:ℝ) < n := by exact_mod_cast n0
  obtain ⟨lo, hi, -, sl, -⟩ := A
  have D0 := Nat.cast_nonneg (α := ℝ) D
  generalize ev X t = x at *
  have x0 : 0 < x := by linarith
  have xh0 : (0:ℝ) < xh := by linarith
  have y0 : 0 < x/2^P.U := by positivity
  have pos : (0:ℝ) < 2^P.g*2^P.U := by positivity
  have e0 : (0:ℝ) < el := by have : (0:ℝ) < 2^P.U*2^P.g := by positivity
                             linarith
  have q4 : 1/4 ≤ (el:ℝ)/(2^P.g*2^P.U) := by rw [le_div_iff₀ pos]; linarith
  have x2 : x/2^P.U ≤ 2 := by rw [div_le_iff₀ S0]; linarith
  have kx : 1/5 ≤ k (x/2^P.U) := by linarith
  -- the slope
  have c1 : (el:ℝ)/(2^P.g*xh)*(1 - 1/2^30) ≤ k (x/2^P.U)/(x/2^P.U) := by
    rw [le_div_iff₀ y0]
    refine le_trans ?_ sl
    calc (el:ℝ)/(2^P.g*xh)*(1 - 1/2^30)*(x/2^P.U) ≤ (el:ℝ)/(2^P.g*xh)*(1 - 1/2^30)*(xh/2^P.U) := by
          refine mul_le_mul_of_nonneg_left (by gcongr) (mul_nonneg (by positivity) (by norm_num))
      _ = _ := by field_simp
  have c2 : W*(1 + 1/2^11) ≤ k (x/2^P.U)/(x/2^P.U)*(1 - 1/2^15)*D := by
    have a : W ≤ (D:ℝ)*((el:ℝ)/(2^P.g*xh))*(1024/1025) := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < xh*2^P.g*1025 by positivity)
      calc _ ≤ _ := hW
        _ = _ := by field_simp
    have p0 : (0:ℝ) ≤ (D:ℝ)*((el:ℝ)/(2^P.g*xh)) := by positivity
    calc W*(1 + 1/2^11) ≤ (D:ℝ)*((el:ℝ)/(2^P.g*xh))*(1024/1025)*(1 + 1/2^11) := by gcongr
      _ = (D:ℝ)*((el:ℝ)/(2^P.g*xh))*(1024/1025*(1 + 1/2^11)) := by ring
      _ ≤ (D:ℝ)*((el:ℝ)/(2^P.g*xh))*((1 - 1/2^30)*(1 - 1/2^15)) := mul_le_mul_of_nonneg_left (by norm_num) p0
      _ = (el:ℝ)/(2^P.g*xh)*(1 - 1/2^30)*((1 - 1/2^15)*D) := by ring
      _ ≤ k (x/2^P.U)/(x/2^P.U)*((1 - 1/2^15)*D) :=
          mul_le_mul_of_nonneg_right c1 (mul_nonneg (by norm_num) D0)
      _ = _ := by ring
  have c3 : W*(1 + 1/2^11)/2^P.U ≤ k (x/2^P.U)/(x/2^P.U)*(1 - 1/2^15)*(D/2^P.U) := by
    rw [← mul_div_assoc]; gcongr
  have s0 : 0 ≤ k (x/2^P.U)/(x/2^P.U) := div_nonneg (by linarith) y0.le
  constructor
  · intro h
    have := C.left (x := x/2^P.U) (y := n/2^P.U) (by positivity) (by gcongr; linarith)
    have d : (D:ℝ)/2^P.U ≤ x/2^P.U - n/2^P.U := by rw [← sub_div]; gcongr; linarith
    have e : k (x/2^P.U)/(x/2^P.U)*(1 - 1/2^15)*(D/2^P.U) ≤ k (x/2^P.U)/(x/2^P.U)*(x/2^P.U - n/2^P.U) := by
      calc _ = k (x/2^P.U)/(x/2^P.U)*((1 - 1/2^15)*(D/2^P.U)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by have : (0:ℝ) ≤ D/2^P.U := by positivity
                                               linarith) s0
    linarith
  · intro h
    have := C.right (x := x/2^P.U) (y := n/2^P.U) (δ := D/2^P.U) y0 x2 kx (by positivity)
      (by rw [div_right_comm]; gcongr; rw [le_div_iff₀ (by positivity)]; linarith)
      (by rw [← add_div]; gcongr)
    linarith

theorem theta_spec (P : Par) (M η xh : ℕ) {el : ℕ} (e0 : 0 < el) :
    ((P.T*(M+1)*2^P.U/2^(52+P.g) + 2*η + 2 : ℕ) : ℝ)*(xh*2^P.g*1025) ≤ (P.theta M η xh el : ℕ)*(el*1024) := by
  have f := floor_gt ((P.T*(M+1)*2^P.U/2^(52+P.g) + 2*η + 2)*xh*2^P.g*1025) (b := el*1024) (by omega)
  have e1 : (0:ℝ) < ((el*1024 : ℕ) : ℝ) := by exact_mod_cast (show 0 < el*1024 by omega)
  rw [div_lt_iff₀ e1] at f
  unfold Par.theta
  generalize P.T*(M+1)*2^P.U/2^(52+P.g) + 2*η + 2 = w at *
  generalize w*xh*2^P.g*1025/(el*1024) = v at *
  push_cast at f ⊢
  linarith

theorem zeta_spec (P : Par) (η xh : ℕ) {el : ℕ} (e0 : 0 < el) :
    ((2*η + 2 : ℕ) : ℝ)*(xh*2^P.g*1025) ≤ (P.zeta η xh el : ℕ)*(el*1024) := by
  have f := floor_gt ((2*η + 2)*xh*2^P.g*1025) (b := el*1024) (by omega)
  have e1 : (0:ℝ) < ((el*1024 : ℕ) : ℝ) := by exact_mod_cast (show 0 < el*1024 by omega)
  rw [div_lt_iff₀ e1] at f
  unfold Par.zeta
  generalize 2*η + 2 = w at *
  generalize w*xh*2^P.g*1025/(el*1024) = v at *
  push_cast at f ⊢
  linarith

theorem zeta_le (P : Par) (M η xh el : ℕ) : P.zeta η xh el ≤ P.theta M η xh el := by
  unfold Par.zeta Par.theta
  refine Nat.add_le_add_right (Nat.div_le_div_right ?_) 1
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
  generalize P.T*(M+1)*2^P.U/2^(52+P.g) = v
  omega

/-- A word that is not close to `X(m)` has a value that is not close to `m`. -/
theorem away {own : Bool} {F k : ℝ → ℝ} (C : Curve F k) {P : Par} (T1 : P.T ≤ 2^24) {M : ℕ} {X E : List ℤ}
    {xl xh el κ η : ℕ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (A : At own F k P M X E xl xh el κ η t) (xl0 : 1 ≤ xl)
    (high : 10*xh ≤ 13*2^P.U) (el0 : 2^(P.U+P.g) ≤ 4*el) (D1 : 2^20*P.theta M η xh el ≤ xl) {n : ℕ} (n0 : 0 < n)
    (h : (P.theta M η xh el : ℝ) ≤ |ev X t - n|) :
    (P.T:ℝ)/2^52*F (n/2^P.U) < |F (n/2^P.U) - (M+t)/2^P.g| := by
  have H0 : (0:ℝ) < 2^P.g := by positivity
  have S0 : (0:ℝ) < 2^P.U := by positivity
  have e0 : 0 < el := by have : 0 < 2^(P.U+P.g) := by positivity
                         omega
  have j := jump C A xl0 high el0 (theta_spec P M η xh e0) D1 n0
  have near := abs_le.mp A.near
  have T1 : (P.T:ℝ) ≤ 2^24 := by exact_mod_cast T1
  have f := floor_gt (P.T*(M+1)*2^P.U) (b := 2^(52+P.g)) (by positivity)
  generalize P.T*(M+1)*2^P.U/2^(52+P.g) = v at *
  push_cast at f j
  rw [pow_add, show (P.T:ℝ)*(M+1)*2^P.U/(2^52*2^P.g) = P.T/2^52*((M+1)/2^P.g)*2^P.U by field_simp] at f
  have η0 := Nat.cast_nonneg (α := ℝ) η
  have ε0 : (0:ℝ) ≤ P.T/2^52 := by positivity
  have ε1 : (P.T:ℝ)/2^52 ≤ 1/2^28 := by rw [div_le_div_iff₀] <;> norm_num; linarith
  have m1 : (M+t)/2^P.g ≤ ((M:ℝ)+1)/2^P.g := by gcongr
  have m0 : 0 ≤ (M+t)/2^P.g := by positivity
  generalize (P.T:ℝ)/2^52 = ε at *
  generalize (M+t)/2^P.g = m at *
  generalize ((M:ℝ)+1)/2^P.g = m' at *
  generalize F (n/2^P.U) = y at *
  generalize F (ev X t/2^P.U) = y' at *
  have em : ε*m ≤ ε*m' := by gcongr
  have em0 : 0 ≤ ε*m' := mul_nonneg ε0 (m0.trans m1)
  -- the distance, in units of `2^-U`
  have w : ε*m' + 1/2^P.U + η/2^P.U ≤ ((v:ℝ) + 2*η + 2)*(1 + 1/2^11)/2^P.U := by
    rw [le_div_iff₀ S0, add_mul, add_mul, div_mul_cancel₀ _ S0.ne', div_mul_cancel₀ _ S0.ne']
    have := Nat.cast_nonneg (α := ℝ) v
    linarith
  have w' : ε*m'*(1 + 1/2^11) + η/2^P.U ≤ ((v:ℝ) + 2*η + 2)*(1 + 1/2^11)/2^P.U := by
    rw [le_div_iff₀ S0, add_mul, div_mul_cancel₀ _ S0.ne']
    have : ε*m'*(1 + 1/2^11)*2^P.U = ε*m'*2^P.U*(1 + 1/2^11) := by ring
    rw [this]
    have : ε*m'*2^P.U*(1 + 1/2^11) ≤ (v+1)*(1 + 1/2^11) := by gcongr
    linarith
  have u0 : (0:ℝ) < 1/2^P.U := by positivity
  rcases le_total (ev X t) n with s | s
  · have a := j.2 (by rw [abs_of_nonpos (by linarith)] at h; linarith)
    have b : y ≤ m - ε*m' - 1/2^P.U := by linarith [near.2]
    have c : ε*y ≤ ε*m := by gcongr; linarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have a := j.1 (by rw [abs_of_nonneg (by linarith)] at h; linarith)
    have b : m + ε*m' + 1/2^P.U ≤ y := by linarith [near.1]
    have b' : m + ε*m'*(1 + 1/2^11) ≤ y := by linarith [near.1]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    have c : ε*y = ε*m + ε*(y - m) := by ring
    have d : ε*(y - m) ≤ 1/2^28*(y - m) := by gcongr; linarith
    rw [c]
    linarith

/-- The midpoint above the word with the significand `s` and its neighbours. -/
theorem cuts {q s : ℕ} (q1 : q ≤ 148) (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    cut ((149-q)*2^23 + s) = (2*s+1)/2^(q+1) ∧ cut ((149-q)*2^23 + s - 1) ≤ (2*s+1)/2^(q+1) - 3/4/2^q ∧
    (2*s+1)/2^(q+1) + 3/4/2^q ≤ cut ((149-q)*2^23 + s + 1) := by
  obtain ⟨i, hi⟩ : ∃ i, i = (149-q)*2^23 + s := ⟨_, rfl⟩
  rw [← hi]
  have v : value F.n i = s*2^(149-q) := by
    rw [value_fields (by omega), show i/2^23 - 1 = 149-q by omega, show 2^23 + i%2^23 = s by omega]
  have sp : spacing F.n i = 2^(149-q) := by
    unfold spacing; rw [F_n, show i/2^23 - 1 = 149-q by omega]
  have up := step (show 0 < F.n by decide) i
  have up2 := step (show 0 < F.n by decide) (i+1)
  have dn := step (show 0 < F.n by decide) (i-1)
  rw [show i-1+1 = i by omega] at dn
  have m1 : spacing F.n i ≤ spacing F.n (i+1) := EFT.spacing_mono (by omega)
  have m2 : 2^(149-q) ≤ 2*spacing F.n (i-1) := by
    unfold spacing
    rw [F_n, Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have W : (2:ℝ)^150 = 2^(149-q)*2^(q+1) := by rw [← pow_add]; congr 1; omega
  have w0 : (0:ℝ) < 2^(149-q) := by positivity
  have three : (3:ℝ)/4/2^q = 3/2/2^(q+1) := by rw [pow_succ]; field_simp; norm_num
  have a : ((mid i : ℕ) : ℝ) = (2*s+1)*2^(149-q) := by
    have : mid i = 2*(s*2^(149-q)) + 2^(149-q) := by unfold mid; omega
    rw [this]; push_cast; ring
  have b : ((mid (i-1) : ℕ) : ℝ) ≤ (2*s+1-3/2)*2^(149-q) := by
    have : 2*mid (i-1) + 2^(149-q) ≤ 4*(s*2^(149-q)) := by unfold mid; rw [show i-1+1 = i by omega]; omega
    have : 2*((mid (i-1) : ℕ) : ℝ) + 2^(149-q) ≤ 4*(s*2^(149-q)) := by exact_mod_cast this
    linarith
  have c : (2*(s:ℝ)+1+3/2)*2^(149-q) ≤ ((mid (i+1) : ℕ) : ℝ) := by
    have : 2*(s*2^(149-q)) + 3*2^(149-q) ≤ mid (i+1) := by unfold mid; omega
    have : 2*((s:ℝ)*2^(149-q)) + 3*2^(149-q) ≤ ((mid (i+1) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  unfold cut
  rw [three, ← sub_div, ← add_div, W]
  refine ⟨?_, ?_, ?_⟩
  · rw [a]; field_simp
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (2*(s:ℝ)+1-3/2)*2^(149-q)*2^(q+1) := by gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = (2*(s:ℝ)+1+3/2)*2^(149-q)*2^(q+1) := by ring
      _ ≤ _ := by gcongr

/-- A word is a multiple of the spacing `2^b`, or it is small. -/
theorem word_grid (c b : ℕ) : 2^b ∣ value F.n c ∨ value F.n c < 2^(23+b) := by
  by_cases h : c < 2^23
  · exact .inr (by rw [value_low (by omega)]; exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [value_fields (by omega)]
    by_cases l : b ≤ c/2^23 - 1
    · exact .inl (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 l) _)
    · refine .inr ?_
      calc (2^23 + c%2^23)*2^(c/2^23 - 1) < 2^24*2^(c/2^23 - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = 2^(24 + (c/2^23 - 1)) := (Nat.pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 1600000 in
/-- **A cell of midpoints.** A word that is not listed for the midpoint `s` has a value that is not close to it, and a
listed word has the listed result. -/
theorem tile_word {own : Bool} {F k : ℝ → ℝ} (mode : Mode own F k) {P : Par} {list : List Hit} {skip : List ℕ}
    {M x e κ η : ℕ} {X E : List ℤ} {x1 e1 κ' η' a xl xh el : ℕ}
    (T : Tile P own list skip M x e κ η X E x1 e1 κ' η' a xl xh el) (st : Start own F P.U P.g M x e κ η)
    (T1 : P.T ≤ 2^24) (q5 : 5 ≤ P.g + P.r) (q35 : P.g + P.r ≤ 35) (s1 : 2^23 ≤ M*2^P.r) (s2 : (M+1)*2^P.r ≤ 2^24)
    {Q : Hit → Prop} (sk : ∀ s ∈ skip, ∃ c ∈ list, c.s = s ∧ Q c) {j : ℕ} (hj : j < 2^P.r) {w : W} (w0 : 0 < w.toNat)
    (w1 : w.toNat < 0x7f800000) :
    (∃ c ∈ list, c.x = w.toNat ∧ Nearest (F (real w)) (BitVec.ofNat 32 c.w)) ∨
    ((P.T:ℝ)/2^52*F (real w) < |F (real w) - (2*((M*2^P.r + j : ℕ) : ℝ)+1)/2^(P.g+P.r+1)| ∧
      (M*2^P.r + j ∈ skip → ∃ c, c.s = M*2^P.r + j ∧ Q c ∧ c.x ≠ w.toNat)) := by
  have N0 : (0:ℝ) < 2^P.r := by positivity
  have S0 : (0:ℝ) < 2^P.U := by positivity
  have jr : (j:ℝ) + 1 ≤ 2^P.r := by exact_mod_cast hj
  have j0 := Nat.cast_nonneg (α := ℝ) j
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (2*(j:ℝ)+1)/2^(P.r+1) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one (by positivity), pow_succ]; linarith
  have A := tile_at mode T st t0 t1
  have e0 : 0 < el := by
    have := T.el0
    have : 0 < 2^(P.U+P.g) := by positivity
    omega
  have C := mode.curve
  -- the midpoint
  have mm : (2*((M*2^P.r + j : ℕ) : ℝ)+1)/2^(P.g+P.r+1) = (M+t)/2^P.g := by
    rw [ht, show P.g+P.r+1 = P.g+(P.r+1) by omega, pow_add, pow_succ 2 P.r]; push_cast; field_simp; ring
  rw [mm]
  -- words in units of `2^-U`
  have U1 : (2:ℕ)^P.U = 2^(P.U-149)*2^149 := by rw [← Nat.pow_add]; congr 1; have := T.U1; omega
  have toR (c : ℕ) : (value EFT.Lane.F.n c : ℝ)/2^149 = ((value EFT.Lane.F.n c*2^(P.U-149) : ℕ) : ℝ)/2^P.U := by
    have : (2:ℝ)^P.U = 2^(P.U-149)*2^149 := by exact_mod_cast U1
    rw [this]; push_cast; field_simp
  have rw' : real w = ((value EFT.Lane.F.n w.toNat*2^(P.U-149) : ℕ) : ℝ)/2^P.U := by
    rw [← toR, ← real_word (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pos {c : ℕ} (h : 0 < c) : 0 < value EFT.Lane.F.n c*2^(P.U-149) := by
    have : value EFT.Lane.F.n 0 < value EFT.Lane.F.n c := value_strict h
    exact Nat.mul_pos (by omega) (by positivity)
  have aU : P.U ≤ a+149 := by rcases T.space with h | h <;> omega
  have grid (c : ℕ) : 2^a ∣ value EFT.Lane.F.n c*2^(P.U-149) ∨
      (value EFT.Lane.F.n c*2^(P.U-149) < 2^(a+23) ∧ 64*2^(a+23) ≤ 63*xl) := by
    rcases T.space with h | ⟨-, h⟩
    · exact .inl (by rw [show P.U-149 = a by omega]; exact Nat.dvd_mul_left _ _)
    · have split : 2^a = 2^(a+149-P.U)*2^(P.U-149) := by
        rw [← Nat.pow_add]; congr 1; have := T.U1; omega
      rcases word_grid c (a+149-P.U) with d | l
      · exact .inl (by rw [split]; exact Nat.mul_dvd_mul_right d _)
      · refine .inr ⟨?_, h⟩
        calc _ < 2^(23+(a+149-P.U))*2^(P.U-149) := Nat.mul_lt_mul_of_pos_right l (by positivity)
          _ = _ := by have := T.U1; rw [← Nat.pow_add, show 23 + (a+149-P.U) + (P.U-149) = a+23 by omega]
  have line (m : ℤ) : ((Poly.eval (lineFrom (P.r+1) P.K X) m : ℤ) : ℝ) = 2^((P.r+1)*P.K)*ev X (m/2^(P.r+1)) := by
    rw [← ev_int, ev_line _ _ _ _ T.len]
  have tj : (((2*(j:ℤ)+1 : ℤ)) : ℝ)/2^(P.r+1) = t := by rw [ht]; push_cast; rfl
  have xl0 : (1:ℝ) ≤ xl := by exact_mod_cast T.xl0
  have θ2 : 2^20*(P.theta M η' xh el : ℝ) ≤ xl := by exact_mod_cast T.θ2
  have θ1 : 4*(P.theta M η' xh el : ℝ) ≤ 2^a := by exact_mod_cast T.θ1
  -- a small word is far below `X`
  have small {c : ℕ} (h : value EFT.Lane.F.n c*2^(P.U-149) < 2^(a+23) ∧ 64*2^(a+23) ≤ 63*xl) :
      ((value EFT.Lane.F.n c*2^(P.U-149) : ℕ) : ℝ) < 63/64*xl := by
    have h1 : ((value EFT.Lane.F.n c*2^(P.U-149) : ℕ) : ℝ) < 2^(a+23) := by exact_mod_cast h.1
    have h2 : 64*(2:ℝ)^(a+23) ≤ 63*xl := by exact_mod_cast h.2
    linarith
  have done (h : (P.theta M η' xh el : ℝ) ≤ |ev X t - ((value EFT.Lane.F.n w.toNat*2^(P.U-149) : ℕ) : ℝ)|) :
      (P.T:ℝ)/2^52*F (real w) < |F (real w) - (M+t)/2^P.g| := by
    rw [rw']
    exact away C T1 t0 t1 A T.xl0 T.high T.el0 T.θ2 (pos w0) h
  have low (h : value EFT.Lane.F.n w.toNat*2^(P.U-149) < 2^(a+23) ∧ 64*2^(a+23) ≤ 63*xl) :
      (P.theta M η' xh el : ℝ) ≤ |ev X t - ((value EFT.Lane.F.n w.toNat*2^(P.U-149) : ℕ) : ℝ)| := by
    have := small h
    refine le_trans ?_ (le_abs_self _)
    linarith [A.lo]
  by_cases hs : M*2^P.r + j ∈ skip
  · obtain ⟨c, hc, cs, hQ⟩ := sk _ hs
    have ok := T.hit c hc (by omega) (by omega)
    rw [cs, show 2*(((M*2^P.r + j : ℕ) : ℤ) - ((M*2^P.r : ℕ) : ℤ)) + 1 = 2*(j:ℤ)+1 by push_cast; ring] at ok
    have hv := line (2*(j:ℤ)+1)
    rw [tj] at hv
    cases dead : Nat.beq c.x 0 with
    | true =>
      rw [dead, Bool.cond_true] at ok
      refine .inr ⟨done ?_, fun _ => ⟨c, cs, hQ, by have := Nat.beq_eq.mp dead; omega⟩⟩
      simp only [deadOk, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq] at ok
      obtain ⟨odd, big, tight⟩ := ok
      generalize Poly.eval (lineFrom (P.r+1) P.K X) (2*(j:ℤ)+1) = V at *
      have u0 : (0:ℝ) < 2^((P.r+1)*P.K) := by positivity
      have big : (2:ℝ)^(a+24) + 2^a ≤ ev X t := by
        have : (((2^((P.r+1)*P.K)*(2^(a+24) + 2^a) : ℕ) : ℤ) : ℝ) ≤ V := by exact_mod_cast big
        rw [hv] at this
        push_cast at this
        exact le_of_mul_le_mul_left this u0
      have tight : |ev X t - c.w*2^a| * 2 ≤ 2^a := by
        have : (((V - ((2^((P.r+1)*P.K)*(c.w*2^a) : ℕ) : ℤ)).natAbs*2 : ℕ) : ℝ) ≤ ((2^((P.r+1)*P.K)*2^a : ℕ) : ℝ) := by
          exact_mod_cast tight
        rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] at this
        push_cast at this
        rw [hv, ← mul_sub, abs_mul, abs_of_pos u0] at this
        refine le_of_mul_le_mul_left ?_ u0
        linarith
      have a0 : (0:ℝ) < 2^a := by positivity
      rcases word_grid w.toNat (a+1+149-P.U) with d | l
      · have d : 2^(a+1) ∣ value EFT.Lane.F.n w.toNat*2^(P.U-149) := by
          have split : 2^(a+1) = 2^(a+1+149-P.U)*2^(P.U-149) := by
            rw [← Nat.pow_add]; congr 1; have := T.U1; omega
          rw [split]; exact Nat.mul_dvd_mul_right d _
        obtain ⟨b, hb⟩ := d
        rw [hb]
        have far : (2:ℝ)^a ≤ |(c.w:ℝ)*2^a - ((2^(a+1)*b : ℕ) : ℝ)| := by
          have e : (c.w:ℝ)*2^a - ((2^(a+1)*b : ℕ) : ℝ) = (((c.w:ℤ) - 2*b : ℤ) : ℝ)*2^a := by
            rw [pow_succ]; push_cast; ring
          have one : (1:ℤ) ≤ |(c.w:ℤ) - 2*b| := Int.one_le_abs (by omega)
          have one : (1:ℝ) ≤ |(((c.w:ℤ) - 2*b : ℤ) : ℝ)| := by exact_mod_cast one
          rw [e, abs_mul, abs_of_pos a0]
          exact le_mul_of_one_le_left a0.le one
        have tri := abs_sub_le ((c.w:ℝ)*2^a) (ev X t) ((2^(a+1)*b : ℕ) : ℝ)
        rw [abs_sub_comm ((c.w:ℝ)*2^a) (ev X t)] at tri
        linarith
      · have lt : ((value EFT.Lane.F.n w.toNat*2^(P.U-149) : ℕ) : ℝ) < 2^(a+24) := by
          have : value EFT.Lane.F.n w.toNat*2^(P.U-149) < 2^(a+24) := by
            calc _ < 2^(23+(a+1+149-P.U))*2^(P.U-149) := Nat.mul_lt_mul_of_pos_right l (by positivity)
              _ = _ := by have := T.U1; rw [← Nat.pow_add, show 23 + (a+1+149-P.U) + (P.U-149) = a+24 by omega]
          exact_mod_cast this
        refine le_trans ?_ (le_abs_self _)
        linarith
    | false =>
    rw [dead, Bool.cond_false] at ok
    simp only [Par.hitOk, AsIf.Sweep.forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq,
      Nat.beq_eq] at ok
    obtain ⟨c0, c1, near, tight, side⟩ := ok
    generalize Poly.eval (lineFrom (P.r+1) P.K X) (2*(j:ℤ)+1) = V at *
    have u0 : (0:ℝ) < 2^((P.r+1)*P.K) := by positivity
    obtain ⟨n, hn⟩ : ∃ n, n = value EFT.Lane.F.n c.x*2^(P.U-149) := ⟨_, rfl⟩
    have npos : 0 < n := by rw [hn]; exact pos c0
    have gn := grid c.x
    rw [← hn] at near tight side gn
    have cast : (((V - ((2^((P.r+1)*P.K)*n : ℕ) : ℤ)).natAbs : ℕ) : ℝ) = 2^((P.r+1)*P.K)*|ev X t - n| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast
      rw [hv, ← mul_sub, abs_mul, abs_of_pos u0]
    have near : (|ev X t - n| + P.zeta η' xh el)*2^(P.g+P.r+1) ≤ xl := by
      have : ((((V - ((2^((P.r+1)*P.K)*n : ℕ) : ℤ)).natAbs + 2^((P.r+1)*P.K)*P.zeta η' xh el)*2^(P.g+P.r+1) : ℕ) : ℝ) ≤
          ((2^((P.r+1)*P.K)*xl : ℕ) : ℝ) := by exact_mod_cast near
      rw [Nat.cast_mul, Nat.cast_add, cast] at this
      push_cast at this
      refine le_of_mul_le_mul_left ?_ u0
      linarith
    have tight : (|ev X t - n| + P.zeta η' xh el)*2 ≤ 2^a := by
      have : ((((V - ((2^((P.r+1)*P.K)*n : ℕ) : ℤ)).natAbs + 2^((P.r+1)*P.K)*P.zeta η' xh el)*2 : ℕ) : ℝ) ≤
          ((2^((P.r+1)*P.K)*2^a : ℕ) : ℝ) := by exact_mod_cast tight
      rw [Nat.cast_mul, Nat.cast_add, cast] at this
      push_cast at this
      refine le_of_mul_le_mul_left ?_ u0
      linarith
    have ζ0 := Nat.cast_nonneg (α := ℝ) (P.zeta η' xh el)
    have Q64 : (64:ℝ) ≤ 2^(P.g+P.r+1) := by
      calc (64:ℝ) = 2^6 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have close : |ev X t - n| ≤ 1/64*xl := by
      have := abs_nonneg (ev X t - n)
      nlinarith
    by_cases same : c.x = w.toNat
    · refine .inl ⟨c, hc, same, ?_⟩
      -- the result
      have fw : real w = n/2^P.U := by rw [rw', hn, same]
      rw [fw]
      have cu := cuts (q := P.g+P.r) (s := M*2^P.r+j) (by omega) (by omega) (by
        have : (M+1)*2^P.r = M*2^P.r + 2^P.r := by ring
        omega)
      rw [mm] at cu
      have lo := A.lo
      have x0 : 0 < ev X t := by linarith
      have n0 : (0:ℝ) < n := by exact_mod_cast npos
      have q0 : (0:ℝ) < 2^(P.g+P.r) := by positivity
      have η1 : (η':ℝ)/2^P.U ≤ 1/32/2^(P.g+P.r) := by
        have a : (η':ℝ)*2^40 ≤ 2^P.U := by exact_mod_cast T.η1
        have b : (2:ℝ)^(P.g+P.r) ≤ 2^35 := pow_le_pow_right₀ (by norm_num) q35
        calc (η':ℝ)/2^P.U ≤ 1/2^40 := by rw [div_le_div_iff₀ S0 (by positivity)]; linarith
          _ = 1/32/2^35 := by norm_num
          _ ≤ _ := by gcongr
      have nr := abs_le.mp A.near
      have dist : |ev X t - n| ≤ xl/2^(P.g+P.r+1) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 ≤ (P.zeta η' xh el : ℝ)*2^(P.g+P.r+1) := by positivity
        linarith
      have bound : |F (n/2^P.U) - F (ev X t/2^P.U)| ≤ 32/63/2^(P.g+P.r) := by
        have goal {x y : ℝ} (x0 : 0 < x) (hx : 63/64*xl ≤ x) (hy : |y - x| ≤ xl/2^(P.g+P.r+1)) (h : x ≤ y) :
            (y/2^P.U - x/2^P.U)/(x/2^P.U) ≤ 32/63/2^(P.g+P.r) := by
          rw [abs_of_nonneg (by linarith)] at hy
          rw [← sub_div, div_div_div_cancel_right₀ S0.ne', div_le_iff₀ x0]
          calc y - x ≤ xl/2^(P.g+P.r+1) := hy
            _ = 32/63/2^(P.g+P.r)*(63/64*xl) := by rw [pow_succ]; field_simp; norm_num
            _ ≤ _ := by gcongr
        have cl := abs_le.mp close
        rcases le_total (ev X t) n with h | h
        · have := C.gentle (x := ev X t/2^P.U) (y := n/2^P.U) (by positivity) (by gcongr)
          have m := C.mono (x := ev X t/2^P.U) (y := n/2^P.U) (by positivity) (by gcongr)
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          exact this.trans (goal x0 (by linarith) (by rwa [abs_sub_comm]) h)
        · have := C.gentle (x := n/2^P.U) (y := ev X t/2^P.U) (by positivity) (by gcongr)
          have m := C.mono (x := n/2^P.U) (y := ev X t/2^P.U) (by positivity) (by gcongr)
          rw [abs_of_nonneg (by linarith)]
          exact this.trans (goal n0 (by linarith) dist h)
      have bd := abs_le.mp bound
      have third : (32:ℝ)/63/2^(P.g+P.r) + 1/32/2^(P.g+P.r) < 3/4/2^(P.g+P.r) := by
        rw [← add_div]; gcongr; norm_num
      have jm := jump C A T.xl0 T.high T.el0 (zeta_spec P η' xh e0)
        (le_trans (Nat.mul_le_mul_left _ (zeta_le P M η' xh el)) T.θ2) npos
      have pw : (η':ℝ)/2^P.U < ((2*η'+2 : ℕ) : ℝ)*(1 + 1/2^11)/2^P.U := by
        have := Nat.cast_nonneg (α := ℝ) η'
        gcongr; push_cast; linarith
      have lowdef : P.low c.s = (149-(P.g+P.r))*2^23 + (M*2^P.r+j) := by rw [Par.low, cs]
      have s2' : M*2^P.r + j < 2^24 := by
        have : (M+1)*2^P.r = M*2^P.r + 2^P.r := by ring
        omega
      rcases side with ⟨h, hw⟩ | ⟨h, hw⟩
      · have h : (n:ℝ) + P.zeta η' xh el ≤ ev X t := by
          have : (((2^((P.r+1)*P.K)*n : ℕ) : ℤ) : ℝ) + ((2^((P.r+1)*P.K)*P.zeta η' xh el : ℕ) : ℤ) < V := by exact_mod_cast h
          rw [hv] at this
          push_cast at this
          refine le_of_mul_le_mul_left ?_ u0
          linarith
        have := jm.1 h
        have tw : (BitVec.ofNat 32 c.w).toNat = (149-(P.g+P.r))*2^23 + (M*2^P.r+j) + 1 := by
          rw [BitVec.toNat_ofNat, hw, lowdef]; exact Nat.mod_eq_of_lt (by omega)
        refine nearest_between (by omega) (by omega) ?_ ?_ <;> rw [tw]
        · rw [Nat.add_sub_cancel, cu.1]; linarith [nr.1]
        · refine lt_of_lt_of_le ?_ cu.2.2; linarith [nr.2, bd.2]
      · have h : ev X t + P.zeta η' xh el ≤ n := by
          have : (V:ℝ) + ((2^((P.r+1)*P.K)*P.zeta η' xh el : ℕ) : ℤ) < ((2^((P.r+1)*P.K)*n : ℕ) : ℤ) := by exact_mod_cast h
          rw [hv] at this
          push_cast at this
          refine le_of_mul_le_mul_left ?_ u0
          linarith
        have := jm.2 h
        have tw : (BitVec.ofNat 32 c.w).toNat = (149-(P.g+P.r))*2^23 + (M*2^P.r+j) := by
          rw [BitVec.toNat_ofNat, hw, lowdef]; exact Nat.mod_eq_of_lt (by omega)
        refine nearest_between (by omega) (by omega) ?_ ?_ <;> rw [tw]
        · refine lt_of_le_of_lt cu.2.1 ?_; linarith [nr.1, bd.1]
        · rw [cu.1]; linarith [nr.2]
    · refine .inr ⟨done ?_, fun _ => ⟨c, cs, hQ, same⟩⟩
      rcases grid w.toNat with d | d
      · -- another multiple of the spacing
        have dn : 2^a ∣ n := by
          rcases gn with g | g
          · exact g
          · have := small (c := c.x) (by rw [← hn]; exact g)
            rw [← hn] at this
            have := (abs_le.mp close).2
            linarith [A.lo]
        have ne : n ≠ value EFT.Lane.F.n w.toNat*2^(P.U-149) := by
          intro eq
          rw [hn] at eq
          have eq := Nat.eq_of_mul_eq_mul_right (by positivity) eq
          rcases Nat.lt_trichotomy c.x w.toNat with l | l | l
          · have := value_strict l; omega
          · exact same l
          · have := value_strict l; omega
        obtain ⟨b, hb⟩ := dn
        obtain ⟨b', hb'⟩ := d
        have far : (2:ℝ)^a ≤ |(n:ℝ) - ((value EFT.Lane.F.n w.toNat*2^(P.U-149) : ℕ) : ℝ)| := by
          rw [hb'] at ne ⊢
          rw [hb] at ne ⊢
          have bb : b ≠ b' := by rintro rfl; exact ne rfl
          push_cast
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
          refine le_mul_of_one_le_right (by positivity) ?_
          have : (1:ℤ) ≤ |(b:ℤ) - b'| := Int.one_le_abs (by omega)
          exact_mod_cast this
        have tri := abs_sub_le (n:ℝ) (ev X t) ((value EFT.Lane.F.n w.toNat*2^(P.U-149) : ℕ) : ℝ)
        rw [abs_sub_comm (n:ℝ) (ev X t)] at tri
        linarith
      · exact low d
  · refine .inr ⟨done ?_, fun h => absurd h hs⟩
    rcases grid w.toNat with d | d
    · obtain ⟨z, hz⟩ := d
      have h := T.far j hj hs z
      have hv := line (2*(j:ℤ)+1)
      rw [tj] at hv
      generalize Poly.eval (lineFrom (P.r+1) P.K X) (2*(j:ℤ)+1) = V at *
      have u0 : (0:ℝ) < 2^((P.r+1)*P.K) := by positivity
      have h : ((2^((P.r+1)*P.K)*P.theta M η' xh el : ℕ) : ℝ) ≤ (((V - (z:ℤ)*2^((P.r+1)*P.K + a)).natAbs : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      push_cast at h
      rw [hv, pow_add, show 2^((P.r+1)*P.K)*ev X t - (z:ℝ)*(2^((P.r+1)*P.K)*2^a) = 2^((P.r+1)*P.K)*(ev X t - 2^a*z) by ring,
        abs_mul, abs_of_pos u0] at h
      rw [hz]; push_cast
      exact le_of_mul_le_mul_left h u0
    · exact low d

end AsIfReal.E1
