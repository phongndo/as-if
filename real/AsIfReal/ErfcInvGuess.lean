import AsIfReal.Erfcf
import AsIfReal.ErfInvTools
import AsIfReal.StirlingModel
import AsIf.MathCore.ErfInvCells9

/-!
The polynomials for the first value of the inverse error functions are close to the inverses, on the cells that
`AsIf.MathCore.ErfInvStart` checks.
-/

namespace AsIfReal
open Real Set
namespace ErfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Mills AsIf.ErfInv
open AsIf.Stirling (Model)
open Erf (erfc_pos hasDerivAt_erfc mills mills_pos mills_anti hasDerivAt_mills erfc_mills ratio_cell line_value kappa_near factor_pos factor_le tailAt gaussAt_near)
open AsIf.Erf (kappa)
open AsIf.Poly (eval)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

variable {v : ℝ}

/-! ### Models -/

theorem ev_same (l : List ℤ) (x : ℝ) : Erf.ev l x = Stirling.ev l x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Erf.ev, Stirling.ev, ih]

theorem const_m (n : ℤ) {d : ℕ} (hd : 0 < d) : Stirling.Near 64 (constM n d) v (n/d) := Stirling.const_near hd

/-- `p := p*u + c` for the integers of a list, in units of `2^-149`. -/
noncomputable def foldR (u : ℝ) : List ℤ → ℝ → ℝ
  | [], p => p
  | c::l, p => foldR u l (p*u + c/2^149)
/-- The derivative, from the value `p` and the derivative `q`. -/
noncomputable def foldD (u : ℝ) : List ℤ → ℝ → ℝ → ℝ
  | [], _, q => q
  | c::l, p, q => foldD u l (p*u + c/2^149) (q*u + p)

theorem foldR_deriv (l : List ℤ) {f : ℝ → ℝ} {q u : ℝ} (h : HasDerivAt f q u) :
    HasDerivAt (fun t => foldR t l (f t)) (foldD u l (f u) q) u := by
  induction l generalizing f q with
  | nil => exact h
  | cons c l ih =>
    refine ih (f := fun t => f t*t + c/2^149) (q := q*u + f u) ?_
    have := (h.mul (hasDerivAt_id u)).add_const ((c:ℝ)/2^149)
    simpa using this

theorem hornerD_near (hv : |v| ≤ 1) {w : Model} {u : ℝ} (hw : Stirling.Near 64 w v u) (l : List ℤ) {p q : Model} {x y : ℝ}
    (hp : Stirling.Near 64 p v x) (hq : Stirling.Near 64 q v y) :
    Stirling.Near 64 (hornerD w l p q).1 v (foldR u l x) ∧ Stirling.Near 64 (hornerD w l p q).2 v (foldD u l x y) := by
  induction l generalizing p q x y with
  | nil => exact ⟨hp, hq⟩
  | cons c l ih =>
    refine ih ?_ ((hq.mul (K := 7) hv hw).add hp)
    have := (const_m (v := v) c (d := 2^149) (by positivity)).add (hp.mul (K := 7) hv hw)
    rwa [Nat.cast_pow, Nat.cast_ofNat, add_comm] at this

theorem lineM_near (hv : |v| ≤ 1) {d : ℕ} (hd : 0 < d) {w : Model} {u : ℝ} (hw : Stirling.Near 64 w v u) (l : List ℤ) :
    Stirling.Near 64 (lineM d w l) v (Stirling.ev l u/d) := by
  induction l with
  | nil => simp [lineM, Stirling.Near, Stirling.ev]
  | cons c l ih =>
    have := (const_m (v := v) c hd).add (ih.mul (K := 7) hv hw)
    rwa [show (c:ℝ)/d + Stirling.ev l u/d*u = Stirling.ev (c::l) u/d by rw [Stirling.ev]; ring] at this

theorem line_exact {a b : ℤ} {y : ℝ} (h : y*2^64 = a + v*b) : Stirling.Near 64 ⟨[a, b], 0⟩ v y := by
  unfold Stirling.Near
  simp only [Stirling.ev]
  rw [h]; simp

theorem near_zero : Stirling.Near 64 ⟨[], 0⟩ v 0 := by simp [Stirling.Near, Stirling.ev]

theorem near_hi (hv : |v| ≤ 1) {a : Model} {y : ℝ} (h : Stirling.Near 64 a v y) : |y| *2^64 ≤ a.hi := by
  unfold Stirling.Near at h
  have b := Stirling.ev_abs hv a.c
  have := abs_add_le (y*2^64 - Stirling.ev a.c v) (Stirling.ev a.c v)
  rw [sub_add_cancel, abs_mul, abs_of_pos (show (0:ℝ) < 2^64 by positivity)] at this
  unfold Stirling.Model.hi; push_cast; linarith

/-! ### The two polynomials of the tail -/

/-- A constant of the code that is a multiple of `2^-64`. -/
theorem real_exact {a : W} (h : val a = 2^85*(val a/2^85)) : real a*2^64 = ((val a/2^85 : ℤ) : ℝ) := by
  unfold real
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  have : (val a : ℝ) = 2^85*((val a/2^85 : ℤ) : ℝ) := by exact_mod_cast h
  rw [this, show (2:ℝ)^149 = 2^85*2^64 by rw [← pow_add]]; ring

noncomputable def nearP (s : ℝ) : ℝ := foldR (s - real 0x400570a4#32) (nearT.map val) (((-val 0x3862fe33#32 : ℤ) : ℝ)/2^149)
noncomputable def nearP' (s : ℝ) : ℝ := foldD (s - real 0x400570a4#32) (nearT.map val) (((-val 0x3862fe33#32 : ℤ) : ℝ)/2^149) 0
noncomputable def farP (s : ℝ) : ℝ := foldR (1/s - real 0x3e5eb852#32) (farT.map val) ((val 0x43084d13#32 : ℝ)/2^149)*s
noncomputable def farP' (s : ℝ) : ℝ := foldR (1/s - real 0x3e5eb852#32) (farT.map val) ((val 0x43084d13#32 : ℝ)/2^149) +
  (-1)*(foldD (1/s - real 0x3e5eb852#32) (farT.map val) ((val 0x43084d13#32 : ℝ)/2^149) 0*(1/s))

theorem root_near (i : ℕ) : Stirling.Near 64 (rootM i) v (i/32+v/64) := by
  refine line_exact ?_
  push_cast; ring

theorem nearM_near (hv : |v| ≤ 1) (i : ℕ) :
    Stirling.Near 64 (nearM i).1 v (nearP (i/32+v/64)) ∧ Stirling.Near 64 (nearM i).2 v (nearP' (i/32+v/64)) := by
  have w : Stirling.Near 64 ⟨[((i*2^59 : ℕ) : ℤ)-val 0x400570a4#32/2^85, 2^58], 0⟩ v (i/32+v/64-real 0x400570a4#32) := by
    refine line_exact ?_
    rw [sub_mul, real_exact (by decide +kernel), Int.cast_sub]
    push_cast; ring
  have k := const_m (v := v) (-val 0x3862fe33#32) (d := 2^149) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at k
  exact hornerD_near hv w _ k near_zero

theorem farM_near (hv : |v| ≤ 1) {i : ℕ} (hi : 1 ≤ i) :
    Stirling.Near 64 (farM i).1 v (farP (i/32+v/64)) ∧ Stirling.Near 64 (farM i).2 v (farP' (i/32+v/64)) := by
  have r := (Stirling.recip_near (P := 64) (K := 7) (N := 64) (A := 2*i) (H := 1) (by omega) (by rw [abs_one]; omega) hv).1
  have i0 : (1:ℝ) ≤ i := by exact_mod_cast hi
  have pos : 0 < (i:ℝ)/32+v/64 := by have := (abs_le.mp hv).1; linarith
  have e : (64:ℕ)/(((2*i : ℕ):ℝ)+((1:ℤ):ℝ)*v) = 1/((i:ℝ)/32+v/64) := by
    have : ((2*i : ℕ):ℝ)+((1:ℤ):ℝ)*v = 64*((i:ℝ)/32+v/64) := by push_cast; ring
    rw [this]; push_cast; field_simp
  rw [e] at r
  have c : Stirling.Near 64 ⟨[-(val 0x3e5eb852#32/2^85)], 0⟩ v (-real 0x3e5eb852#32) := by
    unfold Stirling.Near
    rw [neg_mul, real_exact (by decide +kernel)]
    simp [Stirling.ev]
  have u := r.add c
  rw [← sub_eq_add_neg] at u
  have k := const_m (v := v) (val 0x43084d13#32) (d := 2^149) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at k
  obtain ⟨a, b⟩ := hornerD_near hv u (farT.map val) k near_zero
  have d := a.axpy (-1) (b.mul (K := 7) hv r)
  rw [Int.cast_neg, Int.cast_one] at d
  exact ⟨a.mul (K := 7) hv (root_near i), d⟩

theorem nearP_deriv (s : ℝ) : HasDerivAt nearP (nearP' s) s := by
  have h := foldR_deriv (nearT.map val) (hasDerivAt_const (s - real 0x400570a4#32) (((-val 0x3862fe33#32 : ℤ) : ℝ)/2^149))
  have := h.comp s ((hasDerivAt_id s).sub_const (real 0x400570a4#32))
  rw [mul_one] at this
  exact this

theorem farP_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt farP (farP' s) s := by
  have h := foldR_deriv (farT.map val) (hasDerivAt_const (1/s - real 0x3e5eb852#32) ((val 0x43084d13#32 : ℝ)/2^149))
  have i : HasDerivAt (fun t : ℝ => 1/t - real 0x3e5eb852#32) (-(1/s^2)) s := by
    have := (hasDerivAt_inv hs.ne').sub_const (real 0x3e5eb852#32)
    simpa only [one_div] using this
  refine ((h.comp s i).mul (hasDerivAt_id s)).congr_deriv ?_
  unfold farP'
  simp only [Function.comp, id]
  field_simp
  ring

/-! ### The equation on a cell -/

theorem hasDerivAt_logErfc (y : ℝ) : HasDerivAt (fun y => log (erfc y)) (-(1/mills 2 y)) y := by
  refine ((hasDerivAt_erfc y).log (erfc_pos y).ne').congr_deriv ?_
  have m := mills_pos (c := 2) (by norm_num) y
  have k := factor_pos
  rw [erfc_mills, show -(2*y^2)/2 = -y^2 by ring]
  have := exp_pos (-y^2)
  field_simp

theorem mills_step {a b : ℝ} (a0 : 0 ≤ a) (h : a ≤ b) : mills 2 b ≤ mills 2 a ∧ mills 2 a ≤ mills 2 b + (b-a) := by
  refine ⟨mills_anti (c := 2) (by norm_num) (show a ∈ Ici 0 from a0) (show b ∈ Ici 0 from a0.trans h) h, ?_⟩
  have d (t : ℝ) : HasDerivAt (fun t => mills 2 t + t) (2*t*mills 2 t) t := by
    refine ((hasDerivAt_mills (c := 2) (by norm_num) t).add (hasDerivAt_id t)).congr_deriv ?_
    push_cast; ring
  have m : MonotoneOn (fun t => mills 2 t + t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(d t).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt ht)) (mills_pos (by norm_num) t).le
  have := m (show a ∈ Ici 0 from a0) (show b ∈ Ici 0 from a0.trans h) h
  dsimp only at this
  linarith

theorem mills_shift {y ω η : ℝ} (hω : |ω| ≤ η) (hy : η ≤ y) : |mills 2 (y+ω) - mills 2 y| ≤ η := by
  have o := abs_le.mp hω
  rcases le_total 0 ω with c | c
  · obtain ⟨a, b⟩ := mills_step (a := y) (b := y+ω) (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨a, b⟩ := mills_step (a := y+ω) (b := y) (by linarith) (by linarith)
    rw [abs_le]; constructor <;> linarith

/-- How far `log (erfc (f x + ω)) + x^2` moves. -/
theorem drift {f f' : ℝ → ℝ} {c x r B ω : ℝ} (d : ∀ t, |t-c| ≤ r → HasDerivAt f (f' t) t)
    (hB : ∀ t, |t-c| ≤ r → |2*t - f' t/mills 2 (f t+ω)| ≤ B) (r0 : 0 ≤ r) (hx : |x-c| ≤ r) :
    |(log (erfc (f x+ω)) + x^2) - (log (erfc (f c+ω)) + c^2)| ≤ B* |x-c| := by
  refine (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => log (erfc (f t+ω)) + t^2)
    (f' := fun t => 2*t - f' t/mills 2 (f t+ω)) (fun t ht => ?_) (fun t ht => ?_) (Metric.mem_closedBall_self r0) ?_
  · have ht : |t-c| ≤ r := by rwa [Metric.mem_closedBall, Real.dist_eq] at ht
    have a := (hasDerivAt_logErfc (f t+ω)).comp t ((d t ht).add_const ω)
    refine ((a.add (hasDerivAt_pow 2 t)).congr_deriv ?_).hasDerivWithinAt
    push_cast; ring
  · rw [Metric.mem_closedBall, Real.dist_eq] at ht
    exact hB t ht
  · rwa [Metric.mem_closedBall, Real.dist_eq]

theorem slope_near {t t1 y y' ω η R m B : ℝ} (hω : |ω| ≤ η) (hy : η ≤ y) (t0 : 0 ≤ t) (ht : t ≤ t1) (hR : |2*(t*mills 2 y) - y'| ≤ R)
    (hm : m ≤ mills 2 y) (mη : η < m) (h : R + 2*t1*η ≤ B*(m-η)) : |2*t - y'/mills 2 (y+ω)| ≤ B := by
  have s := mills_shift hω hy
  have η0 := (abs_nonneg ω).trans hω
  have M : m - η ≤ mills 2 (y+ω) := by have := (abs_le.mp s).1; linarith
  generalize mills 2 (y+ω) = N at *
  generalize mills 2 y = N0 at *
  have N1 : 0 < N := by linarith
  have B0 : 0 ≤ B := by
    by_contra c
    have : 0 ≤ R := (abs_nonneg _).trans hR
    have := mul_neg_of_neg_of_pos (not_le.mp c) (show 0 < m-η by linarith)
    nlinarith [mul_nonneg (t0.trans ht) η0]
  rw [show 2*t - y'/N = ((2*(t*N0) - y') + 2*t*(N-N0))/N by field_simp; ring, abs_div, abs_of_pos N1, div_le_iff₀ N1]
  have a := abs_add_le (2*(t*N0) - y') (2*t*(N-N0))
  have b : |2*t*(N-N0)| ≤ 2*t1*η := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) s (abs_nonneg _) (by linarith)
  have c := mul_le_mul_of_nonneg_left M B0
  linarith

/-- The value of `log (erfc y) + s^2` from integers. -/
theorem anchor {A P T : ℝ} {Z X S E μ : ℝ} {i : ℕ} (P0 : 0 < P) (T0 : 0 < T) (X0 : 0 < X) (hi : i ≤ 416) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1/2^10) (Z0 : 0 < Z)
    (hX : |A/P*X - 1| ≤ i/2^93) (hZ : |Z - S/T| ≤ E/T) :
    ((S+E)*P ≤ A*T*(1-μ-1/2^60) → log Z + log X ≤ -μ) ∧ (A*T ≤ (S-E)*P*(1-μ-1/2^60) → μ ≤ log Z + log X) := by
  have i1 : (i:ℝ)/2^93 ≤ 1/2^84 := by
    have : (i:ℝ) ≤ 512 := by exact_mod_cast hi.trans (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hX := abs_le.mp (hX.trans i1)
  have hZ := abs_le.mp hZ
  rw [← log_mul Z0.ne' X0.ne']
  have ZX : 0 < Z*X := by positivity
  constructor
  · intro h
    have h : (S+E)/T ≤ A/P*(1-μ-1/2^60) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ T0 P0]; linarith
    have z : Z ≤ A/P*(1-μ-1/2^60) := by have := add_div S E T; linarith
    have : Z*X ≤ (1+1/2^84)*(1-μ-1/2^60) := by
      calc Z*X ≤ A/P*(1-μ-1/2^60)*X := by gcongr
        _ = A/P*X*(1-μ-1/2^60) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          norm_num at μ1 ⊢; linarith
    have l := log_le_sub_one_of_pos ZX
    linarith
  · intro h
    have h : A/P ≤ (S-E)/T*(1-μ-1/2^60) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ P0 T0]; linarith
    have u0 : 0 ≤ 1-μ-1/2^60 := by norm_num at μ1 ⊢; linarith
    have z : A/P ≤ Z*(1-μ-1/2^60) := h.trans (mul_le_mul_of_nonneg_right (by have := sub_div S E T; linarith) u0)
    have z : 1 - 1/2^84 ≤ Z*X*(1-μ-1/2^60) := by
      calc 1 - 1/2^84 ≤ A/P*X := by linarith
        _ ≤ Z*(1-μ-1/2^60)*X := by gcongr
        _ = _ := by ring
    have big : 1/2 ≤ Z*X := by
      by_contra c
      have := mul_le_mul (not_le.mp c).le (show 1-μ-1/2^60 ≤ 1 by norm_num; linarith) u0 (by norm_num)
      linarith
    have one : 1 ≤ Z*X*(1-μ) := by
      have : Z*X*(1-μ-1/2^60) = Z*X*(1-μ) - Z*X/2^60 := by ring
      linarith
    have m0 : 0 < 1-μ := by norm_num at μ1 ⊢; linarith
    have l := log_nonneg one
    rw [log_mul ZX.ne' m0.ne'] at l
    have := log_le_sub_one_of_pos m0
    linarith

/-- The value of the tail polynomial at a multiple of `2^-64` near `j/32`. -/
theorem center_value {j : ℕ} (h3 : j ≤ 332) {m1 : ℤ} (p : 0 ≤ m1) (lo : ((j:ℤ)-1)*2^59 ≤ m1) (hi : m1 ≤ ((j:ℤ)+1)*2^59) :
    |erfc (m1/2^64) - (eval (tailLine 2 kappa j 64) (m1-j*2^59) : ℝ)/2^(tailScale 64+(gaussAt 2 j).2)| ≤
      (((2^(tailScale 64-77) : ℕ) : ℤ) : ℝ)/2^(tailScale 64+(gaussAt 2 j).2) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le p
  have := line_value (c := 2) (.inr rfl) (i := j) (g := 64) (m := n) kappa_near factor_pos.le (factor_le.trans (by norm_num)) h3 (by norm_num)
    (by rw [show 64-5 = 59 from rfl]; zify; linarith) (by rw [show 64-5 = 59 from rfl]; zify; linarith)
  rw [Erfcf.tail_eq, show 64-5 = 59 from rfl] at this
  push_cast at this ⊢
  exact this

/-- The models of `f` and `f'` at one point of the cell give the ratio there. -/
theorem fit_ratio {i j ρ : ℕ} {ml : ℤ} {Y D : Model} {y y' v : ℝ} (hv : |v| ≤ 1) (yN : Stirling.Near 64 Y v y) (dN : Stirling.Near 64 D v y')
    (hj : spot Y = j) (h1 : (spotM Y).hi ≤ 2^64)
    (h2 : AsIf.Erf.total (resid 2 (j:ℤ) 5 4 0 0 (-2^(115+4)) (ratioCell 2 j 4)) ≤ 2^28) (h3 : j ≤ 332) (hml : (millsM Y).lo - 1 = ml)
    (hρ : (residM i Y D).hi = ρ) (i1 : (1:ℝ) ≤ i) (i2 : (i:ℝ) ≤ 416) :
    (ml:ℝ)/2^64 ≤ mills 2 y ∧ |2*((i/32+v/64)*mills 2 y) - y'| ≤ (ρ+1)/2^64 := by
  have T : (0:ℝ) < 2^64 := by positivity
  have hv0 := abs_le.mp hv
  have w : Stirling.Near 64 (spotM Y) v (16*y - j/2) := by
    have a : Stirling.Near 64 ⟨[-((spot Y*2^63 : ℕ) : ℤ)], 0⟩ v (-((j:ℝ)/2)) := by
      unfold Stirling.Near
      rw [hj]
      simp only [Stirling.ev]
      push_cast
      rw [show -((j:ℝ)/2)*2^64 - (-(j*9223372036854775808) + v*0) = 0 by ring]; simp
    have := a.axpy 16 yN
    rwa [show -((j:ℝ)/2) + ((16:ℤ):ℝ)*y = 16*y - j/2 by push_cast; ring] at this
  have w1 : |16*y - (j:ℝ)/2| ≤ 1 := by
    have a := near_hi hv w
    have b : ((spotM Y).hi:ℝ) ≤ 2^64 := by exact_mod_cast h1
    have := a.trans b
    exact le_of_mul_le_mul_right (by linarith) T
  have m := lineM_near hv (d := 2^110) (by positivity) w (ratioCell 2 j 4)
  have rc := ratio_cell (c := 2) (.inr rfl) (i := j) (r := 4) h3 (by norm_num) (by exact_mod_cast h2) w1
  rw [ev_same, show (j:ℝ)/32+(16*y - j/2)/2^4 = y by ring] at rc
  have m : Stirling.Near 64 (millsM Y) v (Stirling.ev (ratioCell 2 j 4) (16*y - j/2)/2^110) := by
    unfold millsM; rw [hj]; exact_mod_cast m
  have l := m.lower hv
  have r := dN.axpy (-2) ((root_near i).mul (K := 7) hv m)
  have r := near_hi hv r
  change _ ≤ (((residM i Y D).hi : ℕ) : ℝ) at r
  rw [hρ] at r
  generalize Stirling.ev (ratioCell 2 j 4) (16*y - j/2)/2^110 = N at *
  have t0 : 0 ≤ (i:ℝ)/32+v/64 := by linarith [hv0.1]
  have t1 : (i:ℝ)/32+v/64 ≤ 16 := by linarith [hv0.2]
  generalize (i:ℝ)/32+v/64 = t at *
  have rc := abs_le.mp rc
  have ml' : (ml:ℝ) = (millsM Y).lo - 1 := by rw [← hml]; push_cast; ring
  constructor
  · rw [div_le_iff₀ T, ml']; linarith
  · rw [le_div_iff₀ T]
    have e : 2*(t*mills 2 y) - y' = -(y' + ((-2:ℤ):ℝ)*(t*N)) + 2*t*(mills 2 y - N) := by push_cast; ring
    have a := abs_add_le (-(y' + ((-2:ℤ):ℝ)*(t*N))) (2*t*(mills 2 y - N))
    rw [abs_neg] at a
    have b : |2*t*(mills 2 y - N)| ≤ 32*(1/2^82) := by
      rw [abs_mul]
      refine mul_le_mul ?_ (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
      rw [abs_of_nonneg (by linarith)]; linarith
    rw [e]
    have := mul_le_mul_of_nonneg_right (a.trans (add_le_add_right b _)) T.le
    rw [add_mul] at this
    linarith
/-- The square of the point against the square of the value. -/
theorem square_low {i rel : ℕ} {L : ℤ} {x F : ℝ} (sq2 : (((2*i+1)^2*2^116*40 : ℕ) : ℤ) ≤ (48+rel)*L^2) (lo0 : 0 ≤ L) (low : (L:ℝ) ≤ F*2^64)
    (hx : |x - i/32| ≤ 1/64) (i1 : (1:ℝ) ≤ i) : x^2 ≤ (48+rel)/40*F^2 := by
  have a : ((2*(i:ℝ)+1)^2*2^116*40) ≤ (48+rel)*(L:ℝ)^2 := by exact_mod_cast sq2
  have b : (L:ℝ)^2 ≤ (F*2^64)^2 := pow_le_pow_left₀ (by exact_mod_cast lo0) low 2
  have c := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 48+rel by positivity)
  have hx := abs_le.mp hx
  have e : x^2 ≤ ((2*(i:ℝ)+1)/64)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine e.trans ?_
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem fit_sound {i rel : ℕ} {Y D : Model} (h : fitOk i rel Y D = true) {f f' : ℝ → ℝ}
    (hY : ∀ v : ℝ, |v| ≤ 1 → Stirling.Near 64 Y v (f (i/32+v/64))) (hD : ∀ v : ℝ, |v| ≤ 1 → Stirling.Near 64 D v (f' (i/32+v/64)))
    (d : ∀ t : ℝ, |t - i/32| ≤ 1/64 → HasDerivAt f (f' t) t) {x G : ℝ} (hx : |x - i/32| ≤ 1/64) (hG : erfc G = exp (-x^2)) :
    0 < f x ∧ |f x - G| ≤ rel/2^28*f x ∧ x^2 ≤ (48+rel)/40*f x^2 := by
  obtain ⟨μ, H, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, sq2, h13, h14, h15, h16, h17, h18⟩ := fitOk_spec h
  generalize hj : spot Y = j at *
  generalize hml : (millsM Y).lo - 1 = ml at *
  generalize hρ : (residM i Y D).hi = ρ at *
  -- The models at a point of the cell.
  have par {t : ℝ} (ht : |t - i/32| ≤ 1/64) : ∃ v : ℝ, |v| ≤ 1 ∧ t = i/32+v/64 := by
    refine ⟨(t-i/32)*64, ?_, by ring⟩
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 64 by norm_num)]; linarith
  have i1 : (1:ℝ) ≤ i := by exact_mod_cast h5
  have i2 : (i:ℝ) ≤ 416 := by exact_mod_cast h4
  have T : (0:ℝ) < 2^64 := by positivity
  have low {t : ℝ} (ht : |t - i/32| ≤ 1/64) : (Y.lo:ℝ) ≤ f t*2^64 := by
    obtain ⟨v, hv, rfl⟩ := par ht
    exact (hY v hv).lower hv
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = H/2^64 := ⟨_, rfl⟩
  have H0 : (0:ℝ) ≤ H := by exact_mod_cast h7
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have above {t : ℝ} (ht : |t - i/32| ≤ 1/64) : η < f t := by
    have : (H:ℝ) < Y.lo := by exact_mod_cast h12
    rw [hη, div_lt_iff₀ T]; linarith [low ht]
  have ratio {t : ℝ} (ht : |t - i/32| ≤ 1/64) : (ml:ℝ)/2^64 ≤ mills 2 (f t) ∧ |2*(t*mills 2 (f t)) - f' t| ≤ (ρ+1)/2^64 := by
    obtain ⟨v, hv, rfl⟩ := par ht
    exact fit_ratio hv (hY v hv) (hD v hv) hj h1 h2 h3 hml hρ i1 i2
  -- The distance of the derivative from zero.
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = μ/2^60 := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have m1 : m ≤ 1/2^10 := by
    have : (μ:ℝ) ≤ 2^50 := by exact_mod_cast h10
    rw [hm, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have key : ((ρ:ℝ)+1)/2^64 + 2*((2*i+1)/64)*η ≤ (64*m)*(ml/2^64-η) := by
    have : (((ρ:ℝ)+1)*32 + (2*i+1)*H)*2^60 ≤ μ*(2048*(ml-H)) := by exact_mod_cast h9
    rw [hη, hm, show ((ρ:ℝ)+1)/2^64 + 2*((2*i+1)/64)*(H/2^64) = (((ρ:ℝ)+1)*32 + (2*i+1)*H)*2^60/(32*2^64*2^60) by field_simp; ring,
      show (64*((μ:ℝ)/2^60))*(ml/2^64-H/2^64) = μ*(2048*(ml-H))/(32*2^64*2^60) by field_simp; ring]
    gcongr
  have move {ω : ℝ} (hω : |ω| ≤ η) : |(log (erfc (f x+ω)) + x^2) - (log (erfc (f (i/32)+ω)) + ((i:ℝ)/32)^2)| ≤ m := by
    have hdr := drift (ω := ω) (B := 64*m) d (fun t ht => ?_) (by norm_num) hx
    · refine hdr.trans ?_
      calc 64*m* |x-i/32| ≤ 64*m*(1/64) := by gcongr
        _ = m := by ring
    · have ht0 := abs_le.mp ht
      obtain ⟨a, b⟩ := ratio ht
      exact slope_near (t1 := (2*i+1)/64) hω (above ht).le (by linarith) (by linarith) b a
        (by rw [hη]; have : (H:ℝ) < ml := by exact_mod_cast h8
            gcongr) key
  -- The center.
  have c1 : |((i:ℝ)/32) - i/32| ≤ 1/64 := by simp
  have y0 := hY 0 (by simp)
  unfold Stirling.Near at y0
  rw [← ev_same, Erf.ev_head, zero_mul, add_zero, zero_div, add_zero] at y0
  have y0 := abs_le.mp y0
  generalize hc : Y.c.headD 0 = c0 at *
  have at0 := fun m1 => center_value (m1 := m1) h3
  have gn := gaussAt_near (c := 2) (.inr rfl) i h4
  have sq : ((2:ℕ):ℝ)*((i:ℝ)/32)^2/2 = ((i:ℝ)/32)^2 := by push_cast; ring
  rw [sq] at gn
  generalize tailScale 64 = S at *
  have P0 : (0:ℝ) < 2^(110+(gaussAt 2 i).2) := by positivity
  have T0 : (0:ℝ) < 2^(S+(gaussAt 2 j).2) := by positivity
  have lo0 : (0:ℤ) ≤ Y.lo := h7.trans h12.le
  have eY : (0:ℤ) ≤ Y.e := Int.natCast_nonneg _
  have e0 : Y.lo ≤ c0 - Y.e := by
    unfold Stirling.Model.lo; rw [hc]; clear * -; push_cast; omega
  have q : 1-(m:ℝ)-1/2^60 = (2^60-μ-1)/2^60 := by rw [hm]; field_simp
  have up : log (erfc (f x+η)) + x^2 ≤ 0 := by
    have a := (abs_le.mp (move (ω := η) (by rw [abs_of_nonneg η0]))).2
    have z := at0 (c0-Y.e+H) (by linarith) h13 h14
    have k := (anchor P0 T0 (exp_pos _) h4 m0 m1 (erfc_pos _) gn z).1 (by
      rw [q, mul_div_assoc', le_div_iff₀ (by positivity)]
      have t := (Int.cast_le (R := ℝ)).mpr h17
      push_cast at t ⊢
      rw [show (2:ℝ)^60 = 1152921504606846976 by norm_num]
      exact t)
    rw [log_exp] at k
    have b : erfc (f (i/32)+η) ≤ erfc (((c0-Y.e+H : ℤ):ℝ)/2^64) := by
      refine erfc_strictAnti.antitone ?_
      rw [div_le_iff₀ T, add_mul, hη, div_mul_cancel₀ _ T.ne']; push_cast; linarith
    have := log_le_log (erfc_pos _) b
    linarith
  have dn : 0 ≤ log (erfc (f x+-η)) + x^2 := by
    have a := (abs_le.mp (move (ω := -η) (by rw [abs_neg, abs_of_nonneg η0]))).1
    have z := at0 (c0+Y.e-H) (by linarith) h15 h16
    have k := (anchor P0 T0 (exp_pos _) h4 m0 m1 (erfc_pos _) gn z).2 (by
      rw [q, mul_div_assoc', le_div_iff₀ (by positivity)]
      have t := (Int.cast_le (R := ℝ)).mpr h18
      push_cast at t ⊢
      rw [show (2:ℝ)^60 = 1152921504606846976 by norm_num]
      exact t)
    rw [log_exp] at k
    have b : erfc (((c0+Y.e-H : ℤ):ℝ)/2^64) ≤ erfc (f (i/32)+-η) := by
      refine erfc_strictAnti.antitone ?_
      rw [le_div_iff₀ T, add_mul, neg_mul, hη, div_mul_cancel₀ _ T.ne']; push_cast; linarith
    have := log_le_log (erfc_pos _) b
    linarith
  have G1 : G ≤ f x+η := by
    refine erfc_strictAnti.le_iff_ge.mp ?_
    rw [hG, ← exp_log (erfc_pos (f x+η))]
    exact exp_le_exp.mpr (by linarith)
  have G2 : f x+-η ≤ G := by
    refine erfc_strictAnti.le_iff_ge.mp ?_
    rw [hG, ← exp_log (erfc_pos (f x+-η))]
    exact exp_le_exp.mpr (by linarith)
  refine ⟨lt_of_le_of_lt η0 (above hx), ?_⟩
  have e : η ≤ rel/2^28*f x := by
    have : (H:ℝ)*2^28 ≤ rel*Y.lo := by exact_mod_cast h11
    have := this.trans (mul_le_mul_of_nonneg_left (low hx) (by positivity))
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ T (by positivity)]
    linarith
  refine ⟨by rw [abs_le]; constructor <;> linarith, ?_⟩
  exact square_low sq2 lo0 (low hx) hx i1

/-- The cell of a number. -/
theorem cell_of {x : ℝ} (x0 : 0 ≤ x) {a b : ℕ} (lo : (a:ℝ) ≤ 32*x+1/2) (hi : 32*x+1/2 < b) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧ |x - i/32| ≤ 1/64 := by
  have p : 0 ≤ 32*x+1/2 := by linarith
  refine ⟨⌊32*x+1/2⌋₊, Nat.le_floor lo, (Nat.floor_lt p).mpr hi, ?_⟩
  have u := Nat.floor_le p
  have l := Nat.lt_floor_add_one (32*x+1/2)
  rw [abs_le]; constructor <;> linarith

/-- **The first polynomial of the tail.** -/
theorem nearP_fit {x G : ℝ} (lo : 73/64 ≤ x) (hi : x ≤ 3) (hG : erfc G = exp (-x^2)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 48 ∧ (113/64 < x → r = 16) ∧ 0 < nearP x ∧ |nearP x - G| ≤ r/2^28*nearP x ∧ x^2 ≤ (48+r)/40*nearP x^2 := by
  obtain ⟨i, i1, i2, h⟩ := cell_of (x := x) (a := 37) (b := 97) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have ok := near_ok i1 i2
  unfold nearOk at ok
  rw [nearMF_eq] at ok
  have s := fit_sound ok (fun v hv => (nearM_near hv i).1) (fun v hv => (nearM_near hv i).2) (fun t _ => nearP_deriv t) h hG
  refine ⟨relOf i, by positivity, ?_, fun c => ?_, s⟩
  · unfold relOf; cases Nat.ble i 56 <;> norm_num
  · have : 56 < i := by
      have a := (abs_le.mp h).2
      have : (56:ℝ) < i := by linarith
      exact_mod_cast this
    unfold relOf
    rw [Bool.eq_false_iff.mpr (fun e => by have := Nat.ble_eq.mp e; omega : Nat.ble i 56 ≠ true)]; norm_num

/-- **The second polynomial of the tail.** -/
theorem farP_fit {x G : ℝ} (lo : 3 ≤ x) (hi : x ≤ 163/16) (hG : erfc G = exp (-x^2)) :
    0 < farP x ∧ |farP x - G| ≤ 16/2^28*farP x ∧ x^2 ≤ (48+16)/40*farP x^2 := by
  obtain ⟨i, i1, i2, h⟩ := cell_of (x := x) (a := 96) (b := 327) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have ok := far_ok i1 i2
  unfold farOk at ok
  rw [farMF_eq] at ok
  have i0 : (96:ℝ) ≤ i := by exact_mod_cast i1
  exact_mod_cast fit_sound ok (fun v hv => (farM_near hv (by omega)).1) (fun v hv => (farM_near hv (by omega)).2)
    (fun t ht => farP_deriv (by have := (abs_le.mp ht).1; linarith)) h hG

/-! ### The center -/

noncomputable def midPoly (z : ℝ) : ℝ := foldR (z - 9/32) (midT.map val) ((val 0x3f3e1c68#32 : ℝ)/2^149)

theorem midP_near (hv : |v| ≤ 1) (i : ℕ) : Stirling.Near 64 (midP i) v (midPoly ((2*i+1+v)/128)) := by
  have w : Stirling.Near 64 ⟨[(((2*i+1)*2^57 : ℕ) : ℤ)-9*2^59, 2^57], 0⟩ v ((2*i+1+v)/128 - 9/32) := by
    refine line_exact ?_
    push_cast; ring
  have k := const_m (v := v) (val 0x3f3e1c68#32) (d := 2^149) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at k
  exact (hornerD_near hv w _ k near_zero).1

/-- **The polynomial of the center**, compared through `erf`. -/
theorem midPoly_fit {x : ℝ} (x0 : 0 < x) (hi : x^2 ≤ 9/16) :
    1/2 ≤ midPoly (x^2) ∧ midPoly (x^2) ≤ 2 ∧ |erf (x*midPoly (x^2)) - x| ≤ x/2^23 := by
  obtain ⟨i, v, i1, hv, e⟩ : ∃ i : ℕ, ∃ v : ℝ, i < 36 ∧ |v| ≤ 1 ∧ x^2 = (2*i+1+v)/128 := by
    have p : 0 ≤ 64*x^2 := by positivity
    rcases lt_or_eq_of_le hi with c | c
    · refine ⟨⌊64*x^2⌋₊, 128*x^2-2*⌊64*x^2⌋₊-1, (Nat.floor_lt p).mpr (by push_cast; linarith), ?_, by ring⟩
      have u := Nat.floor_le p
      have l := Nat.lt_floor_add_one (64*x^2)
      rw [abs_le]; constructor <;> linarith
    · exact ⟨35, 1, by norm_num, by norm_num, by rw [c]; norm_num⟩
  obtain ⟨h3, h4, h1, h2⟩ := midOk_spec (mid_ok i1)
  have P := midP_near hv i
  rw [← e] at P
  have z : Stirling.Near 64 (squareM i) v (x^2) := by
    refine line_exact ?_
    rw [e]; push_cast; ring
  have w := (z.mul (K := 7) hv (P.mul (K := 7) hv P)).div hv (d := 16) (by norm_num)
  have w1 := (near_hi hv w).trans (show ((_ : ℕ) : ℝ) ≤ 2^64 by exact_mod_cast h1)
  have s := ((P.mul (K := 7) hv (lineM_near hv (d := 2^128) (by positivity) w AsIf.Erf.erfList)).div hv (d := 4) (by norm_num)).add
    (show Stirling.Near 64 ⟨[-2^64], 0⟩ v (-1) by simp [Stirling.Near, Stirling.ev]; norm_num)
  have r := (near_hi hv s).trans (show ((_ : ℕ) : ℝ) ≤ 2^40 by exact_mod_cast h2)
  have p1 := P.lower hv
  have p2 := P.upper hv
  have h3 : (2:ℝ)^63 ≤ (midP i).lo := by exact_mod_cast h3
  have h4 : ((midP i).hi:ℝ) ≤ 2^65 := by exact_mod_cast h4
  generalize midPoly (x^2) = p at *
  clear w s z P h1 h2
  generalize (midP i).lo = l1 at *
  generalize (midP i).hi = l2 at *
  have p1 : 1/2 ≤ p := by linarith
  have p2 : p ≤ 2 := by linarith
  have x1 : x ≤ 1 := by nlinarith
  have q : x*p ≤ 2*x := by nlinarith
  refine ⟨p1, p2, ?_⟩
  have t := Erf.erf_series (v := x*p/4) (by positivity) (by linarith)
  rw [ev_same, show (x*p/4)^2 = x^2*(p*p)/((16:ℕ):ℝ) by push_cast; ring, show 4*(x*p/4) = x*p by ring] at t
  generalize Stirling.ev AsIf.Erf.erfList (x^2*(p*p)/((16:ℕ):ℝ)) = E at *
  have a : |p*(E/((2^128:ℕ):ℝ))/((4:ℕ):ℝ) + -1| ≤ 1/2^24 := by
    rw [le_div_iff₀ (by positivity)]
    have : (2:ℝ)^64 = 2^24*2^40 := by norm_num
    rw [this, ← mul_assoc] at r
    exact le_of_mul_le_mul_right (by linarith) (show (0:ℝ) < 2^40 by positivity)
  have b : x*p/4*E/2^128 - x = x*(p*(E/((2^128:ℕ):ℝ))/((4:ℕ):ℝ) + -1) := by push_cast; ring
  have c := abs_add_le (erf (x*p) - x*p/4*E/2^128) (x*p/4*E/2^128 - x)
  rw [sub_add_sub_cancel, b, abs_mul x, abs_of_pos x0] at c
  have d := mul_le_mul_of_nonneg_left a x0.le
  linarith

end ErfInv
end AsIfReal
