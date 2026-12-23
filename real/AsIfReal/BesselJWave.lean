import AsIfReal.BesselJ
import AsIfReal.TrigPi
import AsIf.MathCore.BesselJWave

/-!
The amplitude and phase form of the Bessel functions from 8 to infinity, with the error `2^-80`. The
polynomials of `AsIf/MathCore/BesselJWave.lean` are an approximate solution of the differential equation;
`wave_near` carries the error from 8 to 16 and from 16 to infinity.
-/

namespace AsIfReal.BesselJ
open Real Set
open AsIf AsIf.Erf AsIf.BesselI AsIf.BesselJ AsIf.Poly AsIfReal.Erf
open AsIfReal.BesselI (ev_add ev_scale ev_times hasDerivAt_ev besList_near)
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Polynomials in `32/x-s` -/

noncomputable def amp (s : ℤ) (l : List ℤ) (x : ℝ) : ℝ := ev l (32/x-s)/2^100
noncomputable def amp1 (s : ℤ) (l : List ℤ) (x : ℝ) : ℝ := -(32/x^2*(ev (der l) (32/x-s)/2^100))
noncomputable def amp2 (s : ℤ) (l : List ℤ) (x : ℝ) : ℝ :=
  1024/x^4*(ev (der (der l)) (32/x-s)/2^100) + 64/x^3*(ev (der l) (32/x-s)/2^100)

theorem arg_deriv (s : ℤ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun x : ℝ => 32/x-s) (-(32/x^2)) x := by
  refine (((hasDerivAt_const x (32:ℝ)).div (hasDerivAt_id x) hx).sub_const (s:ℝ)).congr_deriv ?_
  simp only [id]; ring

theorem amp_deriv (s : ℤ) (l : List ℤ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (amp s l) (amp1 s l x) x := by
  refine (((hasDerivAt_ev l (32/x-s)).comp x (arg_deriv s hx)).div_const (2^100)).congr_deriv ?_
  unfold amp1; ring

theorem amp1_deriv (s : ℤ) (l : List ℤ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (amp1 s l) (amp2 s l x) x := by
  have h : HasDerivAt (fun x : ℝ => 32/x^2) (-(64/x^3)) x := by
    refine ((hasDerivAt_const x (32:ℝ)).div (hasDerivAt_pow 2 x) (by positivity)).congr_deriv ?_
    push_cast; field_simp; ring
  refine ((h.mul (((hasDerivAt_ev (der l) (32/x-s)).comp x (arg_deriv s hx)).div_const (2^100))).neg).congr_deriv ?_
  unfold amp2; simp only [Function.comp]; field_simp; ring

theorem amp_res (n : ℕ) (s g : ℤ) (p q : List ℤ) {x : ℝ} (hx : x ≠ 0) :
    amp2 s p x - 2*g*amp1 s q x + (1/4-(n:ℝ)^2)/x^2*amp s p x =
      ev (waveRes n s g p q) (32/x-s)/(4*2^100)/x^2 := by
  unfold waveRes amp amp1 amp2
  simp only [ev_add, ev_scale, ev_times]
  push_cast
  rw [show (s:ℝ)+(32/x-s) = 32/x by ring]
  generalize ev p (32/x-s) = a
  generalize ev (der p) (32/x-s) = b
  generalize ev (der (der p)) (32/x-s) = c
  generalize ev (der q) (32/x-s) = d
  field_simp; ring

theorem waveOk_sound {n : ℕ} {s : ℤ} {p q : List ℤ} (h : waveOk n s p q = true) {x : ℝ} (hx : x ≠ 0)
    (hv : |32/x-s| ≤ 1) :
    |amp2 s p x - 2*amp1 s q x + (1/4-(n:ℝ)^2)/x^2*amp s p x| +
      |amp2 s q x + 2*amp1 s p x + (1/4-(n:ℝ)^2)/x^2*amp s q x| ≤ (1/2^85)/x^2 := by
  simp only [waveOk, forceInts_eq, Bool.and_eq_true] at h
  have a := below_sound h.1 hv
  have b := below_sound h.2 hv
  have e1 := amp_res n s 1 p q hx
  have e2 := amp_res n s (-1) q p hx
  rw [show amp2 s p x - 2*amp1 s q x + (1/4-(n:ℝ)^2)/x^2*amp s p x =
    amp2 s p x - 2*((1:ℤ):ℝ)*amp1 s q x + (1/4-(n:ℝ)^2)/x^2*amp s p x by push_cast; ring, e1,
    show amp2 s q x + 2*amp1 s p x + (1/4-(n:ℝ)^2)/x^2*amp s q x =
    amp2 s q x - 2*((-1:ℤ):ℝ)*amp1 s p x + (1/4-(n:ℝ)^2)/x^2*amp s q x by push_cast; ring, e2]
  have x2 : 0 < x^2 := by positivity
  rw [abs_div, abs_div, abs_div, abs_div, abs_of_pos x2, abs_of_pos (show (0:ℝ) < 4*2^100 by positivity), ← add_div,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ x2.le
  simp only [ev] at a b
  push_cast at a b
  rw [div_le_iff₀ (by positivity)]
  refine (add_le_add a b).trans ?_
  norm_num

/-! ### From 8 to infinity -/

/-- The distance between `√(πx/2)*y` and the wave, with the derivatives. -/
noncomputable def gap (y y' : ℝ → ℝ) (s : ℤ) (p q : List ℤ) (φ x : ℝ) : ℝ :=
  √((lift y x - wave (amp s p) (amp s q) φ x)^2 +
    (lift' y y' x - wave (fun x => amp1 s p x - amp s q x) (fun x => amp s p x + amp1 s q x) φ x)^2)

theorem order_le {n : ℕ} (hn : n ≤ 1) : |1/4-(n:ℝ)^2| ≤ 3/4 := by interval_cases n <;> norm_num [abs_le]

theorem seg_near {n : ℕ} (hn : n ≤ 1) {y y' : ℝ → ℝ} (hy : Solves n y y') {s : ℤ} {p q : List ℤ}
    (ok : waveOk n s p q = true) {φ a b : ℝ} (ha : 8 ≤ a) (hv : ∀ x ∈ Icc a b, |32/x-s| ≤ 1) {x : ℝ} (hx : x ∈ Icc a b) :
    gap y y' s p q φ x ≤ 17/16*(gap y y' s p q φ a + 1/2^88) := by
  have pos : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (show (0:ℝ) < x by linarith [hx.1]).ne'
  have h := wave_near hy (order_le hn) (p := amp s p) (q := amp s q) (p1 := amp1 s p) (q1 := amp1 s q)
    (p2 := amp2 s p) (q2 := amp2 s q) (φ := φ) (a := a) (b := b) (ρ := 1/2^85) (by linarith) (by positivity)
    (fun x hx => amp_deriv s p (pos x hx)) (fun x hx => amp_deriv s q (pos x hx))
    (fun x hx => amp1_deriv s p (pos x hx)) (fun x hx => amp1_deriv s q (pos x hx))
    (fun x hx => waveOk_sound ok (pos x hx) (hv x hx)) hx
  have a0 : 0 < a := by linarith
  have x0 : 0 < x := lt_of_lt_of_le a0 hx.1
  have t1 : 1/a ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) ha
  have t2 : 0 < 1/x := by positivity
  have t3 : 1/x ≤ 1/a := one_div_le_one_div_of_le a0 hx.1
  have e : rexp (3/8*(1/a-1/x)) ≤ 17/16 := by
    have : 3/8*(1/a-1/x) ≤ 3/64 := by linarith
    refine (exp_le_exp.mpr this).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 3/64) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  refine h.trans (mul_le_mul e (add_le_add_right ?_ _) (by have := sqrt_nonneg ((lift y a - wave (amp s p) (amp s q) φ a)^2 +
    (lift' y y' a - wave (fun x => amp1 s p x - amp s q x) (fun x => amp s p x + amp1 s q x) φ a)^2); positivity) (by norm_num))
  calc 1/2^85*(1/a-1/x) ≤ 1/2^85*(1/8) := by gcongr; linarith
    _ = 1/2^88 := by norm_num

theorem wave_sub (p q p' q' : ℝ → ℝ) (φ x : ℝ) : |wave p q φ x - wave p' q' φ x| ≤ |p x - p' x| + |q x - q' x| := by
  rw [show wave p q φ x - wave p' q' φ x = (p x-p' x)*cos (x-φ) - (q x-q' x)*sin (x-φ) by unfold wave; ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem join_sound {a b : List ℤ} (h : joinOk a b = true) :
    |amp 3 a 16 - amp 1 b 16| ≤ 1/2^80 ∧ |amp1 3 a 16 - amp1 1 b 16| ≤ 1/2^80 := by
  simp only [joinOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have c (m : ℤ) (hm : m.natAbs ≤ 2^20) : |(m:ℝ)| ≤ 2^20 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hm
  have h1 := c _ h.1
  have h2 := c _ h.2
  push_cast [← ev_int] at h1 h2
  unfold amp amp1
  rw [show (32:ℝ)/16-(3:ℤ) = -1 by norm_num, show (32:ℝ)/16-(1:ℤ) = 1 by norm_num]
  constructor
  · rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 2^100 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [show -(32/16^2*(ev (der a) (-1)/2^100)) - -(32/16^2*(ev (der b) 1/2^100)) =
      -(ev (der a) (-1) - ev (der b) 1)/(8*2^100) by ring, abs_div, abs_neg,
      abs_of_pos (show (0:ℝ) < 8*2^100 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Order `n` from 8 on: `p` and `q` in the two segments. -/
noncomputable def amps (a b : List ℤ) (x : ℝ) : ℝ := if x ≤ 16 then amp 3 a x else amp 1 b x

theorem far_near {n : ℕ} (hn : n ≤ 1) {y y' : ℝ → ℝ} (hy : Solves n y y') {pA qA pB qB : List ℤ}
    (okA : waveOk n 3 pA qA = true) (okB : waveOk n 1 pB qB = true) (join : (joinOk pA pB && joinOk qA qB) = true)
    {φ : ℝ} (start : gap y y' 3 pA qA φ 8 ≤ 1/2^90) {x : ℝ} (hx : 8 ≤ x) :
    |lift y x - wave (amps pA pB) (amps qA qB) φ x| ≤ 1/2^77 := by
  have A : ∀ x ∈ Icc (8:ℝ) 16, gap y y' 3 pA qA φ x ≤ 1/2^86 := fun x hx => by
    have := seg_near hn hy okA (φ := φ) (a := 8) (b := 16) le_rfl (fun x hx => by
      have x0 : 0 < x := by linarith [hx.1]
      have h1 : 32/x ≤ 4 := by rw [div_le_iff₀ x0]; linarith [hx.1]
      have h2 : 2 ≤ 32/x := by rw [le_div_iff₀ x0]; linarith [hx.2]
      push_cast; rw [abs_le]; constructor <;> linarith) hx
    refine this.trans ?_
    have : 17/16*(gap y y' 3 pA qA φ 8 + 1/2^88) ≤ 17/16*(1/2^90 + 1/2^88) := by gcongr
    exact this.trans (by norm_num)
  have bound {s : ℤ} {p q : List ℤ} {x e : ℝ} (h : gap y y' s p q φ x ≤ e) :
      |lift y x - wave (amp s p) (amp s q) φ x| ≤ e := (BesselI.abs_le_pair _ _).1.trans h
  by_cases c : x ≤ 16
  · have := bound (A x ⟨hx, c⟩)
    simp only [wave, amps, c, ↓reduceIte] at this ⊢
    exact this.trans (by norm_num)
  · have c' := not_le.mp c
    simp only [Bool.and_eq_true] at join
    obtain ⟨jp, jp'⟩ := join_sound join.1
    obtain ⟨jq, jq'⟩ := join_sound join.2
    have at16 : gap y y' 1 pB qB φ 16 ≤ 1/2^86 + 1/2^79 + 1/2^78 := by
      have h := A 16 ⟨by norm_num, le_rfl⟩
      unfold gap at h ⊢
      have d1 := wave_sub (amp 3 pA) (amp 3 qA) (amp 1 pB) (amp 1 qB) φ 16
      have d2 := wave_sub (fun x => amp1 3 pA x - amp 3 qA x) (fun x => amp 3 pA x + amp1 3 qA x)
        (fun x => amp1 1 pB x - amp 1 qB x) (fun x => amp 1 pB x + amp1 1 qB x) φ 16
      generalize wave (amp 3 pA) (amp 3 qA) φ 16 = w1 at *
      generalize wave (amp 1 pB) (amp 1 qB) φ 16 = w2 at *
      generalize wave (fun x => amp1 3 pA x - amp 3 qA x) (fun x => amp 3 pA x + amp1 3 qA x) φ 16 = w3 at *
      generalize wave (fun x => amp1 1 pB x - amp 1 qB x) (fun x => amp 1 pB x + amp1 1 qB x) φ 16 = w4 at *
      have t := BesselI.sqrt_shift (lift y 16 - w1) (lift' y y' 16 - w3) (w1-w2) (w3-w4)
      rw [show lift y 16 - w1 + (w1-w2) = lift y 16 - w2 by ring, show lift' y y' 16 - w3 + (w3-w4) = lift' y y' 16 - w4 by ring] at t
      have e1 : |amp1 3 pA 16 - amp 3 qA 16 - (amp1 1 pB 16 - amp 1 qB 16)| ≤ 1/2^80 + 1/2^80 := by
        rw [show amp1 3 pA 16 - amp 3 qA 16 - (amp1 1 pB 16 - amp 1 qB 16) = (amp1 3 pA 16 - amp1 1 pB 16) -
          (amp 3 qA 16 - amp 1 qB 16) by ring]
        exact (abs_sub _ _).trans (add_le_add jp' jq)
      have e2 : |amp 3 pA 16 + amp1 3 qA 16 - (amp 1 pB 16 + amp1 1 qB 16)| ≤ 1/2^80 + 1/2^80 := by
        rw [show amp 3 pA 16 + amp1 3 qA 16 - (amp 1 pB 16 + amp1 1 qB 16) = (amp 3 pA 16 - amp 1 pB 16) +
          (amp1 3 qA 16 - amp1 1 qB 16) by ring]
        exact (abs_add_le _ _).trans (add_le_add jp jq')
      have : (1:ℝ)/2^79 = 1/2^80 + 1/2^80 := by norm_num
      have : (1:ℝ)/2^78 = 1/2^80 + 1/2^80 + (1/2^80 + 1/2^80) := by norm_num
      linarith
    have := seg_near hn hy okB (φ := φ) (a := 16) (b := x) (by norm_num) (fun x hx => by
      have x0 : 0 < x := by linarith [hx.1]
      have h1 : 32/x ≤ 2 := by rw [div_le_iff₀ x0]; linarith [hx.1]
      have h2 : 0 < 32/x := by positivity
      push_cast; rw [abs_le]; constructor <;> linarith) ⟨c'.le, le_rfl⟩
    have := bound this
    simp only [wave, amps, c, ↓reduceIte] at this ⊢
    refine this.trans ?_
    have : 17/16*(gap y y' 1 pB qB φ 16 + 1/2^88) ≤ 17/16*(1/2^86 + 1/2^79 + 1/2^78 + 1/2^88) := by gcongr
    exact this.trans (by norm_num)

/-! ### The start -/

/-- The phase is `x - π/4` or `x - 3π/4`. -/
noncomputable def phase (first : Bool) : ℝ := cond first (π/4) (3*π/4)

/-- `√2*(p*cos (x-φ) - q*sin (x-φ))`, from `c = cos x` and `s = sin x`. -/
def lin (first : Bool) (p q c s : ℝ) : ℝ := cond first ((p+q)*c + (p-q)*s) ((q-p)*c + (p+q)*s)

theorem wave_lin (first : Bool) (p q : ℝ → ℝ) (x : ℝ) :
    √2*wave p q (phase first) x = lin first (p x) (q x) (cos x) (sin x) := by
  have two : √2*√2 = 2 := mul_self_sqrt (by norm_num)
  cases first
  · have h : 3*π/4 = π - π/4 := by ring
    simp only [wave, phase, lin, Bool.cond_false, h, cos_sub, sin_sub, cos_pi, sin_pi, cos_pi_div_four, sin_pi_div_four]
    linear_combination ((q x - p x)*cos x + (p x + q x)*sin x)/2*two
  · simp only [wave, phase, lin, Bool.cond_true, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
    linear_combination ((p x + q x)*cos x + (p x - q x)*sin x)/2*two

theorem lift_root (y : ℝ → ℝ) (x : ℝ) : √2*lift y x = √(π*x)*y x := by
  unfold lift
  rw [← mul_assoc, ← mul_assoc, ← sqrt_mul (by norm_num), ← sqrt_mul (by positivity)]
  congr 2; ring

theorem lift'_root (y y' : ℝ → ℝ) (x : ℝ) : √2*lift' y y' x = √(π*x)*(y' x + y x/(2*x)) := by
  unfold lift'
  rw [← mul_assoc, ← mul_assoc, ← sqrt_mul (by norm_num), ← sqrt_mul (by positivity)]
  congr 2; ring

theorem rat_near {a b c : ℚ} (h : |a - b| ≤ c) : |(a:ℝ) - (b:ℝ)| ≤ (c:ℝ) := by exact_mod_cast h

theorem cos8_near : |cos 8 - cos8/2^110| ≤ 1/2^108 ∧ |sin 8 - sin8/2^110| ≤ 1/2^108 := by
  have n (b : Bool) := trig_near b (x := ((8:ℚ):ℝ)) (n := 80) (by norm_num [abs_of_pos])
  have small : |((8:ℚ):ℝ)|^80/((80:ℕ).factorial : ℝ)*2 ≤ 1/2^120 := by
    norm_num [Nat.factorial, abs_of_pos]
  have q : |∑ i ∈ Finset.range 80, coeff true i*8^i - (cos8:ℚ)/2^110| ≤ 1/2^109 ∧
      |∑ i ∈ Finset.range 80, coeff false i*8^i - (sin8:ℚ)/2^110| ≤ 1/2^109 := by decide +kernel
  have c := (n true).trans small
  have s := (n false).trans small
  rw [series_cast] at c s
  have q1 : |((∑ i ∈ Finset.range 80, coeff true i*8^i : ℚ) : ℝ) - cos8/2^110| ≤ 1/2^109 := by
    have := rat_near q.1
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] at this
    exact this
  have q2 : |((∑ i ∈ Finset.range 80, coeff false i*8^i : ℚ) : ℝ) - sin8/2^110| ≤ 1/2^109 := by
    have := rat_near q.2
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] at this
    exact this
  simp only [trig, ↓reduceIte, Bool.false_eq_true] at c s
  rw [show ((8:ℚ):ℝ) = 8 by norm_num] at c s
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add c q1).trans (by norm_num))
  · exact (abs_sub_le _ _ _).trans ((add_le_add s q2).trans (by norm_num))

theorem root8_near : |√(π*8) - root8/2^110| ≤ 1/2^104 := by
  have p := Trig.pi_near
  have q : |Trig.piT*8 - ((root8:ℚ)/2^110)^2| ≤ 1/2^105 ∧ 1 ≤ (root8:ℚ)/2^110 := by decide +kernel
  have q1 : |(Trig.piT:ℝ)*8 - ((root8:ℝ)/2^110)^2| ≤ 1/2^105 := by
    have := rat_near q.1
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] at this
    exact this
  have q2 : (1:ℝ) ≤ (root8:ℝ)/2^110 := by exact_mod_cast q.2
  generalize (root8:ℝ)/2^110 = r at *
  have S := sq_sqrt (show 0 ≤ π*8 by positivity)
  have S0 := sqrt_nonneg (π*8)
  generalize √(π*8) = s at *
  have h : |(s-r)*(s+r)| ≤ 1/2^104 := by
    rw [show (s-r)*(s+r) = (π-(Trig.piT:ℝ))*8 + ((Trig.piT:ℝ)*8-r^2) by linear_combination S]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num)]
    exact (add_le_add (mul_le_mul_of_nonneg_right p (by norm_num)) q1).trans (by norm_num)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ s+r by linarith)] at h
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans h

theorem cast_natAbs_le {m : ℤ} {b : ℕ} (h : m.natAbs ≤ b) : |(m:ℝ)| ≤ b := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h

/-- The form `lin` moves little with `c` and `s`. -/
theorem lin_near (first : Bool) {p q c s c' s' A e : ℝ} (hp : |p| ≤ A) (hq : |q| ≤ A) (hc : |c-c'| ≤ e) (hs : |s-s'| ≤ e) :
    |lin first p q c s - lin first p q c' s'| ≤ 4*A*e := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans hp
  have b1 : |p+q| ≤ 2*A := (abs_add_le _ _).trans (by linarith)
  have b2 : |p-q| ≤ 2*A := (abs_sub _ _).trans (by linarith)
  have b3 : |q-p| ≤ 2*A := (abs_sub _ _).trans (by linarith)
  cases first <;> simp only [lin, Bool.cond_true, Bool.cond_false]
  · rw [show (q-p)*c + (p+q)*s - ((q-p)*c' + (p+q)*s') = (q-p)*(c-c') + (p+q)*(s-s') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul b3 hc (abs_nonneg _) (by linarith)
    have := mul_le_mul b1 hs (abs_nonneg _) (by linarith)
    linarith
  · rw [show (p+q)*c + (p-q)*s - ((p+q)*c' + (p-q)*s') = (p+q)*(c-c') + (p-q)*(s-s') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul b1 hc (abs_nonneg _) (by linarith)
    have := mul_le_mul b2 hs (abs_nonneg _) (by linarith)
    linarith

theorem lin_scale (first : Bool) (a b c s : ℝ) :
    lin first (a/2^100) (b/2^100) (c/2^110) (s/2^110) = lin first a b c s/2^210 := by
  cases first <;> simp only [lin, Bool.cond_true, Bool.cond_false] <;> ring

theorem lin_double (first : Bool) (a b c s : ℝ) : lin first (a/16) (b/16) c s = lin first a b c s/16 := by
  cases first <;> simp only [lin, Bool.cond_true, Bool.cond_false] <;> ring

/-- One of the two equations at 8. -/
theorem start_part (first : Bool) {r y Y P Q : ℝ} (hr : |r - root8/2^110| ≤ 1/2^104) (r8 : |r| ≤ 8)
    (hy : |y-Y| ≤ 1/2^99) (hY : |Y| ≤ 2) (hP : |P| ≤ 4) (hQ : |Q| ≤ 4)
    (eq : |root8/2^110*Y - lin first P Q (cos8/2^110) (sin8/2^110)| ≤ 1/2^94) :
    |r*y - lin first P Q (cos 8) (sin 8)| ≤ 1/2^92 := by
  have l := lin_near first hP hQ cos8_near.1 cos8_near.2
  rw [abs_sub_comm] at l
  have h1 : |r*(y-Y)| ≤ 8*(1/2^99) := by rw [abs_mul]; exact mul_le_mul r8 hy (abs_nonneg _) (by norm_num)
  have h2 : |(r-root8/2^110)*Y| ≤ 1/2^104*2 := by rw [abs_mul]; exact mul_le_mul hr hY (abs_nonneg _) (by norm_num)
  rw [show r*y - lin first P Q (cos 8) (sin 8) = r*(y-Y) + (r-root8/2^110)*Y +
    (root8/2^110*Y - lin first P Q (cos8/2^110) (sin8/2^110)) +
    (lin first P Q (cos8/2^110) (sin8/2^110) - lin first P Q (cos 8) (sin 8)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h1 h2)) eq)) l).trans ?_)
  norm_num

theorem start_sound {first : Bool} {p q : List ℤ} {y y' : ℝ → ℝ} {Y Y' : ℤ} (ok : startOk first p q Y Y' = true)
    (hy : |y 8 - Y/2^110| ≤ 1/2^100) (hy' : |y' 8 - Y'/2^110| ≤ 1/2^100) :
    gap y y' 3 p q (phase first) 8 ≤ 1/2^90 := by
  simp only [startOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨b1, b2, b3, b4, b5, b6⟩, o1⟩, o2⟩ := ok
  have l1 (g : Bool) (a b : ℤ) : ((cond g ((a+b)*cos8 + (a-b)*sin8) ((b-a)*cos8 + (a+b)*sin8) : ℤ) : ℝ) = lin g a b cos8 sin8 := by
    cases g <;> simp only [lin, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring
  have c1 := cast_natAbs_le b1
  have c2 := cast_natAbs_le b2
  have c3 := cast_natAbs_le b3
  have c4 := cast_natAbs_le b4
  have c5 := cast_natAbs_le b5
  have c6 := cast_natAbs_le b6
  have d1 := cast_natAbs_le o1
  have d2 := cast_natAbs_le o2
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, l1] at d1 d2
  push_cast [← ev_int] at c1 c2 c3 c4 c5 c6 d1 d2
  have e1 := lift_root y 8
  have e2 := lift'_root y y' 8
  have w1 := wave_lin first (amp 3 p) (amp 3 q) 8
  have w2 := wave_lin first (fun x => amp1 3 p x - amp 3 q x) (fun x => amp 3 p x + amp1 3 q x) 8
  have v : (32:ℝ)/8-(3:ℤ) = 1 := by norm_num
  have a1 : amp 3 p 8 = ev p 1/2^100 := by unfold amp; rw [v]
  have a2 : amp 3 q 8 = ev q 1/2^100 := by unfold amp; rw [v]
  have a3 : amp1 3 p 8 = -ev (der p) 1/2/2^100 := by unfold amp1; rw [v]; ring
  have a4 : amp1 3 q 8 = -ev (der q) 1/2/2^100 := by unfold amp1; rw [v]; ring
  rw [a1, a2] at w1
  rw [a1, a2, a3, a4] at w2
  generalize ev p 1 = P at *
  generalize ev q 1 = Q at *
  generalize ev (der p) 1 = P' at *
  generalize ev (der q) 1 = Q' at *
  have two : 1 ≤ √2 := one_le_sqrt.mpr (by norm_num)
  have r8 : |√(π*8)| ≤ 8 := by
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by norm_num)]; nlinarith [pi_le_four]
  have small {a : ℝ} {n m : ℕ} (h : |a| ≤ 2^(n+m)) : |a/2^n| ≤ 2^m := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^n by positivity), div_le_iff₀ (by positivity), ← pow_add, Nat.add_comm]; exact h
  have hP : |P/2^100| ≤ 2 := by simpa using small (n := 100) (m := 1) (c1.trans (by norm_num))
  have hQ : |Q/2^100| ≤ 2 := by simpa using small (n := 100) (m := 1) (c2.trans (by norm_num))
  have hP' : |-P'/2^100| ≤ 2 := by simpa using small (n := 100) (m := 1) (c3.trans (by norm_num))
  have hQ' : |-Q'/2^100| ≤ 2 := by simpa using small (n := 100) (m := 1) (c4.trans (by norm_num))
  have hY : |(Y:ℝ)/2^110| ≤ 1 := by simpa using small (n := 110) (m := 0) (c5.trans (by norm_num))
  have hY' : |(Y':ℝ)/2^110| ≤ 1 := by simpa using small (n := 110) (m := 0) (c6.trans (by norm_num))
  have f1 : |√(π*8)*y 8 - lin first (P/2^100) (Q/2^100) (cos 8) (sin 8)| ≤ 1/2^92 := by
    refine start_part first root8_near r8 (hy.trans (by norm_num)) (hY.trans (by norm_num)) (hP.trans (by norm_num))
      (hQ.trans (by norm_num)) ?_
    rw [lin_scale, show (root8:ℝ)/2^110*(Y/2^110) - lin first P Q cos8 sin8/2^210 =
      (root8*Y - 2^10*lin first P Q cos8 sin8)/2^220 by ring, abs_div, abs_of_pos (show (0:ℝ) < 2^220 by positivity),
      div_le_iff₀ (by positivity)]
    rw [show (2:ℝ)^10 = 1024 by norm_num]
    exact d1.trans (by norm_num)
  have f2 : |√(π*8)*(y' 8 + y 8/(2*8)) - lin first (-P'/2/2^100 - Q/2^100) (P/2^100 + -Q'/2/2^100) (cos 8) (sin 8)| ≤ 1/2^92 := by
    refine start_part (Y := Y'/2^110 + Y/2^110/16) first root8_near r8 ?_ ?_ ?_ ?_ ?_
    · rw [show y' 8 + y 8/(2*8) - ((Y':ℝ)/2^110 + Y/2^110/16) = (y' 8 - Y'/2^110) + (y 8 - Y/2^110)/16 by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos (show (0:ℝ) < 16 by norm_num)]
      exact (add_le_add hy' (div_le_div_of_nonneg_right hy (by norm_num))).trans (by norm_num)
    · refine (abs_add_le _ _).trans ?_
      rw [abs_div _ (16:ℝ), abs_of_pos (show (0:ℝ) < 16 by norm_num)]
      linarith
    · rw [show -P'/2/2^100 - Q/2^100 = -P'/2^100/2 - Q/2^100 by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_div _ (2:ℝ), abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      linarith
    · rw [show P/2^100 + -Q'/2/2^100 = P/2^100 + -Q'/2^100/2 by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div _ (2:ℝ), abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      linarith
    · rw [show -P'/2/2^100 - Q/2^100 = (8*-P' - 16*Q)/16/2^100 by ring, show P/2^100 + -Q'/2/2^100 = (16*P + 8*-Q')/16/2^100 by ring,
        lin_scale, lin_double, show (root8:ℝ)/2^110*(Y'/2^110 + Y/2^110/16) -
        lin first (8*-P' - 16*Q) (16*P + 8*-Q') cos8 sin8/16/2^210 =
        (root8*(16*Y' + Y) - 2^10*lin first (8*-P' - 16*Q) (16*P + 8*-Q') cos8 sin8)/2^224 by ring, abs_div,
        abs_of_pos (show (0:ℝ) < 2^224 by positivity), div_le_iff₀ (by positivity)]
      rw [show (2:ℝ)^10 = 1024 by norm_num]
      exact d2.trans (by norm_num)
  unfold gap
  generalize wave (amp 3 p) (amp 3 q) (phase first) 8 = W1 at *
  generalize wave (fun x => amp1 3 p x - amp 3 q x) (fun x => amp 3 p x + amp1 3 q x) (phase first) 8 = W2 at *
  rw [← w1, ← e1, ← mul_sub, abs_mul, abs_of_pos (by linarith)] at f1
  rw [← w2, ← e2, ← mul_sub, abs_mul, abs_of_pos (by linarith)] at f2
  have g1 := (le_mul_of_one_le_left (abs_nonneg _) two).trans f1
  have g2 := (le_mul_of_one_le_left (abs_nonneg _) two).trans f2
  generalize lift y 8 - W1 = d at *
  generalize lift' y y' 8 - W2 = e at *
  have := BesselI.sqrt_shift 0 0 d e
  simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sqrt_zero] at this
  exact this.trans ((add_le_add g1 g2).trans (by norm_num))

/-- `√(πx)*y x` from the amplitudes of order `n`, from 8 on. -/
theorem far_lin {n : ℕ} (hn : n ≤ 1) {y y' : ℝ → ℝ} (hy : Solves n y y') {pA qA pB qB : List ℤ}
    (okA : waveOk n 3 pA qA = true) (okB : waveOk n 1 pB qB = true) (join : (joinOk pA pB && joinOk qA qB) = true)
    {first : Bool} {Y Y' : ℤ} (ok : startOk first pA qA Y Y' = true)
    (h8 : |y 8 - Y/2^110| ≤ 1/2^100) (h8' : |y' 8 - Y'/2^110| ≤ 1/2^100) {x : ℝ} (hx : 8 ≤ x) :
    |√(π*x)*y x - lin first (amps pA pB x) (amps qA qB x) (cos x) (sin x)| ≤ 1/2^76 := by
  have h := far_near hn hy okA okB join (start_sound ok h8 h8') hx
  rw [← lift_root y x, ← wave_lin, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  calc _ ≤ 2*(1/2^77) := mul_le_mul this h (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

/-! ### `J_0` and `J_1` -/

theorem J_at8 : |besselJ 0 8 - j0at8/2^110| ≤ 1/2^106 ∧ |besselJ 1 8 - j1at8/2^110| ≤ 1/2^106 := by
  have a0 := besList_near (n := 0) (by omega) (w := -1) (by norm_num)
  have a1 := besList_near (n := 1) (by omega) (w := -1) (by norm_num)
  have s0 := cast_natAbs_le seriesJ.1
  have s1 := cast_natAbs_le seriesJ.2
  push_cast [← ev_int] at s0 s1
  rw [show (-1:ℝ) = ((-1:ℤ):ℝ) by norm_num] at a0 a1
  push_cast at a0 a1
  rw [besselJ_eq, besselJ_eq, show -((8:ℝ)^2/4) = 16*-1 by norm_num, pow_zero, one_mul, show ((8:ℝ)/2)^1 = 4 by norm_num]
  generalize ev (besList 0) (-1) = A at *
  generalize ev (besList 1) (-1) = B at *
  generalize BesselI.F 0 (16*-1) = f at *
  generalize BesselI.F 1 (16*-1) = g at *
  rw [abs_le] at a0 a1 s0 s1
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [a0.1, a0.2, a1.1, a1.2, s0.1, s0.2, s1.1, s1.2]

/-- `J_0` from 8 on. -/
theorem J0_far {x : ℝ} (hx : 8 ≤ x) :
    |√(π*x)*besselJ 0 x - lin true (amps p0A p0B x) (amps q0A q0B x) (cos x) (sin x)| ≤ 1/2^76 := by
  refine far_lin (n := 0) (by omega) (y' := fun x => -besselJ 1 x) (fun x hx => ?_) waveA0 waveB0 join0 startJ0
    (J_at8.1.trans (by norm_num)) ?_ hx
  · have h := besselJ_solves 0 x hx
    refine ⟨hasDerivAt_J0 x, ?_⟩
    refine ((hasDerivAt_J1 hx.ne').neg).congr_deriv ?_
    push_cast; ring
  · have := J_at8.2
    push_cast
    rw [show -besselJ 1 8 - -(j1at8:ℝ)/2^110 = -(besselJ 1 8 - j1at8/2^110) by ring, abs_neg]
    exact this.trans (by norm_num)

/-- `J_1` from 8 on. -/
theorem J1_far {x : ℝ} (hx : 8 ≤ x) :
    |√(π*x)*besselJ 1 x - lin false (amps p1A p1B x) (amps q1A q1B x) (cos x) (sin x)| ≤ 1/2^76 := by
  refine far_lin (n := 1) le_rfl (y' := fun x => besselJ 0 x - besselJ 1 x/x) (fun x hx => ?_) waveA1 waveB1 join1 startJ1
    (J_at8.2.trans (by norm_num)) ?_ hx
  · refine ⟨hasDerivAt_J1 hx.ne', ?_⟩
    have d := (hasDerivAt_J0 x).sub ((hasDerivAt_J1 hx.ne').div (hasDerivAt_id x) hx.ne')
    refine d.congr_deriv ?_
    simp only [id]; push_cast; field_simp; ring
  · obtain ⟨h0, h1⟩ := J_at8
    have f : |((j0at8 - j1at8/8 : ℤ) : ℝ)/2^110 - (j0at8/2^110 - j1at8/2^110/8)| ≤ 1/2^110 := by
      have : (j0at8 - j1at8/8)*8 - (j0at8*8 - j1at8) ≤ 8 ∧ 0 ≤ (j0at8 - j1at8/8)*8 - (j0at8*8 - j1at8) := by omega
      have a : ((j0at8 - j1at8/8 : ℤ) : ℝ)*8 - (j0at8*8 - j1at8) ≤ 8 := by exact_mod_cast this.1
      have b : 0 ≤ ((j0at8 - j1at8/8 : ℤ) : ℝ)*8 - (j0at8*8 - j1at8) := by exact_mod_cast this.2
      generalize ((j0at8 - j1at8/8 : ℤ) : ℝ) = z at *
      rw [show z/2^110 - (j0at8/2^110 - j1at8/2^110/8) = (z*8 - (j0at8*8 - j1at8))/(8*2^110) by ring, abs_div, abs_of_nonneg b,
        abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    generalize ((j0at8 - j1at8/8 : ℤ) : ℝ)/2^110 = z at *
    rw [abs_le] at *
    norm_num at *
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, f.1, f.2]

end AsIfReal.BesselJ
