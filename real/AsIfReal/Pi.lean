import AsIfReal.Nearest
import AsIf.MathCore.SincosGrid
import AsIf.MathCore.SinpiTiny
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds

/-!
`π` to 100 bits, and the distance between the polynomials of the sweeps and the real functions
`sin (π*t)` and `cos (π*t)` for `|t| ≤ 1/4`.
-/

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-! The series of the sine and the cosine. -/

/-- The coefficient of `x^i`. -/
def coeff (cos : Bool) (i : ℕ) : ℚ :=
  if (i%2 = 0) = cos then (-1)^(i/2)/(i.factorial : ℚ) else 0

noncomputable def series (cos : Bool) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (coeff cos i : ℝ)*x^i

/-- `sin` or `cos`. -/
noncomputable def trig (cos : Bool) (x : ℝ) : ℝ := if cos then Real.cos x else Real.sin x

theorem term_eq (x : ℝ) (i : ℕ) : ((x:ℂ)*Complex.I)^i/(i.factorial : ℂ) =
    (((coeff true i : ℝ)*x^i : ℝ) : ℂ) + (((coeff false i : ℝ)*x^i : ℝ) : ℂ)*Complex.I := by
  rw [mul_pow]
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [pow_mul Complex.I, Complex.I_sq]
    have e : 2*j % 2 = 0 := by omega
    have d : 2*j / 2 = j := by omega
    simp only [coeff, e, d]
    push_cast
    simp
    ring
  · rw [pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
    have e : (2*j+1) % 2 = 1 := by omega
    have d : (2*j+1) / 2 = j := by omega
    simp only [coeff, e, d]
    push_cast
    simp
    ring

theorem trig_near (cos : Bool) {x : ℝ} {n : ℕ} (h : |x|/(n+1) ≤ 1/2) :
    |trig cos x - series cos n x| ≤ |x|^n/(n.factorial : ℝ)*2 := by
  have norm : ‖(x:ℂ)*Complex.I‖ = |x| := by simp
  have b := Complex.exp_bound' (x := (x:ℂ)*Complex.I) (n := n) (by
    rw [norm]; push_cast; exact h)
  rw [norm] at b
  have sum : ∑ m ∈ Finset.range n, ((x:ℂ)*Complex.I)^m/(m.factorial : ℂ) =
      ((series true n x : ℝ) : ℂ) + ((series false n x : ℝ) : ℂ)*Complex.I := by
    unfold series
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => term_eq x i
  rw [sum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at b
  have e : ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ)*Complex.I -
      (((series true n x : ℝ) : ℂ) + ((series false n x : ℝ) : ℂ)*Complex.I) =
      ((Real.cos x - series true n x : ℝ) : ℂ) + ((Real.sin x - series false n x : ℝ) : ℂ)*Complex.I := by
    push_cast; ring
  rw [e] at b
  generalize hz : ((Real.cos x - series true n x : ℝ) : ℂ) +
    ((Real.sin x - series false n x : ℝ) : ℂ)*Complex.I = z at b
  have re : z.re = Real.cos x - series true n x := by
    rw [← hz, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have im : z.im = Real.sin x - series false n x := by
    rw [← hz, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  cases cos with
  | true => rw [show trig true x = Real.cos x from rfl, ← re]; exact (Complex.abs_re_le_norm z).trans b
  | false => rw [show trig false x = Real.sin x from rfl, ← im]; exact (Complex.abs_im_le_norm z).trans b

/-! `π`. -/

/-- `π` to 100 bits. -/
def piQ : ℚ := (AsIf.Sincos.pi100 : ℚ)/2^100

/-- The sine changes its sign between these numbers. -/
theorem sine_signs : (1:ℚ)/2^110 < ∑ i ∈ Finset.range 50, coeff false i*(piQ - 1/2^100)^i ∧
    ∑ i ∈ Finset.range 50, coeff false i*(piQ + 1/2^100)^i < -(1/2^110) := by decide +kernel

theorem series_cast (cos : Bool) (n : ℕ) (x : ℚ) :
    series cos n (x:ℝ) = ((∑ i ∈ Finset.range n, coeff cos i*x^i : ℚ) : ℝ) := by
  unfold series; push_cast; rfl

theorem sine_at {x : ℚ} (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    |Real.sin (x:ℝ) - ((∑ i ∈ Finset.range 50, coeff false i*x^i : ℚ) : ℝ)| < 1/2^110 := by
  have a : |(x:ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h4
  have b := trig_near false (x := (x:ℝ)) (n := 50) (by
    rw [div_le_iff₀ (by norm_num)]; exact a.trans (by norm_num))
  rw [series_cast] at b
  refine lt_of_le_of_lt b ?_
  calc |(x:ℝ)|^50/((Nat.factorial 50 : ℕ) : ℝ)*2 ≤ 4^50/((Nat.factorial 50 : ℕ) : ℝ)*2 := by gcongr
    _ < _ := by norm_num [Nat.factorial]

/-- **`π` to 100 bits.** -/
theorem pi_near : |π - (piQ : ℝ)| ≤ 1/2^100 := by
  have lo0 : (3:ℚ) ≤ piQ - 1/2^100 ∧ piQ + 1/2^100 ≤ 4 := by decide +kernel
  have a := sine_at (x := piQ - 1/2^100) (by linarith [lo0.1]) (by
    have : (0:ℚ) ≤ 1/2^100 := by positivity
    linarith [lo0.2])
  have b := sine_at (x := piQ + 1/2^100) (by
    have : (0:ℚ) ≤ 1/2^100 := by positivity
    linarith [lo0.1]) lo0.2
  have s1 : (1:ℝ)/2^110 < ((∑ i ∈ Finset.range 50, coeff false i*(piQ - 1/2^100)^i : ℚ) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr sine_signs.1
    push_cast at this ⊢; exact this
  have s2 : ((∑ i ∈ Finset.range 50, coeff false i*(piQ + 1/2^100)^i : ℚ) : ℝ) < -(1/2^110) := by
    have := (Rat.cast_lt (K := ℝ)).mpr sine_signs.2
    push_cast at this ⊢; exact this
  generalize ((∑ i ∈ Finset.range 50, coeff false i*(piQ - 1/2^100)^i : ℚ) : ℝ) = A at *
  generalize ((∑ i ∈ Finset.range 50, coeff false i*(piQ + 1/2^100)^i : ℚ) : ℝ) = B at *
  have p3 : (3:ℝ) ≤ (piQ - 1/2^100 : ℚ) := by exact_mod_cast lo0.1
  have p4 : ((piQ + 1/2^100 : ℚ) : ℝ) ≤ 4 := by exact_mod_cast lo0.2
  have pos : 0 < Real.sin ((piQ - 1/2^100 : ℚ) : ℝ) := by linarith [(abs_lt.mp a).1]
  have neg : Real.sin ((piQ + 1/2^100 : ℚ) : ℝ) < 0 := by linarith [(abs_lt.mp b).2]
  have l : ((piQ - 1/2^100 : ℚ) : ℝ) < π := by
    by_contra c
    have c := not_lt.mp c
    have w : ((piQ - 1/2^100 : ℚ) : ℝ) ≤ 4 := by
      refine le_trans ?_ p4
      push_cast
      have : (0:ℝ) ≤ 1/2^100 := by positivity
      linarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ((piQ - 1/2^100 : ℚ) : ℝ) - π) (by linarith)
      (by linarith [pi_gt_three])
    rw [Real.sin_sub_pi] at this
    linarith
  have r : π < ((piQ + 1/2^100 : ℚ) : ℝ) := by
    by_contra c
    have c := not_lt.mp c
    have w : (0:ℝ) ≤ ((piQ + 1/2^100 : ℚ) : ℝ) := by
      push_cast at p3 ⊢
      have : (0:ℝ) ≤ 1/2^100 := by positivity
      linarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi w c
    linarith
  push_cast at l r
  rw [abs_le]
  constructor <;> linarith

/-! The polynomials of the sweeps. -/

/-- A polynomial with coefficients in units of `2^-100`. -/
noncomputable def piPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::l, x => (c:ℝ)/2^100 + x*piPoly l x

theorem poly_sum (l : List ℤ) (x : ℝ) :
    piPoly l x = ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℤ) : ℝ)/2^100*x^i := by
  induction l with
  | nil => simp [piPoly]
  | cons c l ih =>
    rw [piPoly, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem eval_line (g : ℕ) (n : ℕ) (l : List ℤ) (h : l.length ≤ n) (m : ℕ) :
    ((Poly.eval (AsIf.Sincos.lineFrom g n l) m : ℤ) : ℝ) = 2^(200+g*n)*piPoly l ((m:ℝ)/2^g) := by
  induction l generalizing n with
  | nil => simp [AsIf.Sincos.lineFrom, Poly.eval, piPoly]
  | cons c l ih =>
    rw [List.length_cons] at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [AsIf.Sincos.lineFrom, Poly.eval, piPoly, show k+1-1 = k by omega]
    push_cast
    rw [ih k (by omega)]
    have e1 : (2:ℝ)^(200+g*(k+1)) = 2^100*2^(100+g*(k+1)) := by rw [← pow_add]; ring_nf
    have e2 : (2:ℝ)^(200+g*(k+1)) = 2^(200+g*k)*2^g := by rw [← pow_add]; ring_nf
    calc _ = 2^100*2^(100+g*(k+1))*((c:ℝ)/2^100) +
          2^(200+g*k)*2^g*((m:ℝ)/2^g*piPoly l ((m:ℝ)/2^g)) := by field_simp
      _ = _ := by rw [← e1, ← e2, ← mul_add]

theorem coeff_near : ∀ cos : Bool, ∀ i < 24, |coeff cos i*piQ^i -
    (((AsIf.Sincos.taylor cos).getD i 0 : ℤ) : ℚ)/2^100| ≤ 1/2^97 := by decide +kernel

theorem coeff_size : ∀ cos : Bool, ∀ i < 24, |coeff cos i| * i*4^(i-1) ≤ 16 := by decide +kernel

theorem coeff_real (cos : Bool) {i : ℕ} (hi : i < 24) : |(coeff cos i : ℝ)*π^i -
    (((AsIf.Sincos.taylor cos).getD i 0 : ℤ) : ℝ)/2^100| ≤ 1/2^95 := by
  have pl := pi_lt_four
  have pp := pi_pos
  have c1 : |(coeff cos i : ℝ)*(piQ:ℝ)^i -
      (((AsIf.Sincos.taylor cos).getD i 0 : ℤ) : ℝ)/2^100| ≤ 1/2^97 := by
    have := (Rat.cast_le (K := ℝ)).mpr (coeff_near cos i hi)
    push_cast at this ⊢; exact this
  have c2 : |(coeff cos i : ℝ)| * i*4^(i-1) ≤ 16 := by
    have := (Rat.cast_le (K := ℝ)).mpr (coeff_size cos i hi)
    push_cast at this ⊢; exact this
  have c3 : |π^i - (piQ:ℝ)^i| ≤ 1/2^100*i*4^(i-1) := by
    refine (abs_pow_sub_pow_le π (piQ:ℝ) i).trans ?_
    have q : |(piQ:ℝ)| ≤ 4 := by
      have : |piQ| ≤ 4 := by decide +kernel
      exact_mod_cast this
    have m : max |π| |(piQ:ℝ)| ≤ 4 := max_le (by rw [abs_of_pos pp]; exact pl.le) q
    gcongr
    exact pi_near
  have c4 : |(coeff cos i : ℝ)*π^i - (coeff cos i : ℝ)*(piQ:ℝ)^i| ≤ 1/2^96 := by
    rw [← mul_sub, abs_mul]
    calc |(coeff cos i : ℝ)| * |π^i - (piQ:ℝ)^i| ≤ |(coeff cos i : ℝ)| * (1/2^100*i*4^(i-1)) := by
          gcongr
      _ = |(coeff cos i : ℝ)| * i*4^(i-1)*(1/2^100) := by ring
      _ ≤ 16*(1/2^100) := by gcongr
      _ = 1/2^96 := by norm_num
  have := abs_sub_le ((coeff cos i : ℝ)*π^i) ((coeff cos i : ℝ)*(piQ:ℝ)^i)
    ((((AsIf.Sincos.taylor cos).getD i 0 : ℤ) : ℝ)/2^100)
  have n : (1:ℝ)/2^96 + 1/2^97 ≤ 1/2^95 := by norm_num
  linarith

/-- The error of the coefficients, if each power of `t` is at most `B`. -/
theorem pi_series_near (cos : Bool) {t B : ℝ} (b0 : 0 ≤ B)
    (h : ∀ i < 24, |t^i| ≤ B ∨ (coeff cos i = 0 ∧ (AsIf.Sincos.taylor cos).getD i 0 = 0)) :
    |series cos 24 (π*t) - piPoly (AsIf.Sincos.taylor cos) t| ≤ B/2^90 := by
  have len : (AsIf.Sincos.taylor cos).length = 24 := by cases cos <;> rfl
  rw [poly_sum, len, series, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ i ∈ Finset.range 24, |(coeff cos i : ℝ)*(π*t)^i -
      (((AsIf.Sincos.taylor cos).getD i 0 : ℤ) : ℝ)/2^100*t^i| ≤ 1/2^95*B := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    rcases h i hi with ti | ⟨z, z'⟩
    · rw [mul_pow, ← mul_assoc, ← sub_mul, abs_mul]
      have := coeff_real cos hi
      gcongr
    · rw [z, z']; simp; positivity
  calc _ ≤ ∑ _i ∈ Finset.range 24, (1:ℝ)/2^95*B := Finset.sum_le_sum each
    _ = 24/2^95*B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 1/2^90*B := mul_le_mul_of_nonneg_right (by norm_num) b0
    _ = B/2^90 := by ring

theorem angle_small {t : ℝ} (h : |t| ≤ 1/4) : |π*t| ≤ 4/5 := by
  rw [abs_mul, abs_of_pos pi_pos]
  calc π*|t| ≤ 3.15*(1/4) := by gcongr; exact pi_lt_d2.le
    _ ≤ _ := by norm_num

/-- **The polynomials are close to `sin (π*t)` and `cos (π*t)`.** -/
theorem pi_poly_near (cos : Bool) {t : ℝ} (h : |t| ≤ 1/4) :
    |trig cos (π*t) - piPoly (AsIf.Sincos.taylor cos) t| ≤ 1/2^84 := by
  have size := angle_small h
  have a := trig_near cos (x := π*t) (n := 24) (by
    rw [div_le_iff₀ (by norm_num)]; exact size.trans (by norm_num))
  have a' : |π*t|^24/((Nat.factorial 24 : ℕ) : ℝ)*2 ≤ 1/2^85 := by
    calc _ ≤ (4/5:ℝ)^24/((Nat.factorial 24 : ℕ) : ℝ)*2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have b := pi_series_near cos (t := t) (B := 1) (by norm_num) (fun i _ => .inl (by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))))
  have := abs_sub_le (trig cos (π*t)) (series cos 24 (π*t)) (piPoly (AsIf.Sincos.taylor cos) t)
  have n : (1:ℝ)/2^85 + 1/2^90 ≤ 1/2^84 := by norm_num
  linarith

/-- The relative error of the sine. -/
theorem sine_near {t : ℝ} (h : |t| ≤ 1/4) :
    |Real.sin (π*t) - piPoly (AsIf.Sincos.taylor false) t| ≤ |t|/2^83 := by
  have size := angle_small h
  have a := trig_near false (x := π*t) (n := 24) (by
    rw [div_le_iff₀ (by norm_num)]; exact size.trans (by norm_num))
  have a' : |π*t|^24/((Nat.factorial 24 : ℕ) : ℝ)*2 ≤ |t| * (63/2^89) := by
    calc _ = |π*t| * (|π*t|^23/((Nat.factorial 24 : ℕ) : ℝ)*2) := by ring
      _ ≤ 3.15*|t| * ((4/5:ℝ)^23/((Nat.factorial 24 : ℕ) : ℝ)*2) := by
        rw [abs_mul π t, abs_of_pos pi_pos]
        rw [abs_mul π t, abs_of_pos pi_pos] at size
        gcongr
        exact pi_lt_d2.le
      _ = |t| * (3.15*((4/5:ℝ)^23/((Nat.factorial 24 : ℕ) : ℝ)*2)) := by ring
      _ ≤ _ := by gcongr; norm_num [Nat.factorial]
  have b := pi_series_near false (t := t) (B := |t|) (abs_nonneg t) (fun i _ => by
    rcases Nat.eq_zero_or_pos i with z | p
    · right; subst z; decide +kernel
    · left
      rw [abs_pow]
      exact pow_le_of_le_one (abs_nonneg _) (h.trans (by norm_num)) (by omega))
  have := abs_sub_le (trig false (π*t)) (series false 24 (π*t)) (piPoly (AsIf.Sincos.taylor false) t)
  have n : |t| * (63/2^89) + |t|/2^90 ≤ |t|/2^83 := by
    calc _ = |t| * (63/2^89 + 1/2^90) := by ring
      _ ≤ |t| * (1/2^83) := mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg t)
      _ = _ := by ring
  change |trig false (π*t) - _| ≤ _
  linarith

/-- The value of a sweep polynomial, in its unit. -/
theorem line_near (cos : Bool) {g m : ℕ} (h : 4*m ≤ 2^g) :
    |trig cos (π*((m:ℝ)/2^g))*2^(200+24*g) - (Poly.eval (AsIf.Sincos.line cos g) m : ℤ)| ≤
      2^(116+24*g) := by
  have len : (AsIf.Sincos.taylor cos).length = 24 := by cases cos <;> rfl
  have small : |(m:ℝ)/2^g| ≤ 1/4 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : (4:ℝ)*m ≤ 2^g := by exact_mod_cast h
    linarith
  have e := eval_line g 24 (AsIf.Sincos.taylor cos) (by rw [len]) m
  have n := pi_poly_near cos small
  unfold AsIf.Sincos.line
  rw [e, show g*24 = 24*g by ring, mul_comm (trig _ _), ← mul_sub, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^(200+24*g) by positivity)]
  calc (2:ℝ)^(200+24*g)*_ ≤ 2^(200+24*g)*(1/2^84) := by gcongr
    _ = 2^(116+24*g) := by
      rw [show 200+24*g = 84+(116+24*g) by ring, pow_add 2 84]; field_simp

theorem sine_line {g m : ℕ} (h : 4*m ≤ 2^g) :
    |Real.sin (π*((m:ℝ)/2^g))*2^(200+24*g) - (Poly.eval (AsIf.Sincos.line false g) m : ℤ)| ≤
      (m:ℝ)/2^g*2^(117+24*g) := by
  have p : (0:ℝ) ≤ (m:ℝ)/2^g := by positivity
  have small : |(m:ℝ)/2^g| ≤ 1/4 := by
    rw [abs_of_nonneg p, div_le_iff₀ (by positivity)]
    have : (4:ℝ)*m ≤ 2^g := by exact_mod_cast h
    linarith
  have e := eval_line g 24 (AsIf.Sincos.taylor false) (by decide) m
  have n := sine_near small
  rw [abs_of_nonneg p] at n
  unfold AsIf.Sincos.line
  rw [e, show g*24 = 24*g by ring, mul_comm (Real.sin _), ← mul_sub, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^(200+24*g) by positivity)]
  calc (2:ℝ)^(200+24*g)*_ ≤ 2^(200+24*g)*((m:ℝ)/2^g/2^83) := by gcongr
    _ = (m:ℝ)/2^g*2^(117+24*g) := by
      rw [show 200+24*g = 83+(117+24*g) by ring, pow_add 2 83]; field_simp

end AsIfReal
