import AsIf.Math64.TrigSide
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
The numbers that `kernels/math64/trig_side.h` computes are close to `π`, `1 - cos θ` and
`θ - sin θ`. The errors are 6 units and 64 units of the last place, for every number `n` of limbs.
-/

namespace AsIfReal.Math64.TrigSeries
open AsIf.Math64 AsIf.Math64.TrigSide Real

/-! Division of natural numbers -/

theorem div_near (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a/b : ℕ) : ℝ) ≤ a/b ∧ (a:ℝ)/b - 1 < ((a/b : ℕ) : ℝ) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have e : (a:ℝ) = b * ((a/b : ℕ) : ℝ) + ((a%b : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod a b).symm
  have l : ((a%b : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt a hb
  have p : (0:ℝ) ≤ ((a%b : ℕ) : ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ b0]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ b0]; linarith

theorem one_real (n : ℕ) : (0:ℝ) < one n := by exact_mod_cast one_pos n

theorem scale_near {u a b c : ℝ} (o : 0 < u) (h : |a - b| ≤ c) : |u*a - u*b| ≤ u*c := by
  rw [← mul_sub, abs_mul, abs_of_pos o]
  gcongr

/-- A product in fixed point of two numbers with errors, before it is rounded. -/
theorem product_near {u c w y g k δ : ℝ} (o : 0 < u) (c0 : 0 ≤ c) (ck : c ≤ k*u)
    (hc : |c - u*y| ≤ δ) (hw : |w - u*g| ≤ 8) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    |c*w/u - u*(y*g)| ≤ 8*k + δ := by
  have e : c*w/u - u*(y*g) = (w - u*g)*(c/u) + g*(c - u*y) := by field_simp; ring
  have q0 : 0 ≤ c/u := by positivity
  have q1 : c/u ≤ k := by rw [div_le_iff₀ o]; exact ck
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg q0]
    gcongr
  · rw [abs_mul, abs_of_nonneg g0]
    calc g * |c - u*y| ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ

/-! `π` -/

/-- The sum that `arcNat` rounds. -/
noncomputable def arcReal (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, j => 1/(2*j+1) - arcReal q m (j+1)/q

/-- Each step divides the error of the steps before it by 25 or more. -/
theorem arcNat_near (u : ℕ) {q : ℕ} (hq : 25 ≤ q) (m j : ℕ) :
    |(arcNat u q m j : ℝ) - u * arcReal q m j| ≤ 1.05 := by
  induction m generalizing j with
  | zero => norm_num [arcNat, arcReal]
  | succ m ih =>
    have q25 : (25:ℝ) ≤ q := by exact_mod_cast hq
    have q0 : (0:ℝ) < q := by linarith
    obtain ⟨a1, a2⟩ := div_near u (show 0 < 2*j+1 by omega)
    obtain ⟨b1, b2⟩ := div_near (arcNat u q m (j+1)) (show 0 < q by omega)
    have c : |(arcNat u q m (j+1) : ℝ)/q - u * arcReal q m (j+1)/q| ≤ 1.05/25 := by
      rw [← sub_div, abs_div, abs_of_pos q0]
      gcongr
      exact ih (j+1)
    rw [arcNat, arcReal, Nat.cast_sub (arcNat_next u q m j)]
    push_cast at a1 a2 ⊢
    rw [mul_sub, mul_one_div, ← mul_div_assoc]
    rw [abs_le] at c ⊢
    constructor <;> linarith [c.1, c.2]

theorem arcReal_sum (q : ℝ) (m j : ℕ) :
    arcReal q m j = ∑ i ∈ Finset.range m, (-1)^i/((2*(j+i)+1) * q^i) := by
  induction m generalizing j with
  | zero => simp [arcReal]
  | succ m ih =>
    rw [Finset.sum_range_succ', arcReal, ih, Finset.sum_div]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [div_div, pow_succ, pow_succ, show (j:ℝ) + (i+1) = j+1+i by ring, mul_assoc]
      ring
    · simp

/-- The arctangent series of `1/p`. -/
theorem arcReal_near {p : ℕ} (hp : 5 ≤ p) (m : ℕ) :
    |arcReal ((p*p : ℕ) : ℝ) m 0 - p * arctan (p:ℝ)⁻¹| ≤ 2 * (1/((p*p : ℕ) : ℝ))^m := by
  have p5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have p0 : (p:ℝ) ≠ 0 := by positivity
  have p1 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have q25 : (25:ℝ) ≤ ((p*p : ℕ) : ℝ) := by push_cast; nlinarith
  have s := (Real.hasSum_arctan (x := (p:ℝ)⁻¹) (by
    rw [Real.norm_of_nonneg (by positivity)]; exact p1)).mul_left (p:ℝ)
  have e : (fun i : ℕ => (p:ℝ) * ((-1)^i * (p:ℝ)⁻¹^(2*i+1) / ((2*i+1 : ℕ) : ℝ))) =
      fun i : ℕ => (-1)^i/((2*(((0:ℕ):ℝ)+i)+1) * ((p*p : ℕ) : ℝ)^i) := by
    funext i
    push_cast
    rw [pow_succ, pow_mul, inv_pow, inv_pow, sq]
    field_simp
    ring
  rw [e] at s
  have r1 : 1/((p*p : ℕ) : ℝ) ≤ 1/25 := by gcongr
  have b := norm_sub_le_of_geometric_bound_of_hasSum (r := 1/((p*p : ℕ) : ℝ)) (C := 1)
    (by linarith) (fun i => ?_) s m
  · rw [← arcReal_sum, Real.norm_eq_abs] at b
    refine b.trans ?_
    rw [one_mul, div_le_iff₀ (by linarith)]
    have : 0 ≤ (1/((p*p : ℕ) : ℝ))^m := by positivity
    nlinarith
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, one_div_pow, norm_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
    have : (0:ℝ) ≤ i := by positivity
    push_cast
    have : (0:ℝ) < ((p:ℝ)*p)^i := by positivity
    nlinarith

theorem one_small {b k n : ℕ} (hn : 0 < n) (h : 2^64 ≤ b^k) :
    (one n : ℝ) * (2 * (1/(b:ℝ))^(k*n)) ≤ 1/100 := by
  have e : one n * 2^64 ≤ b^(k*n) := by
    rw [Nat.mul_comm, ← one_top hn, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left h n
  have e : (one n : ℝ) * 2^64 ≤ (b:ℝ)^(k*n) := by exact_mod_cast e
  have o := one_real n
  have p : (0:ℝ) < (b:ℝ)^(k*n) := lt_of_lt_of_le (by positivity) e
  rw [one_div_pow, ← mul_assoc, mul_one_div, div_le_iff₀ p]
  linarith

/-- `π` within 6 units. -/
theorem piNat_near {n : ℕ} (hn : 0 < n) : |(piNat n : ℝ) - one n * π| ≤ 6 := by
  have o := one_real n
  have a := arcNat_near (one n) (q := 25) le_rfl (14*n) 0
  have b := arcNat_near (one n) (q := 57121) (by norm_num) (5*n) 0
  have a' := arcReal_near (p := 5) le_rfl (14*n)
  have b' := arcReal_near (p := 239) (by norm_num) (5*n)
  have ta := one_small (b := 5*5) (k := 14) hn (by norm_num)
  have tb := one_small (b := 239*239) (k := 5) hn (by norm_num)
  have a' := (scale_near o a').trans ta
  have b' := (scale_near o b').trans tb
  norm_num at a a' b b'
  obtain ⟨x1, x2⟩ := div_near (arcNat (one n) 25 (14*n) 0 * 16) (show 0 < 5 by norm_num)
  obtain ⟨y1, y2⟩ := div_near (arcNat (one n) 57121 (5*n) 0 * 4) (show 0 < 239 by norm_num)
  have m := four_mul_arctan_inv_5_sub_arctan_inv_239
  have m : (one n : ℝ) * π = 16 * (one n * arctan 5⁻¹) - 4 * (one n * arctan 239⁻¹) := by
    rw [show π = 4 * (π/4) by ring, ← m]; ring
  rw [piNat, Nat.cast_sub (piNat_order hn), m]
  push_cast at x1 x2 y1 y2 ⊢
  norm_num at m
  rw [abs_le] at a a' b b' ⊢
  constructor <;> linarith [a.1, a.2, a'.1, a'.2, b.1, b.2, b'.1, b'.2]

/-! The series of the sine and the cosine without their first terms -/

/-- The number that `tailNat` rounds. -/
noncomputable def tailReal (x : ℝ) (e : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, j => 1 - x * tailReal x e m (j+1) / ((2*j+e+1)*(2*j+e+2))

theorem factors_ge {e : ℕ} (he : 2 ≤ e) (j : ℕ) : (12:ℝ) ≤ (2*j+e+1)*(2*j+e+2) := by
  have : (2:ℝ) ≤ e := by exact_mod_cast he
  have : (0:ℝ) ≤ j := by positivity
  nlinarith

theorem tailReal_mem {x : ℝ} {e : ℕ} (he : 2 ≤ e) (x0 : 0 ≤ x) (x12 : x ≤ 12) (m j : ℕ) :
    0 ≤ tailReal x e m j ∧ tailReal x e m j ≤ 1 := by
  induction m generalizing j with
  | zero => simp [tailReal]
  | succ m ih =>
    obtain ⟨a, b⟩ := ih (j+1)
    have d := factors_ge he j
    have : x * tailReal x e m (j+1) / ((2*j+e+1)*(2*j+e+2)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith
    have : 0 ≤ x * tailReal x e m (j+1) / ((2*j+e+1)*(2*j+e+2)) := by positivity
    rw [tailReal]
    constructor <;> linarith

/-- Each step divides by 12 or more what the product with `x ≤ 10` makes of the error. -/
theorem tailNat_near {u q e : ℕ} {x : ℝ} (hu : 0 < u) (he : 2 ≤ e) (x0 : 0 ≤ x) (x10 : x ≤ 10)
    (q10 : q ≤ 10*u) (lo : u*x - 1 ≤ q) (hi : q ≤ u*x) (m j : ℕ) :
    |(tailNat u q e m j : ℝ) - u * tailReal x e m j| ≤ 8 := by
  induction m generalizing j with
  | zero => norm_num [tailNat, tailReal]
  | succ m ih =>
    have u0 : (0:ℝ) < u := by exact_mod_cast hu
    have d := factors_ge he j
    have d0 : (0:ℝ) < (2*j+e+1)*(2*j+e+2) := by linarith
    obtain ⟨g0, g1⟩ := tailReal_mem he x0 (by linarith) m (j+1)
    have next := tailNat_next m j hu q10 he
    have ih := ih (j+1)
    rw [tailNat, tailReal, Nat.cast_sub next, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    obtain ⟨a1, a2⟩ := div_near (tailNat u q e m (j+1) * q)
      (show 0 < u * ((2*j+e+1)*(2*j+e+2)) by positivity)
    push_cast at a1 a2 ⊢
    generalize ((tailNat u q e m (j+1) * q / (u * ((2*j+e+1) * (2*j+e+2))) : ℕ) : ℝ) = t
      at a1 a2 ⊢
    generalize (tailNat u q e m (j+1) : ℝ) = w at a1 a2 ih ⊢
    generalize tailReal x e m (j+1) = g at g0 g1 ih ⊢
    generalize (2*(j:ℝ)+e+1)*(2*j+e+2) = D at a1 a2 d d0 ⊢
    -- The quotient before it is rounded.
    have near : |w*q/u - u*(x*g)| ≤ 8*10 + 1 := by
      rw [mul_comm w]
      exact product_near u0 (by positivity) (by exact_mod_cast q10)
        (by rw [abs_le]; constructor <;> linarith) ih g0 g1
    have near : |w*q/(u*D) - u*(x*g/D)| ≤ (8*10 + 1)/12 := by
      rw [show w*q/(u*D) - u*(x*g/D) = (w*q/u - u*(x*g))/D by field_simp, abs_div, abs_of_pos d0]
      gcongr
    rw [abs_le] at near ⊢
    constructor <;> linarith [near.1, near.2]

theorem tailReal_sum (x : ℝ) (e m j : ℕ) :
    tailReal x e m j = ∑ i ∈ Finset.range (m+1),
      (-1)^i * x^i * ((2*j+e).factorial : ℝ)/((2*(j+i)+e).factorial : ℝ) := by
  induction m generalizing j with
  | zero => simp [tailReal, Nat.factorial_ne_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ', tailReal, ih]
    have f : ((2*(j+1)+e).factorial : ℝ) = ((2*j+e+1)*(2*j+e+2)) * ((2*j+e).factorial : ℝ) := by
      rw [show 2*(j+1)+e = 2*j+e+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have d : ((2*j+e+1)*(2*j+e+2) : ℝ) ≠ 0 := by positivity
    rw [sub_eq_add_neg, add_comm, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [f, show j + 1 + i = j + (i+1) by ring, pow_succ, pow_succ]
      field_simp
    · simp [Nat.factorial_ne_zero]

theorem factorial_grows (k : ℕ) : 640^k ≤ 2^35 * (2*k).factorial := by
  rcases Nat.lt_or_ge k 13 with h | h
  · revert k; decide +kernel
  · obtain ⟨i, rfl⟩ : ∃ i, k = 13 + i := ⟨k-13, by omega⟩
    clear h
    induction i with
    | zero => decide +kernel
    | succ i ih =>
      rw [show 13 + (i+1) = (13+i)+1 by ring, pow_succ,
        show 2*((13+i)+1) = 2*(13+i)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      calc 640^(13+i) * 640 ≤ 2^35 * (2*(13+i)).factorial * 640 := Nat.mul_le_mul_right _ ih
        _ = 2^35 * (640 * (2*(13+i)).factorial) := by ring
        _ ≤ 2^35 * ((2*(13+i)+1+1) * (2*(13+i)+1) * (2*(13+i)).factorial) := by
          gcongr
          nlinarith
        _ = _ := by ring

theorem term_small {x : ℝ} (h : x^2 ≤ 10) (k : ℕ) :
    x^(2*k)/((2*k).factorial : ℝ) ≤ 2^35 * (1/64)^k := by
  have f : (640:ℝ)^k ≤ 2^35 * ((2*k).factorial : ℝ) := by exact_mod_cast factorial_grows k
  have p : (0:ℝ) < ((2*k).factorial : ℝ) := by positivity
  rw [div_le_iff₀ p, pow_mul]
  calc (x^2)^k ≤ 10^k := by gcongr
    _ = 640^k * (1/64)^k := by rw [← mul_pow]; norm_num
    _ ≤ 2^35 * ((2*k).factorial : ℝ) * (1/64)^k := by gcongr
    _ = _ := by ring

theorem rest_small {n : ℕ} (hn : 0 < n) :
    (one n : ℝ) * (2^37 * (1/64)^(12*n+2)/(1 - 1/64)) ≤ 1 := by
  have h := one_small (b := 64) (k := 12) hn (by norm_num)
  push_cast at h
  rw [pow_add]
  have : (0:ℝ) ≤ one n * (1/64)^(12*n) := by positivity
  have e : (one n : ℝ) * (2^37 * ((1/64)^(12*n) * (1/64)^2)/(1 - 1/64)) =
      (one n * (1/64)^(12*n)) * (2^37 * (1/64)^2/(1 - 1/64)) := by ring
  rw [e]
  -- The bound has room for a factor of `2^56`.
  have s : (one n : ℝ) * (1/64)^(12*n) ≤ 1/2^72 := by
    have t : one n * 2^72 ≤ 64^(12*n) := by
      have := one_top hn
      calc one n * 2^72 = 2^8 * (2^64 * one n) := by ring
        _ = 2^8 * 2^(64*n) := by rw [this]
        _ = 2^(8 + 64*n) := by rw [pow_add]
        _ ≤ 2^(6*(12*n)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 64^(12*n) := by rw [pow_mul]; norm_num
    have t : (one n : ℝ) * 2^72 ≤ 64^(12*n) := by exact_mod_cast t
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have k : (0:ℝ) ≤ 2^37 * (1/64)^2/(1 - 1/64) := by norm_num
  exact (mul_le_mul_of_nonneg_right s k).trans (by norm_num)

/-- The series gives `1 - cos θ`. -/
theorem cos_series {x : ℝ} (h : x^2 ≤ 10) (m : ℕ) :
    |x^2/2 * tailReal (x^2) 2 m 0 - (1 - cos x)| ≤ 2^37 * (1/64)^(m+2)/(1 - 1/64) := by
  have b := norm_sub_le_of_geometric_bound_of_hasSum (r := 1/64) (C := 2^37) (by norm_num)
    (fun k => ?_) (Real.hasSum_cos x) (m+2)
  · have e : x^2/2 * tailReal (x^2) 2 m 0 = 1 - ∑ k ∈ Finset.range (m+2),
        (-1)^k * x^(2*k)/((2*k).factorial : ℝ) := by
      rw [Finset.sum_range_succ', tailReal_sum, Finset.mul_sum]
      have : ∀ i, x^2/2 * ((-1)^i * (x^2)^i * ((2*0+2).factorial : ℝ)/((2*(0+i)+2).factorial : ℝ)) =
          -((-1)^(i+1) * x^(2*(i+1))/((2*(i+1)).factorial : ℝ)) := by
        intro i
        rw [show 2*0+2 = 2 by rfl, show 2*(0+i)+2 = 2*(i+1) by ring, Nat.factorial_two, ← pow_mul,
          pow_succ (-1:ℝ), show 2*(i+1) = 2*i+2 by ring, pow_add x]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_neg_distrib]
      simp
    rw [e]
    rw [Real.norm_eq_abs] at b
    rwa [show 1 - ∑ k ∈ Finset.range (m+2), (-1)^k * x^(2*k)/((2*k).factorial : ℝ) - (1 - cos x) =
      -(∑ k ∈ Finset.range (m+2), (-1)^k * x^(2*k)/((2*k).factorial : ℝ) - cos x) by ring, abs_neg]
  · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by rw [pow_mul]; positivity), Real.norm_of_nonneg (by positivity)]
    refine (term_small h k).trans ?_
    gcongr <;> norm_num

/-- The series gives `θ - sin θ`. -/
theorem sin_series {x : ℝ} (h : x^2 ≤ 10) (m : ℕ) :
    |x*x^2/6 * tailReal (x^2) 3 m 0 - (x - sin x)| ≤ 2^37 * (1/64)^(m+2)/(1 - 1/64) := by
  have b := norm_sub_le_of_geometric_bound_of_hasSum (r := 1/64) (C := 2^37) (by norm_num)
    (fun k => ?_) (Real.hasSum_sin x) (m+2)
  · have e : x*x^2/6 * tailReal (x^2) 3 m 0 = x - ∑ k ∈ Finset.range (m+2),
        (-1)^k * x^(2*k+1)/((2*k+1).factorial : ℝ) := by
      rw [Finset.sum_range_succ', tailReal_sum, Finset.mul_sum]
      have : ∀ i, x*x^2/6 * ((-1)^i * (x^2)^i * ((2*0+3).factorial : ℝ)/((2*(0+i)+3).factorial : ℝ))
          = -((-1)^(i+1) * x^(2*(i+1)+1)/((2*(i+1)+1).factorial : ℝ)) := by
        intro i
        rw [show Nat.factorial (2*0+3) = 6 by rfl, show 2*(0+i)+3 = 2*(i+1)+1 by ring, ← pow_mul,
          pow_succ (-1:ℝ), show 2*(i+1)+1 = 2*i+3 by ring, pow_add x]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_neg_distrib]
      simp
    rw [e]
    rw [Real.norm_eq_abs] at b
    rw [← abs_neg]
    convert b using 2
    ring
  · have x4 : |x| ≤ 4 := by
      rw [← sq_abs] at h
      nlinarith [abs_nonneg x]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ((2*k+1).factorial : ℝ)), pow_succ, norm_mul,
      Real.norm_of_nonneg (by rw [pow_mul]; positivity), Real.norm_eq_abs]
    have f : ((2*k).factorial : ℝ) ≤ ((2*k+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have p : (0:ℝ) ≤ x^(2*k) := by rw [pow_mul]; positivity
    calc x^(2*k) * |x|/((2*k+1).factorial : ℝ) ≤ x^(2*k) * 4/((2*k).factorial : ℝ) := by gcongr
      _ = 4 * (x^(2*k)/((2*k).factorial : ℝ)) := by ring
      _ ≤ 4 * (2^35 * (1/64)^k) := by gcongr; exact term_small h k
      _ = _ := by ring

/-- What the square of `t` is good for. -/
theorem square_near {n t : ℕ} (small : t*t ≤ 10*(one n * one n)) :
    ((t:ℝ)/one n)^2 ≤ 10 ∧ (one n * ((t:ℝ)/one n)^2 - 1 ≤ ((t*t/one n : ℕ) : ℝ)) ∧
      (((t*t/one n : ℕ) : ℝ) ≤ one n * ((t:ℝ)/one n)^2) := by
  have o := one_real n
  have h : (t:ℝ)*t ≤ 10*(one n * one n) := by exact_mod_cast small
  obtain ⟨a, b⟩ := div_near (t*t) (one_pos n)
  push_cast at a b
  have e : (one n : ℝ) * ((t:ℝ)/one n)^2 = t*t/one n := by field_simp
  rw [e]
  refine ⟨?_, b.le, a⟩
  rw [div_pow, div_le_iff₀ (by positivity)]
  nlinarith

/-- `1 - cos θ` within 64 units. -/
theorem cosNat_near {n t : ℕ} (hn : 0 < n) (small : t*t ≤ 10*(one n * one n)) :
    |(cosNat n t : ℝ) - one n * (1 - cos (t/one n))| ≤ 64 := by
  have o := one_real n
  obtain ⟨x10, lo, hi⟩ := square_near small
  obtain ⟨-, q10⟩ := square_le (one_pos n) small
  have w := tailNat_near (e := 2) (one_pos n) le_rfl (sq_nonneg _) x10 q10 lo hi (12*n) 0
  obtain ⟨g0, g1⟩ := tailReal_mem (e := 2) le_rfl (sq_nonneg _)
    (by linarith : ((t:ℝ)/one n)^2 ≤ 12) (12*n) 0
  have s := (scale_near o (cos_series x10 (12*n))).trans (rest_small hn)
  have near := product_near (c := ((t*t/one n : ℕ) : ℝ)) (k := 10) (δ := 1)
    (y := ((t:ℝ)/one n)^2) o (by positivity) (by exact_mod_cast q10)
    (by rw [abs_le]; constructor <;> linarith) w g0 g1
  unfold cosNat
  dsimp only
  rw [Nat.div_div_eq_div_mul]
  obtain ⟨a1, a2⟩ := div_near (t*t/one n * tailNat (one n) (t*t/one n) 2 (12*n) 0)
    (show 0 < one n * 2 by have := one_pos n; omega)
  rw [Nat.cast_mul (one n), ← div_div, Nat.cast_mul (t*t/one n)] at a1 a2
  rw [abs_le] at near s ⊢
  push_cast at a1 a2
  constructor <;> linarith [near.1, near.2, s.1, s.2]

/-- `θ - sin θ` within 64 units. -/
theorem sinNat_near {n t : ℕ} (hn : 0 < n) (small : t*t ≤ 10*(one n * one n)) :
    |(sinNat n t : ℝ) - one n * (t/one n - sin (t/one n))| ≤ 64 := by
  have o := one_real n
  obtain ⟨x10, lo, hi⟩ := square_near small
  obtain ⟨t4, q10⟩ := square_le (one_pos n) small
  have w := tailNat_near (e := 3) (one_pos n) (by norm_num) (sq_nonneg _) x10 q10 lo hi (12*n) 0
  obtain ⟨g0, g1⟩ := tailReal_mem (e := 3) (by norm_num) (sq_nonneg _)
    (by linarith : ((t:ℝ)/one n)^2 ≤ 12) (12*n) 0
  have s := (scale_near o (sin_series x10 (12*n))).trans (rest_small hn)
  unfold sinNat
  dsimp only
  -- The factor `t^3/6`.
  obtain ⟨b1, b2⟩ := div_near (t * (t*t/one n)) (show 0 < one n * 6 by have := one_pos n; omega)
  rw [← Nat.div_div_eq_div_mul] at b1 b2
  have t4 : (t:ℝ)/one n ≤ 4 := by rw [div_le_iff₀ o]; exact_mod_cast t4
  have t0 : 0 ≤ (t:ℝ)/one n := by positivity
  have q10 : ((t*t/one n : ℕ) : ℝ) ≤ 10 * one n := by exact_mod_cast q10
  have q0 : (0:ℝ) ≤ ((t*t/one n : ℕ) : ℝ) := by positivity
  have e : ((t * (t*t/one n) : ℕ) : ℝ)/((one n * 6 : ℕ) : ℝ) =
      (t:ℝ)/one n * ((t*t/one n : ℕ) : ℝ)/6 := by
    rw [Nat.cast_mul t, Nat.cast_mul (one n)]
    push_cast
    field_simp
  rw [e] at b1 b2
  have c1 : (t:ℝ)/one n * ((t*t/one n : ℕ) : ℝ) ≤ t/one n * (one n * (t/one n)^2) := by gcongr
  have c2 : (t:ℝ)/one n * (one n * (t/one n)^2) - 4 ≤ t/one n * ((t*t/one n : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left lo t0
    linarith
  have c3 : (t:ℝ)/one n * ((t*t/one n : ℕ) : ℝ) ≤ 4 * (10 * one n) := by gcongr
  have near := product_near (c := ((t*(t*t/one n)/one n/6 : ℕ) : ℝ)) (k := 7) (δ := 2)
    (y := (t:ℝ)/one n * (t/one n)^2/6) o (by positivity) (by linarith)
    (by rw [abs_le]; constructor <;> linarith) w g0 g1
  obtain ⟨a1, a2⟩ := div_near (t*(t*t/one n)/one n/6 * tailNat (one n) (t*t/one n) 3 (12*n) 0)
    (one_pos n)
  rw [Nat.cast_mul (t*(t*t/one n)/one n/6)] at a1 a2
  rw [abs_le] at near s ⊢
  constructor <;> linarith [near.1, near.2, s.1, s.2]

end AsIfReal.Math64.TrigSeries
