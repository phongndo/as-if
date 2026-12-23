import AsIfReal.ErfTools
import AsIfReal.Logf
import AsIf.MathCore.Log2p1Stages
import AsIf.MathCore.Log2p1Patch

/-!
The series of `log (1+x)` for `|x| ≤ 1/8`, for the branch near 0 of `as_if_log2p1f_cr`: the polynomial `coeffs`
of the sweeps is within `2^-39` of `log2 (1+x)` relative to the binade, and the polynomial of the C code within
`0.7*x^2/2^42` of `log (1+x)`.
-/

namespace AsIfReal.Log2p1
open Real
open AsIfReal.Erf (ev)

set_option maxRecDepth 100000

theorem ev_append (l r : List ℤ) (x : ℝ) : ev (l ++ r) x = ev l x + x^l.length*ev r x := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => rw [List.cons_append, ev, ev, ih, List.length_cons, pow_succ]; ring

theorem ev_range (n : ℕ) (φ : ℕ → ℤ) (x : ℝ) :
    ev ((List.range n).map φ) x = ∑ i ∈ Finset.range n, (φ i : ℝ)*x^i := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [List.range_succ, List.map_append, ev_append, ih, Finset.sum_range_succ, List.length_map,
      List.length_range]
    simp only [List.map_cons, List.map_nil, ev, mul_zero, add_zero]
    ring

/-- `2^200/(n*ln2)` in units of `2^-100` is `1/(n*log 2)` up to `2^-97`. -/
theorem coef_near {n : ℕ} (n1 : 1 ≤ n) :
    |((2^200/((n:ℤ)*AsIf.Logf.ln2) : ℤ) : ℝ)/2^100 - 1/(n*log 2)| ≤ 1/2^97 := by
  rw [Logf.ln2_eq]
  have L0 : (0:ℤ) < (n:ℤ)*AsIfReal.Log.ln2 := by
    have : (0:ℤ) < AsIfReal.Log.ln2 := by decide
    have : (0:ℤ) < n := by omega
    positivity
  have h1 := Int.ediv_mul_le (2^200 : ℤ) L0.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (2^200 : ℤ) L0
  generalize 2^200/((n:ℤ)*AsIfReal.Log.ln2) = q at *
  have near := abs_le.mp AsIfReal.Log.ln2_near
  have l2 := Log2.log2_low
  have c1 : (693/1000:ℝ) ≤ (AsIfReal.Log.ln2 : ℝ)/2^100 := by unfold AsIfReal.Log.ln2; norm_num
  have r1 : (q:ℝ)*(n*(AsIfReal.Log.ln2:ℝ)) ≤ 2^200 := by exact_mod_cast h1
  have r2 : (2:ℝ)^200 < ((q:ℝ)+1)*(n*(AsIfReal.Log.ln2:ℝ)) := by exact_mod_cast h2
  have N1 : (1:ℝ) ≤ n := by exact_mod_cast n1
  generalize hc : (AsIfReal.Log.ln2 : ℝ)/2^100 = c at near c1
  have e : (AsIfReal.Log.ln2 : ℝ) = c*2^100 := by rw [← hc]; field_simp
  rw [e] at r1 r2
  have c0 : 0 < c := by linarith
  have P : 0 < (n:ℝ)*c := by positivity
  have u1 : (q:ℝ)/2^100 ≤ 1/(n*c) := by
    rw [le_div_iff₀ P]; nlinarith
  have u2 : 1/(n*c) - 1/2^100 < (q:ℝ)/2^100 := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ P]; nlinarith
  have L0 : 0 < log 2 := by linarith
  have uv : |1/(n*c) - 1/(n*log 2)| ≤ 1/2^99/((693/1000)*(693/1000)) := by
    rw [show 1/(n*c) - 1/(n*log 2) = (log 2 - c)/(n*c*log 2) by field_simp, abs_div,
      abs_of_pos (mul_pos P L0)]
    have a : |log 2 - c| ≤ 1/2^99 := by rw [abs_le]; constructor <;> linarith
    have b : (693/1000:ℝ)*(693/1000) ≤ n*c*log 2 := by
      have : (693/1000:ℝ)*(693/1000) ≤ c*log 2 := by nlinarith
      nlinarith
    exact div_le_div₀ (by positivity) a (by positivity) b
  have uv := abs_le.mp uv
  rw [abs_le]
  constructor <;> nlinarith

/-- `log (1-y)` is minus the series up to `y^20`, within `|y|^21/18`, for `|y| ≤ 1/8`. -/
theorem tail20 {y : ℝ} (h : |y| ≤ 1/8) :
    |∑ i ∈ Finset.range 20, y^(i+1)/(i+1) + log (1 - y)| ≤ |y|^21/18 := by
  have s := abs_log_sub_add_sum_range_le (show |y| < 1 by linarith) 40
  have y0 := abs_nonneg y
  have p (j : ℕ) : |y|^j ≤ (1/8)^j := pow_le_pow_left₀ y0 h j
  have split : ∑ i ∈ Finset.range 40, y^(i+1)/((i:ℝ)+1) =
      ∑ i ∈ Finset.range 20, y^(i+1)/((i:ℝ)+1) + ∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21) := by
    rw [show 40 = 20 + 20 from rfl, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring_nf
  rw [split] at s
  have t : |∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21)| ≤ |y|^21/21*(8/7) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e (j : ℕ) : |y^(21+j)/((j:ℝ)+21)| ≤ |y|^21/21*(1/8)^j := by
      have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      rw [abs_div, abs_pow, abs_of_pos (by positivity : (0:ℝ) < (j:ℝ)+21), pow_add]
      calc |y|^21*|y|^j/((j:ℝ)+21) ≤ |y|^21*(1/8)^j/21 := by
            have := p j
            gcongr
            linarith
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => e j).trans ?_
    rw [← Finset.mul_sum]
    have g : ∑ j ∈ Finset.range 20, (1/8:ℝ)^j ≤ 8/7 := by norm_num [Finset.sum_range_succ]
    have : 0 ≤ |y|^21/21 := by positivity
    exact mul_le_mul_of_nonneg_left g this
  have u : |y|^(40+1)/(1-|y|) ≤ |y|^21*((1/8)^20/(7/8)) := by
    rw [show 40+1 = 21+20 from rfl, pow_add, ← mul_div_assoc]
    have : 0 ≤ |y|^21 := by positivity
    have := p 20
    gcongr
    linarith
  have q : (0:ℝ) ≤ |y|^21 := by positivity
  have v : |y|^21/21*(8/7) + |y|^21*((1/8)^20/(7/8)) ≤ |y|^21/18 := by
    have : (1:ℝ)/21*(8/7) + (1/8)^20/(7/8) ≤ 1/18 := by norm_num
    nlinarith
  have := abs_add_le (∑ i ∈ Finset.range 20, y^(i+1)/((i:ℝ)+1) + log (1 - y) +
    ∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21)) (-∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21))
  rw [abs_neg, show ∑ i ∈ Finset.range 20, y^(i+1)/((i:ℝ)+1) + log (1 - y) +
    ∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21) + -∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21) =
    ∑ i ∈ Finset.range 20, y^(i+1)/((i:ℝ)+1) + log (1 - y) by ring] at this
  rw [show ∑ i ∈ Finset.range 20, y^(i+1)/((i:ℝ)+1) + ∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21) + log (1 - y) =
    ∑ i ∈ Finset.range 20, y^(i+1)/((i:ℝ)+1) + log (1 - y) + ∑ j ∈ Finset.range 20, y^(21+j)/((j:ℝ)+21) by ring] at s
  linarith

/-- The function of the sweeps: `log2 (1+X)`, or `-log2 (1-X)` when `neg`. -/
noncomputable def F (neg : Bool) (X : ℝ) : ℝ := cond neg (-log (1-X)) (log (1+X)) / log 2

/-- The sign of the coefficient `i+1` of `coeffs`. -/
def sg (neg : Bool) (i : ℕ) : ℤ := if !neg && i % 2 = 1 then -1 else 1

theorem coeffs_eq (neg : Bool) : AsIf.Log2p1.coeffs neg =
    0 :: (List.range 20).map fun i => sg neg i * (2^200/(((i+1 : ℕ) : ℤ)*AsIf.Logf.ln2)) := rfl

theorem sg_abs (neg : Bool) (i : ℕ) : |(sg neg i : ℝ)| = 1 := by
  unfold sg; split <;> simp

/-- The series with the signs of `coeffs` is the function up to `X^21/18/log 2`. -/
theorem series_F (neg : Bool) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1/8) :
    |(log 2)⁻¹*∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/(i+1) - F neg X| ≤ (log 2)⁻¹*(X^21/18) := by
  have l2 := Log2.log2_low
  have L0 : 0 < log 2 := by linarith
  have K0 : 0 < (log 2)⁻¹ := inv_pos.mpr L0
  cases neg with
  | true =>
    have t := tail20 (y := X) (by rwa [abs_of_nonneg X0])
    rw [abs_of_nonneg X0] at t
    have e : (log 2)⁻¹*∑ i ∈ Finset.range 20, (sg true i : ℝ)*X^(i+1)/(i+1) - F true X =
        (log 2)⁻¹*(∑ i ∈ Finset.range 20, X^(i+1)/((i:ℝ)+1) + log (1 - X)) := by
      unfold F sg; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul,
        Bool.cond_true]
      ring
    rw [e, abs_mul, abs_of_pos K0]
    exact mul_le_mul_of_nonneg_left t K0.le
  | false =>
    have t := tail20 (y := -X) (by rwa [abs_neg, abs_of_nonneg X0])
    rw [abs_neg, abs_of_nonneg X0, sub_neg_eq_add] at t
    have s (i : ℕ) : (sg false i : ℝ)*X^(i+1)/((i:ℝ)+1) = -((-X)^(i+1)/((i:ℝ)+1)) := by
      rw [neg_pow]
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have o : Odd (i+1) := by rw [Nat.odd_iff]; omega
        simp only [sg, h, o.neg_one_pow, Bool.not_false, Bool.true_and]
        norm_num
        ring
      · have o : Even (i+1) := by rw [Nat.even_iff]; omega
        simp only [sg, h, o.neg_one_pow, Bool.not_false, Bool.true_and]
        norm_num
        ring
    have e : (log 2)⁻¹*∑ i ∈ Finset.range 20, (sg false i : ℝ)*X^(i+1)/(i+1) - F false X =
        -((log 2)⁻¹*(∑ i ∈ Finset.range 20, (-X)^(i+1)/((i:ℝ)+1) + log (1 + X))) := by
      rw [Finset.sum_congr rfl fun i _ => s i, Finset.sum_neg_distrib]
      unfold F; simp only [Bool.cond_false]
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos K0]
    exact mul_le_mul_of_nonneg_left t K0.le

/-- **The polynomial of the sweeps** is the function up to `X/2^96 + X^21/18/log 2`. -/
theorem sweep_near (neg : Bool) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1/8) :
    |ev (AsIf.Log2p1.coeffs neg) X/2^100 - F neg X| ≤ X/2^96 + (log 2)⁻¹*(X^21/18) := by
  have l2 := Log2.log2_low
  have L0 : 0 < log 2 := by linarith
  have S := series_F neg X0 X1
  have P : |ev (AsIf.Log2p1.coeffs neg) X/2^100 -
      (log 2)⁻¹*∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/(i+1)| ≤ X/2^96 := by
    rw [coeffs_eq, ev, ev_range, Int.cast_zero, zero_add, Finset.mul_sum, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have term (i : ℕ) : |X*(((sg neg i * (2^200/(((i+1 : ℕ) : ℤ)*AsIf.Logf.ln2)) : ℤ) : ℝ)*X^i)/2^100 -
        (log 2)⁻¹*((sg neg i : ℝ)*X^(i+1)/(i+1))| ≤ X/2^97*(1/8)^i := by
      have c := coef_near (n := i+1) (by omega)
      have i0 : (i:ℝ)+1 ≠ 0 := by positivity
      generalize (2^200/(((i+1 : ℕ) : ℤ)*AsIf.Logf.ln2) : ℤ) = q at c ⊢
      have e : X*(((sg neg i * q : ℤ) : ℝ)*X^i)/2^100 - (log 2)⁻¹*((sg neg i : ℝ)*X^(i+1)/(i+1)) =
          (sg neg i : ℝ)*X^(i+1)*((q:ℝ)/2^100 - 1/(((i+1 : ℕ) : ℝ)*log 2)) := by
        push_cast
        rw [pow_succ]
        field_simp
        ring
      rw [e, abs_mul, abs_mul, sg_abs, one_mul, abs_of_nonneg (by positivity)]
      have xi : X^i ≤ (1/8)^i := pow_le_pow_left₀ X0 X1 i
      calc X^(i+1)*|_| ≤ (X*(1/8)^i)*(1/2^97) := by
            rw [pow_succ']
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun i _ => term i).trans ?_
    rw [← Finset.mul_sum]
    have g : ∑ i ∈ Finset.range 20, (1/8:ℝ)^i ≤ 8/7 := by norm_num [Finset.sum_range_succ]
    calc X/2^97*∑ i ∈ Finset.range 20, (1/8:ℝ)^i ≤ X/2^97*(8/7) := by gcongr
      _ ≤ X/2^96 := by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have := abs_add_le (ev (AsIf.Log2p1.coeffs neg) X/2^100 -
      (log 2)⁻¹*∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/(i+1))
    ((log 2)⁻¹*∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/(i+1) - F neg X)
  rw [show ev (AsIf.Log2p1.coeffs neg) X/2^100 - (log 2)⁻¹*∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/(i+1) +
    ((log 2)⁻¹*∑ i ∈ Finset.range 20, (sg neg i : ℝ)*X^(i+1)/(i+1) - F neg X) =
    ev (AsIf.Log2p1.coeffs neg) X/2^100 - F neg X by ring] at this
  linarith

theorem inv_log2 : (log 2)⁻¹ ≤ 1000/693 := by
  have l2 := Log2.log2_low
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  norm_num at l2 ⊢; exact l2

/-- **The sweep polynomial at `m/2^g`** is the function up to `2^-(39+g)`. -/
theorem line_near (neg : Bool) {g m : ℕ} (hg : 27 ≤ g) (hm : m ≤ 2^24) :
    |ev (AsIf.Arc.lineFrom g 20 (AsIf.Log2p1.coeffs neg)) (m:ℝ)/2^(100+20*g) - F neg ((m:ℝ)/2^g)| ≤
      1/2^(39+g) := by
  have len : (AsIf.Log2p1.coeffs neg).length ≤ 20+1 := by rw [coeffs_eq]; simp
  rw [AsIfReal.Erf.ev_line g 20 _ _ len]
  obtain ⟨s, hs⟩ : ∃ s, s = 1/(2:ℝ)^g := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have e : (2:ℝ)^(g*20)*ev (AsIf.Log2p1.coeffs neg) ((m:ℝ)/2^g)/2^(100+20*g) =
      ev (AsIf.Log2p1.coeffs neg) ((m:ℝ)/2^g)/2^100 := by
    rw [show 100+20*g = 100 + g*20 by ring, pow_add]; field_simp
  rw [e]
  generalize hX : (m:ℝ)/2^g = X
  have X0 : 0 ≤ X := by rw [← hX]; positivity
  have X24 : X ≤ 2^24*s := by
    rw [← hX, hs, mul_one_div]; gcongr; exact_mod_cast hm
  have s27 : s ≤ 1/2^27 := by rw [hs]; gcongr; norm_num
  have X1 : X ≤ 1/8 := by
    have : (2:ℝ)^24*s ≤ 2^24*(1/2^27) := by gcongr
    norm_num at this; linarith
  refine (sweep_near neg X0 X1).trans ?_
  have X20 : X^20 ≤ (1/8)^20 := pow_le_pow_left₀ X0 X1 20
  have t : X^21/18 ≤ X*(1/8)^20/18 := by
    rw [show X^21 = X*X^20 by ring]; gcongr
  have K := mul_le_mul inv_log2 t (by positivity) (by norm_num)
  have r : 1/(2:ℝ)^(39+g) = s/2^39 := by rw [hs, pow_add]; field_simp
  rw [r]
  have : (1000/693:ℝ)*(X*(1/8)^20/18) = X*((1000/693)*(1/8)^20/18) := by ring
  nlinarith

/-- `F` grows. -/
theorem F_mono (neg : Bool) {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b < 1) : F neg a ≤ F neg b := by
  have L0 : 0 < log 2 := by linarith [Log2.log2_low]
  unfold F
  apply div_le_div_of_nonneg_right _ L0.le
  cases neg with
  | true => simp only [Bool.cond_true, neg_le_neg_iff]; exact log_le_log (by linarith) (by linarith)
  | false => simp only [Bool.cond_false]; exact log_le_log (by linarith) (by linarith)

/-- `F` is at least `8/9 X/log 2`. -/
theorem F_low (neg : Bool) {X : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1/8) : X*(8/9)/log 2 ≤ F neg X := by
  have L0 : 0 < log 2 := by linarith [Log2.log2_low]
  unfold F
  apply div_le_div_of_nonneg_right _ L0.le
  cases neg with
  | true =>
    simp only [Bool.cond_true]
    have := log_le_sub_one_of_pos (show 0 < 1 - X by linarith)
    linarith
  | false =>
    simp only [Bool.cond_false]
    have := one_sub_inv_le_log_of_pos (show 0 < 1 + X by linarith)
    have e : 1 - (1+X)⁻¹ = X/(1+X) := by field_simp; ring
    rw [e] at this
    have : X*(8/9) ≤ X/(1+X) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith

/-- The coefficients of the C polynomial. -/
theorem coefA1_eq : AsIf.Log2p1.coefA1 = [-316912650057057350374175801344, 253530120045645824004345298944,
    -211275100038038045932799393792, 181092942889746976935249969152, -158456325028528675187087900672,
    140850067741440263026221514752, -126765061911769533297528406016, 115240967091560114950351355904,
    -105637553167263438704488742912, 97511588265530325399473487872, -90546475492616228280888983552] := by
  decide +kernel

/-- **The polynomial of the C code**, with the pair `c3` near `1/3`, is `log (1+x)` up to `0.7*x^2/2^42`. -/
theorem cpoly_near {x : ℝ} (h : |x| ≤ 1/8) :
    |x + x^2*((Log.poly AsIf.Log2p1.coefA1 x*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2) -
      log (1+x)| ≤ x^2*(7/10/2^42) := by
  have t := tail20 (y := -x) (by rwa [abs_neg])
  rw [abs_neg, sub_neg_eq_add] at t
  have x2 : 0 ≤ x^2 := sq_nonneg x
  have p (n : ℕ) : |x|^n ≤ (1/8)^n := pow_le_pow_left₀ (abs_nonneg x) h n
  have term {c B : ℝ} (n : ℕ) (hn : 2 ≤ n) (hc : |c| ≤ B*8^(n-2)) : |c*x^n| ≤ B*x^2 := by
    have e : x^n = x^(n-2)*x^2 := by rw [← pow_add]; congr 1; omega
    rw [e, abs_mul, abs_mul, abs_pow, abs_of_nonneg x2]
    have q : |c| * |x|^(n-2) ≤ B := by
      calc |c| * |x|^(n-2) ≤ (B*8^(n-2))*(1/8)^(n-2) :=
            mul_le_mul hc (p (n-2)) (by positivity) ((abs_nonneg c).trans hc)
        _ = B := by rw [mul_assoc, ← mul_pow]; norm_num
    calc |c| * (|x|^(n-2)*x^2) = (|c| * |x|^(n-2))*x^2 := by ring
      _ ≤ B*x^2 := mul_le_mul_of_nonneg_right q x2
  have tb : |x|^21/18 ≤ (1/8)^19/18*x^2 := by
    rw [show |x|^21 = |x|^19*|x|^2 by ring, sq_abs]
    have := p 19
    rw [div_mul_eq_mul_div]; gcongr
  have expand : x + x^2*((Log.poly AsIf.Log2p1.coefA1 x*x + 237874615450993102234614290203348939946590208/2^149)*x - 1/2) +
      ∑ i ∈ Finset.range 20, (-x)^(i+1)/((i:ℝ)+1) =
      (237874615450993102234614290203348939946590208/2^149 - 1/3)*x^3 +
      (253530120045645824004345298944/2^100 - 1/5)*x^5 + (-211275100038038045932799393792/2^100 + 1/6)*x^6 +
      (181092942889746976935249969152/2^100 - 1/7)*x^7 + (140850067741440263026221514752/2^100 - 1/9)*x^9 +
      (-126765061911769533297528406016/2^100 + 1/10)*x^10 + (115240967091560114950351355904/2^100 - 1/11)*x^11 +
      (-105637553167263438704488742912/2^100 + 1/12)*x^12 + (97511588265530325399473487872/2^100 - 1/13)*x^13 +
      (-90546475492616228280888983552/2^100 + 1/14)*x^14 + (-1/15)*x^15 + (1/16)*x^16 + (-1/17)*x^17 +
      (1/18)*x^18 + (-1/19)*x^19 + (1/20)*x^20 := by
    simp only [coefA1_eq, Log.poly, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have b3 := term (c := 237874615450993102234614290203348939946590208/2^149 - 1/3) (B := 3/10^16/8) 3
    (by norm_num) (by norm_num [abs_le])
  have b5 := term (c := 253530120045645824004345298944/2^100 - 1/5) (B := 5/10^17/8^3) 5
    (by norm_num) (by norm_num [abs_le])
  have b6 := term (c := -211275100038038045932799393792/2^100 + 1/6) (B := 15/10^17/8^4) 6
    (by norm_num) (by norm_num [abs_le])
  have b7 := term (c := 181092942889746976935249969152/2^100 - 1/7) (B := 7/10^17/8^5) 7
    (by norm_num) (by norm_num [abs_le])
  have b9 := term (c := 140850067741440263026221514752/2^100 - 1/9) (B := 83/10^11/8^7) 9
    (by norm_num) (by norm_num [abs_le])
  have b10 := term (c := -126765061911769533297528406016/2^100 + 1/10) (B := 15/10^10/8^8) 10
    (by norm_num) (by norm_num [abs_le])
  have b11 := term (c := 115240967091560114950351355904/2^100 - 1/11) (B := 28/10^10/8^9) 11
    (by norm_num) (by norm_num [abs_le])
  have b12 := term (c := -105637553167263438704488742912/2^100 + 1/12) (B := 25/10^10/8^10) 12
    (by norm_num) (by norm_num [abs_le])
  have b13 := term (c := 97511588265530325399473487872/2^100 - 1/13) (B := 29/10^10/8^11) 13
    (by norm_num) (by norm_num [abs_le])
  have b14 := term (c := -90546475492616228280888983552/2^100 + 1/14) (B := 32/10^10/8^12) 14
    (by norm_num) (by norm_num [abs_le])
  have b15 := term (c := -1/15) (B := 1/15/8^13) 15 (by norm_num) (by norm_num [abs_le])
  have b16 := term (c := 1/16) (B := 1/16/8^14) 16 (by norm_num) (by norm_num [abs_le])
  have b17 := term (c := -1/17) (B := 1/17/8^15) 17 (by norm_num) (by norm_num [abs_le])
  have b18 := term (c := 1/18) (B := 1/18/8^16) 18 (by norm_num) (by norm_num [abs_le])
  have b19 := term (c := -1/19) (B := 1/19/8^17) 19 (by norm_num) (by norm_num [abs_le])
  have b20 := term (c := 1/20) (B := 1/20/8^18) 20 (by norm_num) (by norm_num [abs_le])
  have sum : (3/10^16/8 + 5/10^17/8^3 + 15/10^17/8^4 + 7/10^17/8^5 + 83/10^11/8^7 + 15/10^10/8^8 + 28/10^10/8^9 +
      25/10^10/8^10 + 29/10^10/8^11 + 32/10^10/8^12 + 1/15/8^13 + 1/16/8^14 + 1/17/8^15 + 1/18/8^16 + 1/19/8^17 +
      1/20/8^18 + (1/8)^19/18 : ℝ) ≤ 7/10/2^42 := by norm_num
  rw [abs_le] at *
  constructor <;> nlinarith [b3.1, b3.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2,
    b12.1, b12.2, b13.1, b13.2, b14.1, b14.2, b15.1, b15.2, b16.1, b16.2, b17.1, b17.2, b18.1, b18.2, b19.1, b19.2,
    b20.1, b20.2, t.1, t.2]

end AsIfReal.Log2p1
