import AsIf.Math64.Wide
import AsIfReal.Math64.AtanCore
import AsIfReal.Math64.ExpCore
import AsIfReal.Math64.TrigReduce
import AsIfReal.Math64.TrigSide
import AsIfReal.Math64.Turn

/-!
The angle of a point as a double-double, for the functions that `kernels/math64/atan_core.h` serves:

* `atan_core_spec`: the angle of `(X, Y)`, or of `(-X, Y)`, for approximations of positive `X`
  and `Y`;
* `atan_word_spec`: `arctan v` for one word;
* `atan_leg_spec`: `√(1 - v²)`, the other coordinate for `asin` and `acos`.

The relative error of an angle stays below `0.6 * 2^-67`.
-/

namespace AsIfReal.Math64.AtanPoint
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Atan2 Real
open TrigReduce (half_pi)
open TrigSide (angleOf)
open Turn (piHi piLo pi_parts)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! ## Turns -/

/-- The angle from which `arctan q` counts, and the sign of the difference. -/
noncomputable def turned (steep left : Bool) (X : ℝ) : ℝ :=
  cond steep (cond left (π/2 + X) (π/2 - X)) (cond left (π - X) X)

/-- `C + k ± (h + l)` for a constant `C + k` close to `B`. -/
theorem shift_spec {c k h l : W64} {B Y : ℝ} (fc : finite c) (fk : finite k) (fh : finite h)
    (fl : finite l) (hB : |real64 c + real64 k - B| ≤ 1/2^104) (c0 : 1.5 ≤ real64 c)
    (c1 : real64 c ≤ 4) (hk : |real64 k| ≤ 1/2^50) (hl : |real64 l| ≤ 1/2^24)
    (near : |real64 h + real64 l - Y| ≤ 0.541/2^67 * |Y|) (Y1 : |Y| ≤ 0.7864)
    (pos : 0.784 ≤ B + Y) :
    let s := asif_m64_fast_two_sum c h
    Approx (1/2^53) (0.56/2^67) (asif_m64_fast_two_sum s.hi (dadd s.lo (dadd k l))) (B + Y) := by
  have big : (8:ℝ) ≤ 2^1020 := by
    calc (8:ℝ) = 2^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by norm_num)
  have big' : (8:ℝ) ≤ 2^1023 := big.trans (pow_le_pow_right₀ one_le_two (by norm_num))
  have near' : |real64 h + real64 l - Y| ≤ 1/2^60 := near.trans (by
    calc 0.541/2^67 * |Y| ≤ 0.541/2^67 * 0.7864 := by gcongr
      _ ≤ _ := by norm_num)
  have n := abs_le.mp near'
  have y := abs_le.mp Y1
  have ll := abs_le.mp hl
  have kk := abs_le.mp hk
  have t60 : (1:ℝ)/2^60 ≤ 0.0001 := by norm_num
  have t24 : (1:ℝ)/2^24 ≤ 0.0001 := by norm_num
  have t50 : (1:ℝ)/2^50 ≤ 0.0001 := by norm_num
  have h1 : |real64 h| ≤ 0.79 := by
    rw [abs_le]; constructor <;> linarith [n.1, n.2, y.1, y.2, ll.1, ll.2]
  have hh := abs_le.mp h1
  have c2 : |real64 c| ≤ 4 := by rw [abs_of_pos (by linarith)]; exact c1
  obtain ⟨fs, -, sum, low⟩ := fast_two_sum fc fh (by linarith) (by linarith)
    (.inl (by rw [abs_of_pos (by linarith : (0:ℝ) < real64 c)]; linarith))
  dsimp only
  generalize asif_m64_fast_two_sum c h = s at *
  unfold realDD at sum
  have low : |real64 s.lo| ≤ 1/2^50 := low.trans (by
    have : |real64 c + real64 h| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ (8:ℝ)/2^53 := by gcongr
      _ = _ := by norm_num)
  have sl := abs_le.mp low
  obtain ⟨f1, e1⟩ := dadd_spec fk fl (by
    refine le_trans ?_ big'
    rw [abs_le]; constructor <;> linarith)
  have b1 : |real64 k + real64 l| ≤ 1/2^23 := by
    rw [abs_le]
    constructor <;> linarith [show (1:ℝ)/2^50 + 1/2^24 ≤ 1/2^23 by norm_num]
  have e1 : |real64 (dadd k l) - (real64 k + real64 l)| ≤ 1/2^76 := e1.trans (by
    calc _ ≤ (1/2^23 : ℝ)/2^53 := by gcongr
      _ = _ := by norm_num)
  generalize dadd k l = u at *
  have u1 : |real64 u| ≤ 1/2^22 := size_of e1 b1 (by norm_num)
  have uu := abs_le.mp u1
  have t22 : (1:ℝ)/2^22 ≤ 0.0001 := by norm_num
  obtain ⟨f2, e2⟩ := dadd_spec fs.2 f1 (by
    refine le_trans ?_ big'
    rw [abs_le]; constructor <;> linarith)
  have b2 : |real64 s.lo + real64 u| ≤ 1/2^21 := by
    rw [abs_le]
    constructor <;> linarith [show (1:ℝ)/2^50 + 1/2^22 ≤ 1/2^21 by norm_num]
  have e2 : |real64 (dadd s.lo u) - (real64 s.lo + real64 u)| ≤ 1/2^74 := e2.trans (by
    calc _ ≤ (1/2^21 : ℝ)/2^53 := by gcongr
      _ = _ := by norm_num)
  generalize dadd s.lo u = m at *
  have m1 : |real64 m| ≤ 1/2^20 := size_of e2 b2 (by norm_num)
  have mm := abs_le.mp m1
  have t20 : (1:ℝ)/2^20 ≤ 0.0001 := by norm_num
  have sh : 0.7 ≤ real64 s.hi := by linarith
  have sh' : real64 s.hi ≤ 5 := by linarith
  have h4 : |real64 s.hi| ≤ 2^1020 := by rw [abs_of_pos (by linarith)]; linarith
  have h5 : |real64 m| ≤ 2^1020 := by linarith
  have o : |real64 m| ≤ |real64 s.hi| := by
    rw [abs_of_pos (by linarith : (0:ℝ) < real64 s.hi)]; linarith
  refine ⟨fast_two_sum_low fs.1 f2 h4 h5 (.inl o), ?_⟩
  obtain ⟨-, -, last, -⟩ := fast_two_sum fs.1 f2 h4 h5 (.inl o)
  rw [last, abs_of_pos (by linarith : 0 < B + Y)]
  -- The errors, and `|Y| ≤ 1.0031 (B + Y)`.
  have total : |real64 s.hi + real64 m - (B + Y)| ≤
      0.541/2^67 * |Y| + 1/2^104 + 1/2^76 + 1/2^74 := by
    have a1 := abs_le.mp near
    have a2 := abs_le.mp e1
    have a3 := abs_le.mp e2
    have a4 := abs_le.mp hB
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  refine total.trans ?_
  calc 0.541/2^67 * |Y| + 1/2^104 + 1/2^76 + 1/2^74 ≤
      0.541/2^67 * 0.7864 + 1/2^104 + 1/2^76 + 1/2^74 := by gcongr
    _ ≤ 0.56/2^67 * 0.784 := by norm_num
    _ ≤ _ := by gcongr

theorem turn_spec {a : Sdd} {X : ℝ} (h : Approx (1/2^16) (0.541/2^67) a X)
    (low : |real64 a.lo| ≤ 1/2^24) (X0 : 0 < X) (X1 : X ≤ 0.7864) (steep left : Bool) :
    Approx (1/2^53) (0.56/2^67) (asif_m64_atan_turn a (bit steep) (bit left))
      (turned steep left X) := by
  obtain ⟨⟨⟨fh, fl⟩, lw⟩, near⟩ := h
  have near : |real64 a.hi + real64 a.lo - X| ≤ 0.541/2^67 * |X| := near
  have minus : |real64 (dneg a.hi) + real64 (dneg a.lo) - -X| ≤ 0.541/2^67 * |-X| := by
    rw [real64_dneg, real64_dneg, abs_neg X,
      show -real64 a.hi + -real64 a.lo - -X = -(real64 a.hi + real64 a.lo - X) by ring, abs_neg]
    exact near
  have low' : |real64 (dneg a.lo)| ≤ 1/2^24 := by rw [real64_dneg, abs_neg]; exact low
  have X2 : |X| ≤ 0.7864 := by rw [abs_of_pos X0]; exact X1
  have X3 : |-X| ≤ 0.7864 := by rw [abs_neg]; exact X2
  have p0 := pi_gt_d4
  have p1 := pi_lt_d4
  obtain ⟨⟨fc2, fk2⟩, c20, c21, k20, k21, e2⟩ := half_pi
  have fc1 := piHi
  have fk1 := piLo
  have e1 : |real64 0x400921fb54442d18#64 + real64 0x3ca1a62633145c07#64 - π| ≤ 1/2^104 := by
    rw [fc1.2, fk1.2, abs_sub_comm]
    exact pi_parts.trans (by norm_num)
  have e2 : |real64 0x3ff921fb54442d18#64 + real64 0x3c91a62633145c07#64 - π/2| ≤ 1/2^104 :=
    e2.trans (by norm_num)
  have k1 : |real64 0x3ca1a62633145c07#64| ≤ 1/2^50 := by rw [fk1.2]; norm_num [abs_le]
  have k2 : |real64 0x3c91a62633145c07#64| ≤ 1/2^50 := by
    rw [abs_of_nonneg k20]; exact k21.trans (by norm_num)
  have c10 : 1.5 ≤ real64 0x400921fb54442d18#64 := by rw [fc1.2]; norm_num
  have c11 : real64 0x400921fb54442d18#64 ≤ 4 := by rw [fc1.2]; norm_num
  cases steep <;> cases left
  · -- The angle itself.
    show Approx _ _ (asif_m64_fast_two_sum (asif_m64_fast_two_sum 0x0000000000000000#64 a.hi).hi
      (dadd (asif_m64_fast_two_sum 0x0000000000000000#64 a.hi).lo
        (dadd 0x0000000000000000#64 a.lo))) X
    have t24 : (1:ℝ)/2^24 ≤ 0.0001 := by norm_num
    have n := abs_le.mp near
    have ll := abs_le.mp low
    have small : 0.541/2^67 * |X| ≤ 0.0001 := by
      calc 0.541/2^67 * |X| ≤ 0.541/2^67 * 0.7864 := by gcongr
        _ ≤ _ := by norm_num
    have hb : |real64 a.hi| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [n.1, n.2, ll.1, ll.2]
    have top : (1:ℝ) ≤ 2^1020 := one_le_pow₀ one_le_two
    obtain ⟨fo, eo⟩ := AtanCore.add_zero_left finite_zero real64_zero fl
    obtain ⟨fs, hs, ls⟩ := AtanCore.fast_zero (v := real64 a.hi) finite_zero fh
      (by rw [real64_zero, abs_zero]; positivity) (hb.trans top) (.inr real64_zero)
      (.inr ⟨real64_zero, rfl⟩)
    generalize asif_m64_fast_two_sum 0x0000000000000000#64 a.hi = s at *
    generalize dadd 0x0000000000000000#64 a.lo = o at *
    obtain ⟨fm, em⟩ := AtanCore.add_zero_left fs.2 ls fo
    rw [eo] at em
    generalize dadd s.lo o = m at *
    have h4 : |real64 s.hi| ≤ 2^1020 := by rw [hs]; exact hb.trans top
    have h5 : |real64 m| ≤ 2^1020 := by
      rw [em]; exact low.trans ((by norm_num : (1:ℝ)/2^24 ≤ 1).trans top)
    have o : |real64 m| ≤ |real64 s.hi| := by
      rw [em, hs]
      refine lw.trans ?_
      calc 1/2^16 * |real64 a.hi| ≤ 1 * |real64 a.hi| := by gcongr; norm_num
        _ = _ := one_mul _
    refine ⟨fast_two_sum_low fs.1 fm h4 h5 (.inl o), ?_⟩
    obtain ⟨-, -, last, -⟩ := fast_two_sum fs.1 fm h4 h5 (.inl o)
    rw [last, hs, em]
    exact near.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  · have k := shift_spec fc1.1 fk1.1 (finite_dneg.mpr fh) (finite_dneg.mpr fl) e1 c10 c11 k1 low'
      minus X3 (by linarith)
    rw [← sub_eq_add_neg] at k
    exact k
  · have k := shift_spec fc2 fk2 (finite_dneg.mpr fh) (finite_dneg.mpr fl) e2 (by linarith)
      (by linarith) k2 low' minus X3 (by linarith)
    rw [← sub_eq_add_neg] at k
    exact k
  · have k := shift_spec fc2 fk2 fh fl e2 (by linarith) (by linarith) k2 low near X2
      (by linarith)
    exact k

/-! ## The angle from a quotient -/

/-- For numbers up to 1.1 the arctangent is more than half of its argument. -/
theorem half_le {Q : ℝ} (h0 : 0 < Q) (h1 : Q ≤ 1.1) : Q/2 ≤ arctan Q := by
  have s : sin (arctan Q) ≤ arctan Q := sin_le (arctan_pos.mpr h0).le
  rw [sin_arctan] at s
  refine le_trans ?_ s
  have r : √(1 + Q^2) ≤ 2 := by
    rw [sqrt_le_left (by norm_num)]
    nlinarith
  exact div_le_div_of_nonneg_left h0.le (by positivity) r

/-- The angle of a quotient that is known within a part `2^-85` of it. -/
theorem quotient_spec {q : Sdd} {Q E κ : ℝ} (h : Approx κ E q Q) (κ1 : κ ≤ 1/2^50)
    (E1 : E ≤ 1/2^85) (q0 : 1/2^64 ≤ Q) (q1 : Q ≤ 1 + 1/2^12) (steep left : Bool) :
    Approx (1/2^53) (0.56/2^67) (asif_m64_atan_turn (asif_m64_atan_unit q) (bit steep) (bit left))
      (turned steep left (arctan Q)) := by
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) q0
  have Q1 : Q ≤ 1.1 := q1.trans (by norm_num)
  obtain ⟨b1, b2⟩ := h.hi (κ1.trans (by norm_num)) (E1.trans (by norm_num))
  obtain ⟨⟨fq, lw⟩, near⟩ := h
  rw [abs_of_pos Q0] at b1 b2 near
  have near : |realDD q - Q| ≤ 1/2^85 * Q :=
    near.trans (mul_le_mul_of_nonneg_right E1 Q0.le)
  have hi0 : 0 < real64 q.hi := by
    by_contra c
    push Not at c
    rw [abs_of_nonpos c] at b1 lw
    have l := (abs_le.mp lw).2
    have n := (abs_le.mp near).1
    unfold realDD at n
    have k : κ * -real64 q.hi ≤ 1/2^50 * -real64 q.hi :=
      mul_le_mul_of_nonneg_right κ1 (by linarith)
    have k1 : (1:ℝ)/2^85 * Q ≤ 1/2 * Q := mul_le_mul_of_nonneg_right (by norm_num) Q0.le
    have k2 : (1:ℝ)/2^50 * -real64 q.hi ≤ 1 * -real64 q.hi :=
      mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    linarith
  rw [abs_of_pos hi0] at b1 b2 lw
  obtain ⟨unit, low⟩ := AtanCore.unit_spec fq
    (by
      refine le_trans ?_ b1
      calc (1:ℝ)/2^70 ≤ (1 - 1/2^18) * (1/2^64) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left q0 (by norm_num))
    (by
      refine b2.trans ?_
      calc (1 + 1/2^18) * Q ≤ (1 + 1/2^18) * (1 + 1/2^12) := by gcongr
        _ ≤ _ := by norm_num)
    (lw.trans (by
      calc κ * real64 q.hi ≤ 1/2^50 * real64 q.hi := by gcongr
        _ = _ := by ring))
  have at0 : 0 < arctan Q := arctan_pos.mpr Q0
  have step := (lipschitz (realDD q) Q).trans near
  have whole := unit.trans (δ := 1/2^84) (E := 0.541/2^67) (step.trans (by
    rw [abs_of_pos at0]
    calc 1/2^85 * Q = 1/2^84 * (Q/2) := by ring
      _ ≤ _ := by gcongr; exact half_le Q0 Q1)) (by norm_num) (by norm_num)
  refine turn_spec whole low at0 ?_ steep left
  have k := (abs_le.mp (lipschitz Q 1)).2
  rw [arctan_one] at k
  have m : |Q - 1| ≤ 1 + 1/2^12 - 1 ∨ Q ≤ 1 := by
    rcases le_total Q 1 with h | h
    · exact .inr h
    · exact .inl (by rw [abs_of_nonneg (by linarith)]; linarith)
  have p1 := pi_lt_d4
  rcases m with m | m
  · linarith [show (1:ℝ) + 1/2^12 - 1 ≤ 0.0003 by norm_num]
  · have := arctan_strictMono.monotone m
    rw [arctan_one] at this
    linarith

/-- The angle from the quotient of the smaller coordinate by the larger one. -/
theorem turned_eq {X Y : ℝ} (X0 : 0 < X) (Y0 : 0 < Y) (steep left : Bool) :
    turned steep left (arctan (cond steep (X/Y) (Y/X))) = angleOf left Y X := by
  cases steep
  · cases left <;> rfl
  · have k := arctan_inv_of_pos (div_pos Y0 X0)
    rw [inv_div] at k
    cases left
    · show π/2 - arctan (X/Y) = arctan (Y/X)
      rw [k]; ring
    · show π/2 + arctan (X/Y) = π - arctan (Y/X)
      rw [k]; ring

/-- **The angle of a point**, or of its reflection at the vertical axis. -/
theorem _root_.AsIfReal.Math64.atan_core_spec {y x : Sdd} {Y X κ δ : ℝ} (hy : Approx κ δ y Y)
    (hx : Approx κ δ x X) (κ1 : κ ≤ 1/2^52) (δ1 : δ ≤ 1/2^90) (Y0 : 0 < Y) (X0 : 0 < X)
    (ry : Mid Y) (rx : Mid X) (lo : X ≤ 2^64*Y) (hi : Y ≤ 2^64*X) (l : Bool) :
    Approx (1/2^53) (6/10/2^67) (asif_m64_atan_core y x (bit l)) (angleOf l Y X) := by
  have κ2 : κ ≤ 1/2^30 := κ1.trans (by norm_num)
  have δ2 : δ ≤ 1/2^20 := δ1.trans (by norm_num)
  have κ3 : κ ≤ 1/2^20 := κ1.trans (by norm_num)
  obtain ⟨κ0, δ0, -, -⟩ := DdOps.operand hy ry κ3 δ2
  obtain ⟨yl, yh⟩ := hy.hi κ3 δ2
  obtain ⟨xl, xh⟩ := hx.hi κ3 δ2
  rw [abs_of_pos Y0] at yl yh
  rw [abs_of_pos X0] at xl xh
  have k : (1+1/2^20)*(1/2^53 + κ + κ) ≤ 1/2^50 := by
    calc (1+1/2^20)*(1/2^53 + κ + κ) ≤ (1+1/2^20)*(1/2^53 + 1/2^52 + 1/2^52) := by gcongr
      _ ≤ _ := by norm_num
  have e : (1+δ)*(1 + (1+1/2^20)*((1/2^53 + κ + κ)*(2/2^53 + κ) + (1/2^53 + κ)/2^53)) ≤
      (1+1/2^85)*(1-δ) := by
    calc (1+δ)*(1 + (1+1/2^20)*((1/2^53 + κ + κ)*(2/2^53 + κ) + (1/2^53 + κ)/2^53)) ≤
        (1+1/2^90)*(1 + (1+1/2^20)*((1/2^53 + 1/2^52 + 1/2^52)*(2/2^53 + 1/2^52) +
          (1/2^53 + 1/2^52)/2^53)) := by gcongr
      _ ≤ (1+1/2^85)*(1-1/2^90) := by norm_num
      _ ≤ _ := by gcongr
  -- The high words are positive.
  have pos {z : Sdd} {Z : ℝ} (h : Approx κ δ z Z) (Z0 : 0 < Z) : 0 < real64 z.hi := by
    by_contra c
    push Not at c
    have lw := h.low.2
    have n := (abs_le.mp h.near).1
    rw [abs_of_nonpos c] at lw
    rw [abs_of_pos Z0] at n
    have l := (abs_le.mp lw).2
    unfold realDD at n
    have k1 : κ * -real64 z.hi ≤ 1 * -real64 z.hi :=
      mul_le_mul_of_nonneg_right (κ1.trans (by norm_num)) (by linarith)
    have k2 : δ * Z ≤ 1/2 * Z := mul_le_mul_of_nonneg_right (δ1.trans (by norm_num)) Z0.le
    linarith
  rw [abs_of_pos (pos hy Y0)] at yl yh
  rw [abs_of_pos (pos hx X0)] at xl xh
  have cut := dlt_iff hx.low.1.1 hy.low.1.1
  unfold asif_m64_atan_core
  dsimp only
  rw [show ((bit (dlt x.hi y.hi) != 0#32) = dlt x.hi y.hi) from bit_ne _]
  -- From the order of the high words to the order of the numbers.
  have order {A B a b : ℝ} (a1 : (1-1/2^18)*A ≤ a) (b1 : b ≤ (1+1/2^18)*B) (ab : a ≤ b)
      (B0 : 0 < B) : A/B ≤ 1 + 1/2^12 := by
    rw [div_le_iff₀ B0]
    have h : (1-1/2^18)*A ≤ (1-1/2^18)*((1+1/2^12)*B) := by
      refine (a1.trans (ab.trans b1)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) B0.le
    exact le_of_mul_le_mul_left h (by norm_num)
  have least {A B : ℝ} (B0 : 0 < B) (h : B ≤ 2^64*A) : 1/2^64 ≤ A/B := by
    rw [le_div_iff₀ B0, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm A]
    exact h
  rw [← turned_eq X0 Y0 (dlt x.hi y.hi) l]
  generalize dlt x.hi y.hi = steep at *
  have fine : 0.56/2^67 ≤ (6/10/2^67 : ℝ) := by norm_num
  cases steep
  · have h : real64 y.hi ≤ real64 x.hi := by
      by_contra c
      push Not at c
      exact absurd (cut.mpr c) (by decide)
    exact (quotient_spec (hy.div hx ry rx κ2 κ2 δ2 δ2 k e) le_rfl le_rfl (least X0 lo)
      (order yl xh h X0) false l).mono le_rfl fine
  · exact (quotient_spec (hx.div hy rx ry κ2 κ2 δ2 δ2 k e) le_rfl le_rfl (least Y0 hi)
      (order xl yh (cut.mp rfl).le Y0) true l).mono le_rfl fine

/-! ## One word -/

theorem one_word : finite 0x3ff0000000000000#64 ∧ real64 0x3ff0000000000000#64 = 1 := by
  refine ⟨by unfold finite; decide, ?_⟩
  rw [ExpCore.const (m := 1) (k := 1074) (n := 0) (by decide +kernel) rfl]
  norm_num

/-- **The arctangent of a word**, for the arguments whose arctangent is not the argument itself. -/
theorem _root_.AsIfReal.Math64.atan_word_spec {v : W64} (fv : finite v) (lo : 1/2^36 ≤ real64 v)
    (hi : real64 v ≤ 2^56) :
    Approx (1/2^53) (6/10/2^67) (asif_m64_atan_word v) (arctan (real64 v)) := by
  have v0 : 0 < real64 v := lt_of_lt_of_le (by positivity) lo
  have hx := Approx.word fv
  have h1 := Approx.word one_word.1
  rw [one_word.2] at h1
  have r1 : Mid 1 := by
    unfold Mid
    rw [abs_one]
    exact ⟨(div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two), one_le_pow₀ one_le_two⟩
  have rv : Mid (real64 v) := by
    unfold Mid
    rw [abs_of_pos v0]
    refine ⟨le_trans ?_ lo, hi.trans (pow_le_pow_right₀ one_le_two (by norm_num))⟩
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have cut := dlt_iff one_word.1 fv
  rw [one_word.2] at cut
  have eq := turned_eq one_pos v0 (dlt 0x3ff0000000000000#64 v) false
  rw [show angleOf false (real64 v) 1 = arctan (real64 v) by
    show arctan (real64 v/1) = _; rw [div_one]] at eq
  rw [← eq]
  unfold asif_m64_atan_word
  dsimp only
  rw [show ((bit (dlt 0x3ff0000000000000#64 v) != 0#32) = dlt 0x3ff0000000000000#64 v)
    from bit_ne _]
  generalize dlt 0x3ff0000000000000#64 v = steep at *
  have fine : 0.56/2^67 ≤ (6/10/2^67 : ℝ) := by norm_num
  cases steep
  · have h : real64 v ≤ 1 := by
      by_contra c
      push Not at c
      exact absurd (cut.mpr c) (by decide)
    refine (quotient_spec (Q := real64 v/1) (κ := 0) (E := 0) (by rw [div_one]; exact hx)
      (by positivity) (by positivity) ?_ ?_ false false).mono le_rfl fine
    · rw [div_one]; exact le_trans (by norm_num) lo
    · rw [div_one]; linarith [show (0:ℝ) ≤ 1/2^12 by positivity]
  · have h : 1 < real64 v := cut.mp rfl
    refine (quotient_spec (h1.div hx r1 rv (by positivity) (by positivity) (by positivity)
      (by positivity) (show _ ≤ 1/2^50 by norm_num) (show _ ≤ (1 + 1/2^85)*(1 - 0) by norm_num))
      le_rfl le_rfl ?_ ?_ true false).mono le_rfl fine
    · rw [le_div_iff₀ v0]
      calc 1/2^64 * real64 v ≤ 1/2^64 * 2^56 := by gcongr
        _ ≤ _ := by norm_num
    · refine ((div_le_one v0).mpr h.le).trans ?_
      linarith [show (0:ℝ) ≤ 1/2^12 by positivity]

/-- The word before 1. -/
theorem before_one : finite 0x3fefffffffffffff#64 ∧
    real64 0x3fefffffffffffff#64 = 1 - 1/2^53 := by
  refine ⟨by unfold finite; decide, ?_⟩
  rw [ExpCore.const (m := 0x1fffffffffffff) (k := 1021) (n := 53) (by decide +kernel) rfl]
  norm_num

/-- A word below 1 is at most the word before 1. -/
theorem below_one {v : W64} (h : real64 v < 1) : real64 v ≤ 1 - 1/2^53 := by
  rcases le_total (real64 v) 0 with n | p
  · exact n.trans (by norm_num)
  obtain ⟨code, -⟩ := real64_code v
  rw [abs_of_nonneg p] at code
  have one := real64_pos (w := 0x3ff0000000000000#64) (by decide)
  have less := real64_pos (w := 0x3fefffffffffffff#64) (by decide)
  rw [one_word.2] at one
  rw [before_one.2] at less
  rw [less, code]
  refine point_le ?_
  by_contra c
  have : (0x3ff0000000000000#64).toNat ≤ v.toNat % 2^63 := by
    rw [show (0x3fefffffffffffff#64).toNat = 0x3fefffffffffffff from rfl] at c
    rw [show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
    omega
  have := point_le (f := .binary64) this
  rw [← one, ← code] at this
  linarith

/-- The last sum of `1 - v²`, for the pairs `s` of `1 - p.hi` and `p` of `v²`. -/
theorem last_sum {s p : Sdd} {X δ : ℝ} (fs : finite s.hi) (sum : real64 s.hi + real64 s.lo =
    1 - real64 p.hi) (XP : X = 1 - (real64 p.hi + real64 p.lo)) (X0 : 0 < X)
    (d : finite (dsub s.lo p.lo))
    (e : |real64 (dsub s.lo p.lo) - (real64 s.lo - real64 p.lo)| ≤ δ) (k : δ ≤ 1/2^103 * X)
    (o : |real64 (dsub s.lo p.lo)| ≤ |real64 s.hi|) (m : |real64 s.hi| ≤ 2) :
    Approx (1/2^53) (1/2^103) (asif_m64_fast_two_sum s.hi (dsub s.lo p.lo)) X := by
  have big : (2:ℝ) ≤ 2^1020 := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ 1020 by norm_num)
  generalize dsub s.lo p.lo = w at *
  refine ⟨fast_two_sum_low fs d (m.trans big) ((o.trans m).trans big) (.inl o), ?_⟩
  obtain ⟨-, -, total, -⟩ := fast_two_sum fs d (m.trans big) ((o.trans m).trans big) (.inl o)
  rw [total, abs_of_pos X0]
  refine le_trans (le_of_eq ?_) (e.trans k)
  congr 1
  rw [XP]
  linarith

/-- The exact case: `1 - h` has no rounding error for `1/2 ≤ h < 1`. -/
theorem last_exact {s p : Sdd} {X : ℝ} (fs : finiteDD s) (fp : finiteDD p)
    (rs : Rounded64 (1 - real64 p.hi) s.hi) (sum : real64 s.hi + real64 s.lo = 1 - real64 p.hi)
    (XP : X = 1 - (real64 p.hi + real64 p.lo)) (X0 : 0 < X) (half : 1/2 ≤ real64 p.hi)
    (D0 : 1/2^53 ≤ 1 - real64 p.hi) (lp : |real64 p.lo| ≤ 1/2^53) :
    Approx (1/2^53) (1/2^103) (asif_m64_fast_two_sum s.hi (dsub s.lo p.lo)) X := by
  have D1 : 0 < 1 - real64 p.hi := lt_of_lt_of_le (by positivity) D0
  obtain ⟨fd, ed⟩ := dsub_exact one_word.1 fp.1
    (by rw [one_word.2, abs_one, abs_of_pos D1]; linarith)
    (by rw [one_word.2, abs_of_pos D1, abs_of_pos (by linarith)]; linarith)
  rw [one_word.2] at ed
  have es : real64 s.hi = 1 - real64 p.hi := (rs.exact fd ed.symm).2
  have zl : real64 s.lo = 0 := by linarith
  have rd := dsub_rounded fs.2 fp.2
  rw [zl, zero_sub] at rd
  obtain ⟨f, e⟩ := rd.exact (finite_dneg.mpr fp.2) (real64_dneg _).symm
  refine last_sum (δ := 0) fs.1 sum XP X0 f (by rw [e, zl]; simp) (by positivity) ?_ ?_
  · rw [e, abs_neg, es, abs_of_pos D1]; exact lp.trans D0
  · rw [es, abs_of_pos D1]; linarith

/-- The other case: the errors are small against `1 - h > 1/2`. -/
theorem last_near {s p : Sdd} {X : ℝ} (fs : finiteDD s) (fp : finiteDD p)
    (sum : real64 s.hi + real64 s.lo = 1 - real64 p.hi)
    (XP : X = 1 - (real64 p.hi + real64 p.lo)) (h0 : 0 ≤ real64 p.hi) (half : real64 p.hi ≤ 1/2)
    (ls : |real64 s.lo| ≤ 1/2^53) (lp : |real64 p.lo| ≤ 1/2^53) :
    Approx (1/2^53) (1/2^103) (asif_m64_fast_two_sum s.hi (dsub s.lo p.lo)) X := by
  have ll := abs_le.mp lp
  have sl := abs_le.mp ls
  have small : (1:ℝ)/2^53 ≤ 1/1000 := by norm_num
  have b : |real64 s.lo - real64 p.lo| ≤ 1/2^52 := by
    rw [abs_le]
    constructor <;> linarith [show (1:ℝ)/2^53 + 1/2^53 = 1/2^52 by norm_num]
  have one : (1:ℝ) ≤ 2^1023 := one_le_pow₀ one_le_two
  obtain ⟨f, e⟩ := dsub_spec fs.2 fp.2 ((b.trans (by norm_num)).trans one)
  have e := e.trans (show |real64 s.lo - real64 p.lo|/2^53 ≤ 1/2^105 by
    calc _ ≤ (1/2^52 : ℝ)/2^53 := by gcongr
      _ = _ := by norm_num)
  have sh : 1/4 ≤ real64 s.hi := by linarith
  have sh' : real64 s.hi ≤ 2 := by linarith
  have X4 : 1/4 ≤ X := by rw [XP]; linarith
  refine last_sum fs.1 sum XP (by linarith) f e ?_ ?_ ?_
  · calc (1:ℝ)/2^105 = 1/2^103 * (1/4) := by norm_num
      _ ≤ _ := by gcongr
  · rw [abs_of_pos (by linarith : 0 < real64 s.hi)]
    have w : |real64 (dsub s.lo p.lo)| ≤ 1/4 := size_of e b (by norm_num)
    exact w.trans sh
  · rw [abs_of_pos (by linarith : 0 < real64 s.hi)]; exact sh'

/-- `1 - v²` as a double-double. The difference is exact when it cancels. -/
theorem rest_spec {v : W64} (fv : finite v) (lo : 1/2^56 ≤ real64 v) (hi : real64 v < 1) :
    let p := asif_m64_two_prod v v
    let s := asif_m64_fast_two_sum 0x3ff0000000000000#64 (dneg p.hi)
    Approx (1/2^53) (1/2^103) (asif_m64_fast_two_sum s.hi (dsub s.lo p.lo)) (1 - real64 v^2) ∧
      1/2^53 ≤ 1 - real64 v^2 := by
  have v0 : 0 < real64 v := lt_of_lt_of_le (by positivity) lo
  have v1 := below_one hi
  obtain ⟨P, hP⟩ : ∃ P, P = real64 v * real64 v := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have P1 : P ≤ 1 - 1/2^53 := by
    rw [hP]
    calc real64 v * real64 v ≤ (1 - 1/2^53) * 1 := by gcongr
      _ = _ := mul_one _
  have t53 : (0:ℝ) < 1/2^53 := by positivity
  have top {x : ℝ} (h : |x| ≤ 2) : |x| ≤ 2^1020 :=
    h.trans (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ 1020 by norm_num))
  have top3 {x : ℝ} (h : |x| ≤ 2) : |x| ≤ 2^1023 :=
    (top h).trans (pow_le_pow_right₀ one_le_two (by norm_num))
  have aP : |real64 v * real64 v| = P := by rw [← hP, abs_of_pos P0]
  obtain ⟨fp, hp, sp, lp⟩ := two_prod_exact fv fv (top3 (by rw [aP]; linarith)) (.inl (by
    rw [aP, hP]
    calc (2:ℝ)^(-969:ℤ) ≤ 2^(-112:ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      _ = 1/2^56 * (1/2^56) := by norm_num
      _ ≤ _ := by gcongr))
  have rp := dmul_rounded fv fv
  rw [← hp, ← hP] at rp
  rw [aP] at lp
  rw [← hP] at sp
  have hi1 : real64 (asif_m64_two_prod v v).hi ≤ 1 - 1/2^53 := by
    rw [← before_one.2]
    exact rp.le_word before_one.1 (by rw [before_one.2]; exact P1)
  have hi0 : 0 ≤ real64 (asif_m64_two_prod v v).hi := by
    have := rp.word_le finite_zero (by rw [real64_zero]; exact P0.le)
    rwa [real64_zero] at this
  unfold realDD at sp
  dsimp only
  generalize asif_m64_two_prod v v = p at *
  have lp : |real64 p.lo| ≤ 1/2^53 := lp.trans (by gcongr; linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = 1 - real64 v^2 := ⟨_, rfl⟩
  have XP : X = 1 - P := by rw [hX, hP]; ring
  rw [← hX]
  have X1 : 1/2^53 ≤ X := by rw [XP]; linarith
  refine ⟨?_, X1⟩
  have X0 : 0 < X := t53.trans_le X1
  have nh : real64 (dneg p.hi) = -real64 p.hi := real64_dneg _
  have fn : finite (dneg p.hi) := finite_dneg.mpr fp.1
  have b1 : |real64 0x3ff0000000000000#64| ≤ 2^1020 :=
    top (by rw [one_word.2]; norm_num)
  have b2 : |real64 (dneg p.hi)| ≤ 2^1020 :=
    top (by rw [nh, abs_neg, abs_of_nonneg hi0]; linarith)
  have o1 : |real64 (dneg p.hi)| ≤ |real64 0x3ff0000000000000#64| := by
    rw [nh, abs_neg, abs_of_nonneg hi0, one_word.2, abs_one]; linarith
  obtain ⟨fs, hs, ss, ls⟩ := fast_two_sum one_word.1 fn b1 b2 (.inl o1)
  have rs := dadd_rounded one_word.1 fn
  rw [← hs, one_word.2, nh, ← sub_eq_add_neg] at rs
  rw [one_word.2, nh, ← sub_eq_add_neg] at ss ls
  unfold realDD at ss
  generalize asif_m64_fast_two_sum 0x3ff0000000000000#64 (dneg p.hi) = s at *
  have D0 : 1/2^53 ≤ 1 - real64 p.hi := by linarith
  have XP : X = 1 - (real64 p.hi + real64 p.lo) := by rw [XP, sp]
  rcases le_total (1/2) (real64 p.hi) with half | half
  · exact last_exact fs fp rs ss XP X0 half D0 lp
  · refine last_near fs fp ss XP hi0 half (ls.trans ?_) lp
    rw [abs_of_pos (t53.trans_le D0)]
    gcongr
    linarith

/-- **The other coordinate** of the point at the height `v` of the unit circle. -/
theorem _root_.AsIfReal.Math64.atan_leg_spec {v : W64} (fv : finite v) (lo : 1/2^56 ≤ real64 v)
    (hi : real64 v < 1) :
    Approx (1/2^52) (1/2^90) (asif_m64_atan_leg v) (√(1 - real64 v^2)) := by
  obtain ⟨h, X1⟩ := rest_spec fv lo hi
  have X0 : 0 < 1 - real64 v^2 := lt_of_lt_of_le (by positivity) X1
  have r : Mid (1 - real64 v^2) := by
    unfold Mid
    rw [abs_of_pos X0]
    constructor
    · refine le_trans ?_ X1
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
    · have : (1:ℝ) ≤ 2^400 := one_le_pow₀ one_le_two
      linarith [sq_nonneg (real64 v)]
  exact h.sqrt X0 r (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end AsIfReal.Math64.AtanPoint
