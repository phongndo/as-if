import AsIf.Math64.Wide
import AsIfReal.Math64.AtanCore
import AsIfReal.Math64.TrigReduce
import AsIfReal.Math64.TrigSide
import AsIfReal.Math64.Turn

/-!
The angle of a point as a double-double, for the functions that `kernels/math64/atan_core.h` serves:

* `atan_core_spec`: the angle of `(X, Y)`, or of `(-X, Y)`, for approximations of positive `X`
  and `Y`;
* `atan_word_spec`: `arctan v` for one word;
* `atan_leg_spec`: `√(1 - v²)`;
* `atan_half_turns_spec`: a number over `π`.

The relative error stays below `0.6 * 2^-67`.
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

end AsIfReal.Math64.AtanPoint
