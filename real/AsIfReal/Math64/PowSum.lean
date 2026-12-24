import AsIfReal.Math64.DoubleDouble
import AsIfReal.Math64.LogSum
import AsIf.Math64.Source.PowCore

/-!
The rounding errors of `asif_m64_pow_ln`, without its table. They are those of `LogSum.lean` for a
longer series, whose third power is a double-double. The errors that count are proportional to the
fourth power of `r`.
-/

namespace AsIfReal.Math64.PowLn
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The part of the series after `-x/4`. -/
noncomputable def rest (x : ℝ) : ℝ :=
  x^2*x^2*(x^2*(1/11) + (x*(-1/10) + 1/9)) + (x^2*(x*(-1/8) + 1/7) + (x*(-1/6) + 1/5))

/-- The series of `log (1+x) = x - x^2/2 + x^3 * series x`. -/
noncomputable def series (x : ℝ) : ℝ := 1/3 + (x*(-1/4) + x^2*rest x)

theorem square_le {x : ℝ} (h : |x| ≤ 1/2^7) : 0 ≤ x^2 ∧ x^2 ≤ 1/2^14 := by
  refine ⟨by positivity, ?_⟩
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) h 2).trans (by norm_num)

/-- **The polynomial after `-x/4`**, in the words of `asif_m64_pow_tail`. -/
theorem rest_near {r p : W64} (hr : finite r) (r7 : |real64 r| ≤ 1/2^7)
    (hp : Near p (real64 r^2) (1/2^66)) :
    Near (dfma (dmul p p) (dfma p 0x3fb745d1745d1746#64
        (dfma r (dneg 0x3fb999999999999a#64) 0x3fbc71c71c71c71c#64))
      (dfma p (dfma r (dneg 0x3fc0000000000000#64) 0x3fc2492492492492#64)
        (dfma r (dneg 0x3fc5555555555555#64) 0x3fc999999999999a#64)))
      (rest (real64 r)) (0.75/2^53) ∧ |rest (real64 r)| ≤ 0.2015 := by
  have k5 : Near 0x3fc999999999999a#64 (1/5) (11/100/2^53) :=
    Near.const (1/5) (11/100/2^53) (by decide +kernel) (by norm_num) (by norm_num)
  have k6 : Near (dneg 0x3fc5555555555555#64) (-1/6) (1/2^55) :=
    Near.const (-1/6) (1/2^55) (by decide +kernel) (by norm_num) (by norm_num)
  have k7 : Near 0x3fc2492492492492#64 (1/7) (1/2^55) :=
    Near.const (1/7) (1/2^55) (by decide +kernel) (by norm_num) (by norm_num)
  have k8 : Near (dneg 0x3fc0000000000000#64) (-1/8) 0 :=
    Near.const (-1/8) 0 (by decide +kernel) (by norm_num) (by norm_num)
  have k9 : Near 0x3fbc71c71c71c71c#64 (1/9) (1/2^55) :=
    Near.const (1/9) (1/2^55) (by decide +kernel) (by norm_num) (by norm_num)
  have k10 : Near (dneg 0x3fb999999999999a#64) (-1/10) (1/2^55) :=
    Near.const (-1/10) (1/2^55) (by decide +kernel) (by norm_num) (by norm_num)
  have k11 : Near 0x3fb745d1745d1746#64 (1/11) (1/2^55) :=
    Near.const (1/11) (1/2^55) (by decide +kernel) (by norm_num) (by norm_num)
  have r0 : Near r (real64 r) 0 := ⟨hr, by simp⟩
  obtain ⟨s0, s1⟩ := square_le r7
  unfold rest
  generalize real64 r = x at *
  have x1 := abs_le.mp r7
  have s2 : |x^2| ≤ 1/2^14 := by rwa [abs_of_nonneg s0]
  have s4 : |x^2*x^2| ≤ 1/2^28 := by
    rw [abs_mul]; exact (mul_le_mul s2 s2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have a := Near.fma (X := 1/2^7) (Y := 1/6) (V := 0.2014) (E := 0.32/2^53) r0 k6 k5 r7
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have b := Near.fma (X := 1/2^7) (Y := 1/8) (V := 0.15) (E := 0.5/2^53) r0 k8 k7 r7
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have c := Near.fma (X := 1/2^7) (Y := 1/10) (V := 0.12) (E := 0.5/2^53) r0 k10 k9 r7
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have pp := Near.mul (X := 1/2^14) (Y := 1/2^14) (V := 1/2^28) (E := 1/2^60) hp hp s2 s2 s4
    (by norm_num) (by norm_num)
  have small {A X : ℝ} (hX : |X| ≤ 1/2^14) (hA : |A| ≤ 1/4) : |X*A| ≤ 1/2^16 := by
    rw [abs_mul]; exact (mul_le_mul hX hA (abs_nonneg _) (by positivity)).trans (by norm_num)
  have m1 := abs_le.mp (small s2 (show |(1/11:ℝ)| ≤ 1/4 by
    rw [abs_of_pos (by norm_num)]; norm_num))
  have m2 := abs_le.mp (small s2 (show |x*(-1/8) + 1/7| ≤ 1/4 by
    rw [abs_le]; constructor <;> linarith))
  have v1 : |x^2*(1/11) + (x*(-1/10) + 1/9)| ≤ 0.12 := by
    rw [abs_le]; constructor <;> linarith [m1.1, m1.2]
  have v2 : |x^2*(x*(-1/8) + 1/7) + (x*(-1/6) + 1/5)| ≤ 0.20145 := by
    rw [abs_le]; constructor <;> linarith [m2.1, m2.2]
  have d := Near.fma (X := 1/2^14) (Y := 1/11) (V := 0.12) (E := 0.7/2^53) hp k11 c s2
    (by rw [abs_of_pos (by norm_num)]) v1 (by norm_num) (by norm_num)
  have e := Near.fma (X := 1/2^14) (Y := 1/4) (V := 0.20145) (E := 0.53/2^53) hp b a s2
    (by rw [abs_le]; constructor <;> linarith) v2 (by norm_num) (by norm_num)
  have m3 : |x^2*x^2*(x^2*(1/11) + (x*(-1/10) + 1/9))| ≤ 1/2^28*0.12 := by
    rw [abs_mul]; exact mul_le_mul s4 v1 (abs_nonneg _) (by positivity)
  have v3 := (abs_sum m3 v2).trans (show (1:ℝ)/2^28*0.12 + 0.20145 ≤ 0.2015 by norm_num)
  exact ⟨Near.fma (X := 1/2^28) (Y := 0.12) (V := 0.2015) (E := 0.75/2^53) pp d e s4 v1 v3
    (by norm_num) (by norm_num), v3⟩

/-- **The tail** `-x/4 + ...`. Its error is proportional to `x`. -/
theorem tail_near {r p : W64} (hr : finite r) (r7 : |real64 r| ≤ 1/2^7) (fp : finite p)
    (hp : |real64 p - real64 r^2| ≤ real64 r^2/2^53 + 3*tiny) :
    finite (asif_m64_pow_tail r p) ∧ |real64 (asif_m64_pow_tail r p) -
      (real64 r*(-1/4) + real64 r^2*rest (real64 r))| ≤ 0.261*|real64 r|/2^53 + 4*tiny ∧
      |real64 r*(-1/4) + real64 r^2*rest (real64 r)| ≤ 0.2516*|real64 r| := by
  have t0 := tiny_pos
  have t3 := tiny_small
  obtain ⟨s0, s1⟩ := square_le r7
  obtain ⟨⟨fd, hd⟩, B⟩ := rest_near hr r7 (p := p) ⟨fp, hp.trans (by linarith)⟩
  unfold asif_m64_pow_tail
  dsimp only
  generalize dfma (dmul p p) _ _ = d at *
  obtain ⟨k1, k2⟩ := Near.const (w := dneg 0x3fd0000000000000#64) (-1/4) 0 (by decide +kernel)
    (q' := -1/4) (e' := 0) (by norm_num) (by norm_num)
  have k2 := sub_eq_zero.mp (abs_nonpos_iff.mp k2)
  have r0 := abs_nonneg (real64 r)
  have sr : real64 r^2 ≤ |real64 r|/2^7 := by rw [← sq_abs, pow_two]; nlinarith
  have rr : |real64 r^2| = real64 r^2 := abs_of_nonneg s0
  generalize rest (real64 r) = q at *
  -- the product
  have m1 : |real64 r^2*(real64 d - q)| ≤ real64 r^2*(0.75/2^53) := by
    rw [abs_mul, rr]; gcongr
  have d1 : |real64 d| ≤ 0.2016 := by
    have := abs_sum hd B
    rw [sub_add_cancel] at this
    exact this.trans (by norm_num)
  have m2 : |(real64 p - real64 r^2)*real64 d| ≤ (real64 r^2/2^53 + 3*tiny)*0.2016 := by
    rw [abs_mul]; exact mul_le_mul hp d1 (abs_nonneg _) (by positivity)
  have m3 : |real64 r^2*q| ≤ real64 r^2*0.2015 := by rw [abs_mul, rr]; gcongr
  have e1 := abs_sum m1 m2
  rw [show real64 r^2*(real64 d - q) + (real64 p - real64 r^2)*real64 d =
    real64 p*real64 d - real64 r^2*q by ring] at e1
  have g1 := abs_sum e1 m3
  rw [sub_add_cancel] at g1
  obtain ⟨f1, e2⟩ := dmul_spec fp fd (in_range (by linarith))
  generalize dmul p d = u at *
  have e3 := abs_sum e2 e1
  rw [sub_add_sub_cancel] at e3
  -- the last operation
  have g2 : |real64 r*(-1/4)| ≤ |real64 r|/4 := by
    rw [abs_mul, show |(-1/4:ℝ)| = 1/4 by norm_num [abs_of_neg]]; linarith
  have g3 := abs_sum g2 m3
  have g4 := abs_sum e3 g3
  rw [show real64 u - real64 r^2*q + (real64 r*(-1/4) + real64 r^2*q) =
    real64 r*(-1/4) + real64 u by ring] at g4
  obtain ⟨f2, e4⟩ := dfma_spec hr k1 f1 (by rw [k2]; exact in_range (by linarith))
  rw [k2] at e4
  refine ⟨f2, ?_, by linarith⟩
  have e5 := abs_sum e4 e3
  rw [show ∀ a : ℝ, a - (real64 r*(-1/4) + real64 u) + (real64 u - real64 r^2*q) =
    a - (real64 r*(-1/4) + real64 r^2*q) by intro a; ring] at e5
  linarith

/-- The word of `1/3` and its correction. -/
theorem third : finite 0x3fd5555555555555#64 ∧ finite 0x3c75555555555555#64 ∧
    0.3333 ≤ real64 0x3fd5555555555555#64 ∧ real64 0x3fd5555555555555#64 ≤ 0.3334 ∧
    |real64 0x3c75555555555555#64| ≤ 0.17/2^53 ∧
    |real64 0x3fd5555555555555#64 + real64 0x3c75555555555555#64 - 1/3| ≤ 1/2^108 := by
  have a := Near.const (w := 0x3fd5555555555555#64) (0x15555555555555/2^54) 0 (by decide +kernel)
    rfl rfl
  have b := Near.const (w := 0x3c75555555555555#64) (0x15555555555555/2^108) 0 (by decide +kernel)
    rfl rfl
  have ea := sub_eq_zero.mp (abs_nonpos_iff.mp (a.2.trans (le_of_eq (by norm_num))))
  have eb := sub_eq_zero.mp (abs_nonpos_iff.mp (b.2.trans (le_of_eq (by norm_num))))
  refine ⟨a.1, b.1, ?_⟩
  rw [ea, eb]
  push_cast
  refine ⟨by norm_num, by norm_num, by rw [abs_of_pos] <;> norm_num, ?_⟩
  rw [abs_le]
  constructor <;> norm_num

/-- **The third power times the series** as a double-double. `p` is the square of `r`. -/
theorem cube_near {r : W64} {p : Sdd} (hr : finite r) (r7 : |real64 r| ≤ 1/2^7) (fp : finiteDD p)
    (hp : |realDD p - real64 r^2| ≤ tiny) (pl : |real64 p.lo| ≤ real64 r^2/2^53 + 2*tiny) :
    let q := asif_m64_fast_two_sum 0x3fd5555555555555#64 (asif_m64_pow_tail r p.hi)
    let c := asif_m64_two_prod r p.hi
    let d := asif_m64_dd_mul (Sdd.mk c.hi (dfma r p.lo c.lo))
      (Sdd.mk q.hi (dadd q.lo 0x3c75555555555555#64))
    finiteDD d ∧ |realDD d - real64 r^3*series (real64 r)| ≤
        (0.262*(|real64 r| * |real64 r|^3) + 9*|real64 r|^3/2^53)/2^53 + 40*tiny ∧
      |real64 d.hi| ≤ 0.35*|real64 r|^3 + 60*tiny ∧
      |real64 d.lo| ≤ 3*|real64 r|^3/2^53 + 40*tiny := by
  intro q c d
  have same : d = ddMul (Sdd.mk c.hi (dfma r p.lo c.lo))
    (Sdd.mk q.hi (dadd q.lo 0x3c75555555555555#64)) := rfl
  clear_value d
  have t0 := tiny_pos
  have t3 := tiny_small
  obtain ⟨s0, s1⟩ := square_le r7
  have r0 := abs_nonneg (real64 r)
  have big {x : ℝ} {e : ℕ} (h : |x| ≤ 2^13) (he : 13 ≤ e) : |x| ≤ 2^e :=
    h.trans (pow_le_pow_right₀ (by norm_num) he)
  have ph : |real64 p.hi - real64 r^2| ≤ real64 r^2/2^53 + 3*tiny := by
    have := abs_dif hp pl
    rw [show realDD p - real64 r^2 - real64 p.lo = real64 p.hi - real64 r^2 by
      unfold realDD; ring] at this
    linarith
  -- the factor `1/3 - r/4 + ...`
  obtain ⟨fa, ha, a1⟩ := tail_near hr r7 fp.1 ph
  obtain ⟨f3, f4, u1, u2, u3, u4⟩ := third
  have T : |real64 0x3fd5555555555555#64| = real64 0x3fd5555555555555#64 :=
    abs_of_nonneg (by linarith)
  have a2 := abs_sum ha a1
  rw [sub_add_cancel] at a2
  obtain ⟨⟨q1, q2⟩, -, q3, q4⟩ := fast_two_sum f3 fa (big (by rw [T]; linarith) (by norm_num))
    (big (by linarith) (by norm_num)) (.inl (by rw [T]; linarith))
  change finite q.hi at q1
  change finite q.lo at q2
  change real64 q.hi + real64 q.lo = _ at q3
  change |real64 q.lo| ≤ _ at q4
  have q5 := abs_sum T.le a2
  clear_value q
  generalize asif_m64_pow_tail r p.hi = a at *
  have q6 := abs_sum q4 u3
  obtain ⟨g1, g2⟩ := dadd_spec q2 f4 (in_range (by linarith))
  have g3 := abs_sum g2 q6
  rw [sub_add_cancel] at g3
  have Q : |real64 q.hi + real64 (dadd q.lo 0x3c75555555555555#64) - series (real64 r)| ≤
      0.261*|real64 r|/2^53 + 1/2^106 + 4*tiny := by
    have := abs_sum (abs_sum g2 ha) u4
    rw [show ∀ x : ℝ, x - (real64 q.lo + real64 0x3c75555555555555#64) +
      (real64 a - (real64 r*(-1/4) + real64 r^2*rest (real64 r))) +
      (real64 0x3fd5555555555555#64 + real64 0x3c75555555555555#64 - 1/3) =
        real64 q.hi + x - series (real64 r) by
      intro x; unfold series; linear_combination -q3] at this
    linarith
  have q7 : |real64 q.hi| ≤ 0.336 := by
    have := abs_dif (le_refl |real64 q.hi + real64 q.lo|) q4
    rw [add_sub_cancel_right, q3] at this
    linarith
  have S : |series (real64 r)| ≤ 0.336 := by
    have := abs_sum (show |(1/3:ℝ)| ≤ 0.3334 by
      rw [abs_of_pos (by norm_num)]; norm_num) a1
    unfold series
    linarith
  generalize dadd q.lo 0x3c75555555555555#64 = ql at *
  -- the third power
  have C0 : 0 ≤ |real64 r|^3 := by positivity
  have rs : |real64 r| * real64 r^2 = |real64 r|^3 := by rw [← sq_abs]; ring
  have C1 : |real64 r|^3 ≤ 1/2^21 := (pow_le_pow_left₀ r0 r7 3).trans (by norm_num)
  have rt : |real64 r| * tiny ≤ 1/2^7*tiny := by gcongr
  have m1 : |real64 r*(real64 p.hi - real64 r^2)| ≤ |real64 r|^3/2^53 + tiny := by
    rw [abs_mul]
    calc _ ≤ |real64 r| * (real64 r^2/2^53 + 3*tiny) := by gcongr
      _ = |real64 r| * real64 r^2/2^53 + 3*(|real64 r| * tiny) := by ring
      _ ≤ _ := by rw [rs]; linarith
  have x3 : |real64 r^3| = |real64 r|^3 := abs_pow _ 3
  have m2 := abs_sum m1 x3.le
  rw [show real64 r*(real64 p.hi - real64 r^2) + real64 r^3 = real64 r*real64 p.hi by ring] at m2
  obtain ⟨⟨c1, c2⟩, -, c3, c4⟩ := two_prod hr fp.1 (in_range (m2.trans (by linarith)))
  change finite c.hi at c1
  change finite c.lo at c2
  change |real64 c.hi + real64 c.lo - _| ≤ _ at c3
  change |real64 c.lo| ≤ _ at c4
  clear_value c
  have m3 : |real64 r*real64 p.lo| ≤ |real64 r|^3/2^53 + tiny := by
    rw [abs_mul]
    calc _ ≤ |real64 r| * (real64 r^2/2^53 + 2*tiny) := by gcongr
      _ = |real64 r| * real64 r^2/2^53 + 2*(|real64 r| * tiny) := by ring
      _ ≤ _ := by rw [rs]; linarith
  have m4 := abs_sum m3 c4
  obtain ⟨l1, l2⟩ := dfma_spec hr fp.2 c2 (in_range (by linarith))
  have l3 := abs_sum l2 m4
  rw [sub_add_cancel] at l3
  have m5 : |real64 r*(realDD p - real64 r^2)| ≤ tiny := by
    rw [abs_mul]
    calc _ ≤ |real64 r| * tiny := by gcongr
      _ ≤ _ := by linarith
  have E : |real64 c.hi + real64 (dfma r p.lo c.lo) - real64 r^3| ≤
      2.1*|real64 r|^3/2^106 + 4*tiny := by
    have := abs_sum (abs_sum l2 c3) m5
    rw [show ∀ x : ℝ, x - (real64 r*real64 p.lo + real64 c.lo) +
      (real64 c.hi + real64 c.lo - real64 r*real64 p.hi) + real64 r*(realDD p - real64 r^2) =
        real64 c.hi + x - real64 r^3 by intro x; unfold realDD; ring] at this
    linarith
  generalize dfma r p.lo c.lo = cl at *
  have c5 : |real64 c.hi| ≤ 1.0001*|real64 r|^3 + 5*tiny := by
    have := abs_dif (abs_sum c3 m2) c4
    rw [show real64 c.hi + real64 c.lo - real64 r*real64 p.hi + real64 r*real64 p.hi -
      real64 c.lo = real64 c.hi by ring] at this
    linarith
  -- the product
  have pm {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have cl1 : |real64 cl| ≤ 2.01*|real64 r|^3/2^53 + 8*tiny := by linarith
  have ql1 : |real64 ql| ≤ 0.6/2^53 := by linarith
  have n1 := pm c5 q7
  have n2 := pm cl1 q7
  have n3 := pm c5 ql1
  have n4 := pm cl1 ql1
  obtain ⟨d1, d2, d3⟩ := ddMul_error (x := Sdd.mk c.hi cl) (y := Sdd.mk q.hi ql) ⟨c1, l1⟩ ⟨q1, g1⟩
    (big (by dsimp only; linarith) (by norm_num)) (big (by dsimp only; linarith) (by norm_num))
    (big (by dsimp only; linarith) (by norm_num))
  rw [← same] at d1 d2 d3
  clear same
  dsimp only [realDD] at d2 d3
  have o1 : |(real64 c.hi + real64 cl - real64 r^3)*(real64 q.hi + real64 ql)| ≤
      (2.1*|real64 r|^3/2^106 + 4*tiny)*0.34 :=
    pm E ((abs_sum q7 ql1).trans (by norm_num))
  have o2 : |real64 r^3*(real64 q.hi + real64 ql - series (real64 r))| ≤
      |real64 r|^3*(0.261*|real64 r|/2^53 + 1/2^106 + 4*tiny) := pm x3.le Q
  have ct : |real64 r|^3*tiny ≤ tiny := by
    have := mul_le_mul_of_nonneg_right C1 t0.le
    linarith
  have o3 := abs_sum (abs_sum d2 o1) o2
  rw [show real64 d.hi + real64 d.lo - (real64 c.hi + real64 cl)*(real64 q.hi + real64 ql) +
      (real64 c.hi + real64 cl - real64 r^3)*(real64 q.hi + real64 ql) +
      real64 r^3*(real64 q.hi + real64 ql - series (real64 r)) =
      realDD d - real64 r^3*series (real64 r) by unfold realDD; ring] at o3
  have o4 : |real64 r|^3*(0.261*|real64 r|/2^53 + 1/2^106 + 4*tiny) =
      0.261*(|real64 r| * |real64 r|^3)/2^53 + |real64 r|^3/2^106 + 4*(|real64 r|^3*tiny) := by ring
  rw [o4] at o3
  have R4 : 0 ≤ |real64 r| * |real64 r|^3 := by positivity
  have dl : |real64 d.lo| ≤ 3*|real64 r|^3/2^53 + 40*tiny := by linarith
  have dd : |realDD d - real64 r^3*series (real64 r)| ≤
      (0.262*(|real64 r| * |real64 r|^3) + 9*|real64 r|^3/2^53)/2^53 + 40*tiny := by linarith
  refine ⟨d1, dd, ?_, dl⟩
  -- `d.hi` is the rounded product of the high words
  have o5 := pm x3.le S
  have o6 := abs_dif (abs_sum (abs_sum d2 o1) (pm x3.le ((abs_sum q7 ql1).trans
    (show (0.336:ℝ) + 0.6/2^53 ≤ 0.34 by norm_num)))) dl
  rw [show real64 d.hi + real64 d.lo - (real64 c.hi + real64 cl)*(real64 q.hi + real64 ql) +
      (real64 c.hi + real64 cl - real64 r^3)*(real64 q.hi + real64 ql) +
      real64 r^3*(real64 q.hi + real64 ql) - real64 d.lo = real64 d.hi by ring] at o6
  linarith

/-- `asif_m64_pow_ln` after the table. -/
def total (w v r : W64) : Sdd :=
  let p := asif_m64_two_prod r r
  let q := asif_m64_fast_two_sum 0x3fd5555555555555#64 (asif_m64_pow_tail r p.hi)
  let c := asif_m64_two_prod r p.hi
  let d := asif_m64_dd_mul (Sdd.mk c.hi (dfma r p.lo c.lo))
    (Sdd.mk q.hi (dadd q.lo 0x3c75555555555555#64))
  let s := asif_m64_fast_two_sum w r
  let t := asif_m64_fast_two_sum s.hi (dneg (dmul p.hi 0x3fe0000000000000#64))
  let u := asif_m64_fast_two_sum t.hi d.hi
  asif_m64_fast_two_sum u.hi (dadd (dadd s.lo t.lo)
    (dadd u.lo (dadd d.lo (dsub v (dmul p.lo 0x3fe0000000000000#64)))))

/-- **All rounding errors.** `A` bounds the high words, and `V` the low word `v`. -/
theorem sum_near {w v r : W64} {A V : ℝ} (hw : finite w) (hv : finite v) (hr : finite r)
    (r7 : |real64 r| ≤ 1/2^7) (wA : |real64 w| + |real64 r| ≤ A) (A11 : A ≤ 2^11)
    (vV : |real64 v| ≤ V) (order : |real64 r| ≤ |real64 w| ∨ real64 w = 0)
    (far : |real64 r|/2 ≤ |real64 w + real64 r|)
    (low : V + A/2^50 + 1/2^200 ≤ |real64 w + real64 r|/4) :
    finiteDD (total w v r) ∧
      |real64 (total w v r).lo| ≤ |realDD (total w v r)|/2^53 ∧
      |realDD (total w v r) - (real64 w + real64 v + (real64 r - real64 r^2/2 +
        real64 r^3 * series (real64 r)))| ≤
        (0.262*(|real64 r| * |real64 r|^3) + 9*|real64 r|^3/2^53 + 20*A/2^53 + 5*V)/2^53 +
          60*tiny := by
  have t0 := tiny_pos
  have t3 := tiny_small
  have big {x : ℝ} {e : ℕ} (h : |x| ≤ 2^13) (he : 13 ≤ e) : |x| ≤ 2^e :=
    h.trans (pow_le_pow_right₀ (by norm_num) he)
  have r0 := abs_nonneg (real64 r)
  have w0 := abs_nonneg (real64 w)
  have V0 := (abs_nonneg _).trans vV
  have half : real64 0x3fe0000000000000#64 = 2^(-1:ℤ) ∧ finite 0x3fe0000000000000#64 := by
    have := Near.const (w := 0x3fe0000000000000#64) (1/2) 0 (by decide +kernel) rfl rfl
    refine ⟨?_, this.1⟩
    have := abs_nonpos_iff.mp (this.2.trans (le_of_eq (by norm_num)))
    rw [sub_eq_zero.mp this]; norm_num
  have halves {a : W64} (ha : finite a) (h : |real64 a| ≤ 2^13) :
      finite (dmul a 0x3fe0000000000000#64) ∧
        |real64 (dmul a 0x3fe0000000000000#64) - real64 a/2| ≤ tiny := by
    have := dmul_pow_error ha half.2 half.1 (by
      refine big (e := 1023) ?_ (by norm_num)
      rw [abs_mul]
      have : |(2:ℝ)^(-1:ℤ)| ≤ 1 := by norm_num
      nlinarith [abs_nonneg (real64 a)])
    rwa [show real64 a * 2^(-1:ℤ) = real64 a/2 by rw [zpow_neg_one]; rfl] at this
  have sq : real64 r * real64 r = real64 r^2 := by ring
  have r2 : real64 r^2 ≤ 1/2^14 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ r0 r7 2).trans (by norm_num)
  have r2' : real64 r^2 ≤ |real64 r|/2^7 := by rw [← sq_abs, pow_two]; nlinarith
  have r20 : 0 ≤ real64 r^2 := by positivity
  have r21 : |real64 r^2| = real64 r^2 := abs_of_nonneg r20
  have M0 := abs_nonneg (real64 w + real64 r)
  have MA : |real64 w + real64 r| ≤ A := (abs_add_le _ _).trans wA
  have c30 : 0 ≤ |real64 r|^3 := by positivity
  have c3 : |real64 r|^3 ≤ |real64 r|/2^14 := by
    rw [show |real64 r|^3 = real64 r^2 * |real64 r| by rw [← sq_abs]; ring]; nlinarith
  -- the square
  obtain ⟨p12, -, p3, p4⟩ := two_prod hr hr (big (by rw [sq, r21]; linarith) (by norm_num))
  rw [sq] at p3 p4
  rw [r21] at p4
  -- the third power
  obtain ⟨⟨d1, d2⟩, d3, d4, d5⟩ := cube_near hr r7 p12 p3 p4
  obtain ⟨p1, p2⟩ := p12
  -- the first sum
  obtain ⟨⟨s1, s2⟩, -, s3, s4⟩ := fast_two_sum hw hr (big (by linarith) (by norm_num))
    (big (by linarith) (by norm_num)) order
  unfold total
  dsimp only
  generalize asif_m64_two_prod r r = p at *
  generalize asif_m64_dd_mul _ _ = d at *
  generalize asif_m64_fast_two_sum w r = s at *
  unfold realDD at p3 s3 d3
  have pn : |real64 p.hi - real64 r^2| ≤ real64 r^2/2^53 + 3*tiny := by
    have := abs_dif p3 p4
    rw [show real64 p.hi + real64 p.lo - real64 r^2 - real64 p.lo = real64 p.hi - real64 r^2 by
      ring] at this
    linarith
  have ph : |real64 p.hi| ≤ real64 r^2*(1 + 1/2^53) + 3*tiny := by
    have := abs_sum pn r21.le
    rw [sub_add_cancel] at this
    linarith
  -- the second sum
  obtain ⟨h1, h2⟩ := halves p1 (by linarith)
  have hh : |real64 (dmul p.hi 0x3fe0000000000000#64)| ≤ |real64 w + real64 r|/2^5 := by
    have := abs_sum h2 (show |real64 p.hi/2| ≤ (real64 r^2*(1 + 1/2^53) + 3*tiny)/2 by
      rw [abs_div, abs_two]; linarith)
    rw [sub_add_cancel] at this
    linarith
  have sh := abs_dif (le_refl |real64 w + real64 r|) s4
  rw [← s3, add_sub_cancel_right, s3] at sh
  have sl := abs_sum (le_refl |real64 s.hi|) s4
  rw [s3] at sl
  obtain ⟨⟨t1, t2⟩, -, t4, t5⟩ := fast_two_sum s1 (finite_dneg.mpr h1) (big (by linarith)
      (by norm_num))
    (big (by rw [real64_dneg, abs_neg]; linarith) (by norm_num))
    (.inl (by rw [real64_dneg, abs_neg]; linarith))
  rw [real64_dneg] at t4 t5
  generalize dmul p.hi 0x3fe0000000000000#64 = H at *
  generalize asif_m64_fast_two_sum s.hi (dneg H) = t at *
  unfold realDD at t4
  have H1 : |-real64 H| = |real64 H| := abs_neg _
  have sH := abs_sum (le_refl |real64 s.hi|) H1.le
  rw [show real64 s.hi + -real64 H = real64 s.hi - real64 H by ring] at sH t4 t5
  have T1 := abs_dif (le_refl |real64 t.hi + real64 t.lo|) t5
  rw [add_sub_cancel_right, t4] at T1
  have T2 := abs_sum (le_refl |real64 t.hi|) t5
  rw [t4] at T2
  have T3 := abs_sum (le_refl |real64 s.hi - real64 H|) (le_refl |real64 H|)
  rw [sub_add_cancel] at T3
  -- the third sum
  obtain ⟨⟨u1, u2⟩, -, u3, u4⟩ := fast_two_sum t1 d1 (big (by linarith) (by norm_num))
    (big (by linarith) (by norm_num)) (.inl (by linarith))
  generalize asif_m64_fast_two_sum t.hi d.hi = u at *
  unfold realDD at u3
  have U := abs_sum (le_refl |real64 t.hi|) (le_refl |real64 d.hi|)
  have U1 := abs_dif (le_refl |real64 u.hi + real64 u.lo|) u4
  rw [add_sub_cancel_right, u3] at U1
  have U2 := abs_sum (le_refl |real64 u.hi|) u4
  rw [u3] at U2
  have U3 := abs_dif (le_refl |real64 t.hi + real64 d.hi|) (le_refl |real64 d.hi|)
  rw [add_sub_cancel_right] at U3
  -- the small terms
  have sθ := abs_sum s4 t5
  obtain ⟨a1, a2⟩ := dadd_spec s2 t2 (big (e := 1023) (by linarith) (by norm_num))
  generalize dadd s.lo t.lo = a at *
  obtain ⟨l1, l2⟩ := halves p2 (by linarith)
  generalize dmul p.lo 0x3fe0000000000000#64 = l at *
  have lb := abs_sum l2 (show |real64 p.lo/2| ≤ (real64 r^2/2^53 + 2*tiny)/2 by
    rw [abs_div, abs_two]; linarith)
  rw [sub_add_cancel] at lb
  have vl := abs_dif vV lb
  obtain ⟨b1, b2⟩ := dsub_spec hv l1 (big (e := 1023) (by linarith) (by norm_num))
  generalize dsub v l = b at *
  have bb := abs_sum b2 vl
  rw [sub_add_cancel] at bb
  have db := abs_sum d5 bb
  obtain ⟨e1, e2⟩ := dadd_spec d2 b1 (big (e := 1023) (by linarith) (by norm_num))
  generalize dadd d.lo b = e at *
  have eb := abs_sum e2 db
  rw [sub_add_cancel] at eb
  have ub := abs_sum u4 eb
  obtain ⟨f1, f2⟩ := dadd_spec u2 e1 (big (e := 1023) (by linarith) (by norm_num))
  generalize dadd u.lo e = f at *
  have fb := abs_sum f2 ub
  rw [sub_add_cancel] at fb
  have ab := abs_sum a2 sθ
  rw [sub_add_cancel] at ab
  have af := abs_sum ab fb
  obtain ⟨L1, L2⟩ := dadd_spec a1 f1 (big (e := 1023) (by linarith) (by norm_num))
  generalize dadd a f = L at *
  have Lb := abs_sum L2 af
  rw [sub_add_cancel] at Lb
  -- the last sum
  have T : |real64 s.lo + real64 t.lo| ≤ 2.1*A/2^53 := by linarith
  have U4 : |real64 u.lo + real64 e| ≤ 1.3*A/2^53 + 1.01*V + real64 r^2/2^53 + 40*tiny := by linarith
  have E1 : |real64 d.lo + real64 b| ≤ 1.01*V + A/2^53 + 45*tiny := by linarith
  have B1 : |real64 v - real64 l| ≤ V + A/2^53 + 2*tiny := by linarith
  have F1 : |real64 a + real64 f| ≤ 5*A/2^53 + 1.1*V + 100*tiny := by linarith
  obtain ⟨x1, -, x3, x4⟩ := fast_two_sum u1 L1 (big (by linarith) (by norm_num))
    (big (by linarith) (by norm_num)) (.inl (by linarith))
  refine ⟨x1, by rw [x3]; exact x4, ?_⟩
  rw [x3]
  have fin := abs_sum (abs_sum (abs_sum (abs_sum L2 a2) f2) (abs_sum e2 b2))
    (abs_dif (abs_dif (abs_dif d3 h2) l2) (show |(real64 p.hi + real64 p.lo - real64 r^2)/2| ≤
      tiny/2 by rw [abs_div, abs_two]; linarith))
  refine (le_of_eq (congrArg abs ?_)).trans (fin.trans ?_)
  · linear_combination u3 + t4 + s3
  · linarith only [T, U4, E1, B1, F1, MA, r2', wA, w0, t0, r0, V0]

end AsIfReal.Math64.PowLn
