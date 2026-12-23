import AsIfReal.Math64.LogTable
import AsIfReal.Math64.Exact

/-!
The rounding errors of `asif_m64_ln`, without its table: the polynomial, and the sum of a word `w`
near the result, a small exact `r`, and the terms of the series.
-/

namespace AsIfReal.Math64.LogCore
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **The polynomial.** -/
theorem tail_near {r p : W64} (hr : finite r) (r7 : |real64 r| ≤ 1/2^7)
    (hp : Near p (real64 r^2) (1/2^66)) :
    Near (asif_m64_ln_tail r p) (tail (real64 r)) (5/4/2^53) := by
  have k3 : Near 0x3fd5555555555555#64 (1/3) (17/100/2^53) :=
    Near.const (1/3) (17/100/2^53) (by decide +kernel) (by norm_num) (by norm_num)
  have k4 : Near (dneg 0x3fd0000000000000#64) (-1/4) 0 :=
    Near.const (-1/4) 0 (by decide +kernel) (by norm_num) (by norm_num)
  have k5 : Near 0x3fc999999999999a#64 (1/5) (1/2^55) :=
    Near.const (1/5) (1/2^55) (by decide +kernel) (by norm_num) (by norm_num)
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
  have r0 : Near r (real64 r) 0 := ⟨hr, by simp⟩
  unfold asif_m64_ln_tail
  dsimp only
  generalize real64 r = x at *
  have x1 := abs_le.mp r7
  have s0 : 0 ≤ x^2 := by positivity
  have s1 : x^2 ≤ 1/2^14 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) r7 2).trans (by norm_num)
  have s2 : |x^2| ≤ 1/2^14 := by rwa [abs_of_nonneg s0]
  have a := Near.fma (X := 1/2^7) (Y := 1/4) (V := 0.336) (E := 0.507/2^53) r0 k4 k3 r7
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have b := Near.fma (X := 1/2^7) (Y := 1/6) (V := 0.21) (E := 1/2^53) r0 k6 k5 r7
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have c := Near.fma (X := 1/2^7) (Y := 1/8) (V := 0.21) (E := 1/2^53) r0 k8 k7 r7
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have d := Near.fma (X := 1/2^7) (Y := 1/10) (V := 0.21) (E := 1/2^53) r0 k10 k9 r7
    (by rw [abs_le]; constructor <;> norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num)
  have pp := Near.mul (X := 1/2^14) (Y := 1/2^14) (V := 1/2^28) (E := 1/2^60) hp hp s2 s2
    (by rw [abs_mul]; exact (mul_le_mul s2 s2 (abs_nonneg _) (by positivity)).trans (by norm_num))
    (by norm_num) (by norm_num)
  have bound {A B lo hi : ℝ} (hA : |A| ≤ 1/4) (l : lo + 1/2^16 ≤ B) (h : B + 1/2^16 ≤ hi)
      (hl : -hi ≤ lo) : |x^2*A + B| ≤ hi := by
    have m : |x^2*A| ≤ 1/2^14*(1/4) := by
      rw [abs_mul]; exact mul_le_mul s2 hA (abs_nonneg _) (by positivity)
    rw [abs_le] at m ⊢
    constructor <;> linarith [m.1, m.2]
  have v1 : |x^2*(x*(-1/10) + 1/9) + (x*(-1/8) + 1/7)| ≤ 0.21 :=
    bound (lo := 0) (by rw [abs_le]; constructor <;> linarith) (by linarith) (by linarith)
      (by norm_num)
  have v2 : |x^2*(x*(-1/6) + 1/5) + (x*(-1/4) + 1/3)| ≤ 0.3361 :=
    bound (lo := 0) (by rw [abs_le]; constructor <;> linarith) (by linarith) (by linarith)
      (by norm_num)
  have s4 : |x^2*x^2| ≤ 1/2^28 := by
    rw [abs_mul]; exact (mul_le_mul s2 s2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have dc := Near.fma (X := 1/2^14) (Y := 1/4) (V := 0.21) (E := 2.01/2^53) hp d c s2
    (by rw [abs_le]; constructor <;> linarith) v1 (by norm_num) (by norm_num)
  have ba := Near.fma (X := 1/2^14) (Y := 1/4) (V := 0.3361) (E := 0.85/2^53) hp b a s2
    (by rw [abs_le]; constructor <;> linarith) v2 (by norm_num) (by norm_num)
  have q := Near.fma (X := 1/2^28) (Y := 1/4) (V := 0.3362) (E := 5/4/2^53) pp dc ba s4
    (v1.trans (by norm_num)) (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul s4 v1 (abs_nonneg _) (by positivity)
      linarith) (by norm_num) (by norm_num)
  convert q using 2
  unfold tail
  ring

theorem tail_le {x : ℝ} (h : |x| ≤ 1/2^7) : |tail x| ≤ 0.336 := by
  have h1 := abs_le.mp h
  have s0 : 0 ≤ x^2 := by positivity
  have s1 : x^2 ≤ 1/2^14 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) h 2).trans (by norm_num)
  have a : |x^2*(1/5 - x/6 + x^2*(1/7 - x/8 + x^2*(1/9 - x/10)))| ≤ 1/2^14 := by
    have c : |1/9 - x/10| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have c := mul_le_mul (show |x^2| ≤ 1/2^14 by rwa [abs_of_nonneg s0]) c (abs_nonneg _)
        (by positivity)
    rw [← abs_mul, abs_le] at c
    have d : |1/7 - x/8 + x^2*(1/9 - x/10)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have d := mul_le_mul (show |x^2| ≤ 1/2^14 by rwa [abs_of_nonneg s0]) d (abs_nonneg _)
        (by positivity)
    rw [← abs_mul, abs_le] at d
    have e : |1/5 - x/6 + x^2*(1/7 - x/8 + x^2*(1/9 - x/10))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have e := mul_le_mul (show |x^2| ≤ 1/2^14 by rwa [abs_of_nonneg s0]) e (abs_nonneg _)
        (by positivity)
    rw [← abs_mul] at e
    linarith
  rw [show tail x = 1/3 - x/4 + x^2*(1/5 - x/6 + x^2*(1/7 - x/8 + x^2*(1/9 - x/10))) by
    unfold tail; ring]
  rw [abs_le] at a ⊢
  constructor <;> linarith

/-- The third power times the polynomial. `P` is the square of `x` and `g` is `x*P`, with errors. -/
theorem cube_near {x P g q τ : ℝ} (x7 : |x| ≤ 1/2^7) (t0 : 0 ≤ τ)
    (hP : |P - x^2| ≤ x^2/2^53 + 3*τ) (hg : |g - x*P| ≤ |x*P|/2^53 + τ)
    (hq : |q - tail x| ≤ 5/4/2^53) :
    |g*q - x^3*tail x| ≤ 1.93/2^53*|x|^3 + τ ∧ |g*q| ≤ 0.3361*|x|^3 + τ := by
  have r0 := abs_nonneg x
  have tl := tail_le x7
  have x2 : x^2 = |x|^2 := (sq_abs x).symm
  have c0 : 0 ≤ |x|^3 := by positivity
  have c1 : |x| * |x|^2 = |x|^3 := by ring
  have rt : |x| * τ ≤ 1/2^7*τ := by gcongr
  have e1 : |x*(P - x^2)| ≤ |x|^3/2^53 + 3/2^7*τ := by
    rw [abs_mul]
    calc |x| * |P - x^2| ≤ |x| * (x^2/2^53 + 3*τ) := by gcongr
      _ = |x| * |x|^2/2^53 + 3*(|x| * τ) := by rw [x2]; ring
      _ ≤ _ := by rw [c1]; linarith
  have x3 : |x^3| = |x|^3 := abs_pow x 3
  have e2 : |x*P| ≤ |x|^3*(1 + 1/2^53) + 3/2^7*τ := by
    have := abs_sum e1 x3.le
    rw [show x*(P - x^2) + x^3 = x*P by ring] at this
    linarith
  have e3 : |g - x^3| ≤ 2.01/2^53*|x|^3 + 2*τ := by
    have := abs_sum hg e1
    rw [show g - x*P + x*(P - x^2) = g - x^3 by ring] at this
    linarith
  have q1 : |q| ≤ 0.3361 := by
    have := abs_sum hq tl
    rw [sub_add_cancel] at this
    linarith
  have m1 : |(g - x^3)*q| ≤ (2.01/2^53*|x|^3 + 2*τ)*0.3361 := by
    rw [abs_mul]; exact mul_le_mul e3 q1 (abs_nonneg _) (by positivity)
  have m2 : |x^3*(q - tail x)| ≤ |x|^3*(5/4/2^53) := by
    rw [abs_mul, x3]; exact mul_le_mul_of_nonneg_left hq c0
  have m3 : |x^3*tail x| ≤ |x|^3*0.336 := by
    rw [abs_mul, x3]; exact mul_le_mul_of_nonneg_left tl c0
  have m := abs_sum m1 m2
  rw [show (g - x^3)*q + x^3*(q - tail x) = g*q - x^3*tail x by ring] at m
  have n := abs_sum m m3
  rw [sub_add_cancel] at n
  constructor <;> linarith

/-- The part of `asif_m64_ln` after the table. -/
def sum (w v r : W64) : Sdd :=
  let p : Sdd := asif_m64_two_prod r r
  let s : Sdd := asif_m64_fast_two_sum w r
  let t : Sdd := asif_m64_fast_two_sum s.hi (dneg (dmul p.hi 0x3fe0000000000000#64))
  let q : W64 := asif_m64_ln_tail r p.hi
  let low : W64 := dfma (dmul r p.hi) q
    (dadd (dadd s.lo t.lo) (dsub v (dmul p.lo 0x3fe0000000000000#64)))
  asif_m64_fast_two_sum t.hi low

/-- **The sum.** `A` bounds the first two terms and `V` the correction `v`. The errors are those of
the third power of `r`, and rounding errors of words that are small already. -/
theorem sum_near {w v r : W64} {A V : ℝ} (hw : finite w) (hv : finite v) (hr : finite r)
    (r7 : |real64 r| ≤ 1/2^7) (wA : |real64 w| + |real64 r| ≤ A) (A11 : A ≤ 2^11)
    (vV : |real64 v| ≤ V) (order : |real64 r| ≤ |real64 w| ∨ real64 w = 0)
    (far : |real64 r|/2 ≤ |real64 w + real64 r|)
    (low : V + A/2^50 + 1/2^200 ≤ |real64 w + real64 r|/4) :
    finiteDD (sum w v r) ∧
      |real64 (sum w v r).lo| ≤ |realDD (sum w v r)|/2^53 ∧
      |realDD (sum w v r) - (real64 w + real64 v + (real64 r - real64 r^2/2 +
        real64 r^3 * tail (real64 r)))| ≤
        (7/3*|real64 r|^3 + 8*A/2^53 + 4*V)/2^53 + 10*tiny := by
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
  -- the square
  obtain ⟨⟨p1, p2⟩, -, p3, p4⟩ := two_prod hr hr (big (by rw [sq, r21]; linarith) (by norm_num))
  rw [sq] at p3 p4
  rw [r21] at p4
  -- the first sum
  obtain ⟨⟨s1, s2⟩, -, s3, s4⟩ := fast_two_sum hw hr (big (by linarith) (by norm_num))
    (big (by linarith) (by norm_num)) order
  unfold sum
  dsimp only
  generalize asif_m64_two_prod r r = p at *
  generalize asif_m64_fast_two_sum w r = s at *
  unfold realDD at p3 s3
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
  have c30 : 0 ≤ |real64 r|^3 := by positivity
  have c3 : |real64 r|^3 ≤ |real64 r|/2^14 := by
    rw [show |real64 r|^3 = real64 r^2 * |real64 r| by rw [← sq_abs]; ring]; nlinarith
  -- the third power
  obtain ⟨q1, q2⟩ := tail_near hr r7 (p := p.hi) ⟨p1, pn.trans (by linarith)⟩
  have xP : |real64 r * real64 p.hi| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (r7.trans (by norm_num : (1:ℝ)/2^7 ≤ 1)) (show |real64 p.hi| ≤ 1 by linarith)
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨g1, g2⟩ := dmul_spec hr p1 (big (e := 1023) (by linarith) (by norm_num))
  obtain ⟨c1, c2⟩ := cube_near r7 t0.le pn g2 q2
  generalize asif_m64_ln_tail r p.hi = q at *
  generalize dmul r p.hi = g at *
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
  have ab := abs_sum a2 sθ
  rw [sub_add_cancel] at ab
  have bb := abs_sum b2 vl
  rw [sub_add_cancel] at bb
  have ab2 := abs_sum ab bb
  obtain ⟨d1, d2⟩ := dadd_spec a1 b1 (big (e := 1023) (by linarith) (by norm_num))
  generalize dadd a b = d at *
  have db := abs_sum d2 ab2
  rw [sub_add_cancel] at db
  have gd := abs_sum c2 db
  obtain ⟨L1, L2⟩ := dfma_spec g1 q1 d1 (big (e := 1023) (by linarith) (by norm_num))
  generalize dfma g q d = L at *
  have Lb := abs_sum L2 gd
  rw [sub_add_cancel] at Lb
  -- the last sum
  have T1 := abs_dif (le_refl |real64 t.hi + real64 t.lo|) t5
  rw [add_sub_cancel_right, t4] at T1
  have T2 := abs_sum (le_refl |real64 t.hi|) t5
  rw [t4] at T2
  have T3 := abs_sum (le_refl |real64 s.hi - real64 H|) (le_refl |real64 H|)
  rw [sub_add_cancel] at T3
  obtain ⟨u1, -, u3, u4⟩ := fast_two_sum t1 L1 (big (by linarith) (by norm_num))
    (big (by linarith) (by norm_num)) (.inl (by linarith))
  refine ⟨u1, by rw [u3]; exact u4, ?_⟩
  rw [u3]
  rw [abs_le] at L2 d2 a2 b2 c1 l2 h2 p3
  rw [abs_le]
  constructor
  · linarith only [L2.1, d2.1, a2.1, b2.1, c1.1, l2.2, h2.2, p3.2, s3, t4, gd, ab2, sθ, vl, sH,
      sh, hh,
      sl, MA, r2', wA, w0, t3, c30, V0, t0]
  · linarith only [L2.2, d2.2, a2.2, b2.2, c1.2, l2.1, h2.1, p3.1, s3, t4, gd, ab2, sθ, vl, sH,
      sh, hh,
      sl, MA, r2', wA, w0, t3, c30, V0, t0]

end AsIfReal.Math64.LogCore
