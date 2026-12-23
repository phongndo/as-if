import AsIfReal.Math64.Exact
import AsIfReal.Math64.Convert

/-!
The rounding test of the fast paths. An approximation with an error bound gives two numbers around
the exact result. When both round to one word, that word is the rounding of the exact result.

`rounds32_test` is the test for a binary32 result from a binary64 number, `(float)(d * a)` against
`(float)(d * b)` for constants `a < 1 < b`. `rounded64_test` is the one for a binary64 result from a
double-double, `hi + (lo - e)` against `hi + (lo + e)`. Each states how much of the margin the
rounding of the test itself takes. A test that fails says nothing, and the caller needs another way.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! Binary32 results. -/

/-- **Both ends of an interval round to one binary32 word**, so every number in it does. The word is
an infinity for a number beyond the binary32 range. -/
theorem rounds32_between {a b : W64} {v : ℝ} (ha : finite a) (hb : finite b) (av : real64 a ≤ v)
    (vb : v ≤ real64 b) (ne : v ≠ 0) (same : d2f a = d2f b) : Rounds32 v (d2f a) := by
  obtain ⟨na, sa⟩ := d2f_code ha
  obtain ⟨nb, sb⟩ := d2f_code hb
  obtain ⟨-, pa, qa⟩ := real64_code a
  obtain ⟨-, pb, qb⟩ := real64_code b
  rw [← same] at nb sb
  have lt := (d2f a).isLt
  rcases lt_or_gt_of_ne ne with c | c
  · have s : 2^63 ≤ a.toNat := by by_contra k; linarith [pa (not_le.mp k)]
    have t := qb (sb.mp (sa.mpr s))
    have h := sa.mpr s
    refine .inr ⟨c, h, ?_⟩
    have e : (d2f a).toNat - Format.binary32.sign = (d2f a).toNat % 2^31 := by
      rw [show Format.binary32.sign = 2^31 from rfl]; omega
    rw [e]
    rw [abs_of_nonpos (qa s)] at na
    rw [abs_of_nonpos t] at nb
    exact nb.between na (by linarith) (by linarith)
  · have s : ¬ 2^63 ≤ b.toNat := fun k => by linarith [qb k]
    have h := mt sb.mp s
    have t := pa (not_le.mp (mt sa.mpr h))
    refine .inl ⟨c, ?_⟩
    rw [abs_of_nonneg t, Nat.mod_eq_of_lt (not_le.mp h)] at na
    rw [abs_of_nonneg (pb (not_le.mp s)), Nat.mod_eq_of_lt (not_le.mp h)] at nb
    exact na.between nb av vb

/-- C compares the two results as numbers. For ends with one sign bit this compares the words. -/
theorem feq_word {a b : W64} (ha : finite a) (hb : finite b) (sign : 2^63 ≤ a.toNat ↔ 2^63 ≤ b.toNat)
    (h : feq (d2f a) (d2f b) = true) : d2f a = d2f b := by
  obtain ⟨na, sa⟩ := d2f_code ha
  obtain ⟨nb, sb⟩ := d2f_code hb
  have la := (d2f a).isLt
  have lb := (d2f b).isLt
  have wa := Ordered.word_of_nonnan .binary32 (d := (d2f a).toNat) la na.1
  have wb := Ordered.word_of_nonnan .binary32 (d := (d2f b).toNat) lb nb.1
  unfold feq Ordered.ordEq at h
  rw [decide_eq_true_eq] at h
  have h := h.2
  have m1 := na.1
  have m2 := nb.1
  apply BitVec.eq_of_toNat_eq
  rw [show EFT.Lane.F = Format.binary32 from rfl, wa, wb] at h
  unfold Ordered.signed Ordered.zero at h
  rw [show Format.binary32.sign = 2^31 from rfl, show Format.binary32.inf = 0x7f800000 from rfl] at *
  by_cases s : 2^63 ≤ a.toNat
  · have t := sign.mp s
    have := sa.mpr s
    have := sb.mpr t
    simp only [decide_eq_true_eq, ‹2^31 ≤ (d2f a).toNat›, ‹2^31 ≤ (d2f b).toNat›, ↓reduceIte] at h
    omega
  · have t := mt sign.mpr s
    have x := mt sa.mp s
    have y := mt sb.mp t
    simp only [decide_eq_true_eq, x, y, ↓reduceIte] at h
    omega

/-- One product with a constant near 1, for a number far from underflow and overflow. -/
private theorem mul_one_near {d c : W64} (hd : finite d) (hc : finite c) (lo : 1/2^1000 ≤ |real64 d|)
    (hi : |real64 d| ≤ 2^1000) (c1 : 1/2 ≤ real64 c) (c2 : real64 c ≤ 2) :
    finite (dmul d c) ∧ |real64 (dmul d c) - real64 d * real64 c| ≤ |real64 d * real64 c|/2^53 := by
  have c0 : 0 ≤ real64 c := by linarith
  have h := dmul_rounded hd hc
  have m : |real64 d * real64 c| = |real64 d| * real64 c := by rw [abs_mul, abs_of_nonneg c0]
  have f := h.finite (by
    rw [m]
    calc _ ≤ (2:ℝ)^1000 * 2 := mul_le_mul hi c2 c0 (by positivity)
      _ = 2^1001 := by rw [← pow_succ]
      _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨f, h.error_normal f ?_⟩
  rw [m]
  calc (1:ℝ)/2^1022 ≤ 1/2^1001 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    _ = 1/2^1000 * (1/2) := by rw [pow_succ, one_div_mul_one_div]
    _ ≤ _ := mul_le_mul lo c1 (by norm_num) (abs_nonneg _)

/-- The two products enclose the exact number. -/
private theorem enclose {d v p q x y u : ℝ} (pos : 0 < v) (err : |d - v| ≤ u*v)
    (u1 : u ≤ 1/4) (hx : |x - d*p| ≤ |d*p|/2^53) (hy : |y - d*q| ≤ |d*q|/2^53) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (low : (1+u)*(1+1/2^53)*p ≤ 1) (high : 1 ≤ (1-u)*(1-1/2^53)*q) : x ≤ v ∧ v ≤ y := by
  have uv := mul_le_mul_of_nonneg_right u1 pos.le
  have e := abs_le.mp err
  have d0 : 0 ≤ d := by linarith
  rw [abs_of_nonneg (mul_nonneg d0 p0)] at hx
  rw [abs_of_nonneg (mul_nonneg d0 q0)] at hy
  have hx := (abs_le.mp hx).2
  have hy := (abs_le.mp hy).1
  have a := mul_le_mul_of_nonneg_right (show d ≤ (1+u)*v by linarith) p0
  have b := mul_le_mul_of_nonneg_right (show (1-u)*v ≤ d by linarith) q0
  have c := mul_le_mul_of_nonneg_right low pos.le
  have g := mul_le_mul_of_nonneg_right high pos.le
  constructor <;> linarith

/-- **The rounding test for binary32.** `d` has the relative error `u`, and `(float)(d * a)` and
`(float)(d * b)` are the same word, an infinity included. Then that word is the rounding of `v`.
The constants need `a ≤ 1/((1+u)(1+2^-53))` and `b ≥ 1/((1-u)(1-2^-53))`; for `u ≤ 2^-30`
the choice `1 ∓ u'` with `u' ≥ u + 2^-52` will do (`margin`). -/
theorem rounds32_test {d a b : W64} {v u : ℝ} (hd : finite d) (ha : finite a) (hb : finite b)
    (err : |real64 d - v| ≤ u*|v|) (u0 : 0 ≤ u) (u1 : u ≤ 1/4) (lo : 1/2^1000 ≤ |real64 d|)
    (hi : |real64 d| ≤ 2^1000) (a1 : 1/2 ≤ real64 a) (b1 : real64 b ≤ 2)
    (low : (1+u)*(1+1/2^53)*real64 a ≤ 1) (high : 1 ≤ (1-u)*(1-1/2^53)*real64 b)
    (same : d2f (dmul d a) = d2f (dmul d b)) : Rounds32 v (d2f (dmul d a)) := by
  have a2 : real64 a ≤ 2 := by
    have : real64 a ≤ (1+u)*(1+1/2^53)*real64 a :=
      le_mul_of_one_le_left (by linarith) (by nlinarith)
    linarith
  have b2 : 1/2 ≤ real64 b := by
    by_contra n
    have : (1-u)*(1-1/2^53) ≤ 1 := by nlinarith
    have : (1-u)*(1-1/2^53)*real64 b ≤ 1 * (1/2) :=
      mul_le_mul_of_nonneg this (not_le.mp n).le (by apply mul_nonneg <;> linarith) (by norm_num)
    linarith
  obtain ⟨fa, ea⟩ := mul_one_near hd ha lo hi a1 a2
  obtain ⟨fb, eb⟩ := mul_one_near hd hb lo hi b2 b1
  have d0 : 0 < |real64 d| := lt_of_lt_of_le (by positivity) lo
  have ne : v ≠ 0 := by
    rintro rfl
    rw [sub_zero, abs_zero, mul_zero] at err
    linarith
  rcases lt_or_gt_of_ne ne with c | c
  · rw [abs_of_neg c, ← abs_neg, show -(real64 d - v) = -real64 d - -v by ring] at err
    rw [← abs_neg, show -(real64 (dmul d a) - real64 d * real64 a) =
      -real64 (dmul d a) - -real64 d * real64 a by ring, ← abs_neg (real64 d * real64 a),
      ← neg_mul] at ea
    rw [← abs_neg, show -(real64 (dmul d b) - real64 d * real64 b) =
      -real64 (dmul d b) - -real64 d * real64 b by ring, ← abs_neg (real64 d * real64 b),
      ← neg_mul] at eb
    obtain ⟨p, q⟩ := enclose (neg_pos.mpr c) err u1 ea eb (by linarith) (by linarith) low high
    rw [same]
    exact rounds32_between fb fa (by linarith) (by linarith) ne same.symm
  · rw [abs_of_pos c] at err
    obtain ⟨p, q⟩ := enclose c err u1 ea eb (by linarith) (by linarith) low high
    exact rounds32_between fa fb p q ne same

/-- The product with a positive constant has the sign of `d`. -/
private theorem mul_sign {d c : W64} (e : |real64 (dmul d c) - real64 d * real64 c| ≤
    |real64 d * real64 c|/2^53) (d0 : real64 d ≠ 0) (c0 : 0 < real64 c) :
    2^63 ≤ (dmul d c).toNat ↔ real64 d < 0 := by
  obtain ⟨-, p, q⟩ := real64_code (dmul d c)
  have e := abs_le.mp e
  rcases lt_or_gt_of_ne d0 with n | n
  · have m := mul_neg_of_neg_of_pos n c0
    rw [abs_of_neg m] at e
    exact iff_of_true (by by_contra k; linarith [p (not_le.mp k)]) n
  · have m := mul_pos n c0
    rw [abs_of_pos m] at e
    exact iff_of_false (fun k => by linarith [q k]) (by linarith)

/-- The same test with the comparison `==` of C in place of equal words. -/
theorem rounds32_test_eq {d a b : W64} {v u : ℝ} (hd : finite d) (ha : finite a) (hb : finite b)
    (err : |real64 d - v| ≤ u*|v|) (u0 : 0 ≤ u) (u1 : u ≤ 1/4) (lo : 1/2^1000 ≤ |real64 d|)
    (hi : |real64 d| ≤ 2^1000) (a1 : 1/2 ≤ real64 a) (a2 : real64 a ≤ 2) (b1 : 1/2 ≤ real64 b)
    (b2 : real64 b ≤ 2) (low : (1+u)*(1+1/2^53)*real64 a ≤ 1)
    (high : 1 ≤ (1-u)*(1-1/2^53)*real64 b)
    (same : feq (d2f (dmul d a)) (d2f (dmul d b)) = true) : Rounds32 v (d2f (dmul d a)) := by
  have d0 : real64 d ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) lo)
  obtain ⟨fa, ea⟩ := mul_one_near hd ha lo hi a1 a2
  obtain ⟨fb, eb⟩ := mul_one_near hd hb lo hi b1 b2
  exact rounds32_test hd ha hb err u0 u1 lo hi a1 b2 low high (feq_word fa fb
    ((mul_sign ea d0 (by linarith)).trans (mul_sign eb d0 (by linarith)).symm) same)

/-- Constants `1 - w` and `1 + w` leave room for an error `u` and the two roundings. -/
theorem margin {u w p q : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1/2^30) (h : u + 1/2^52 ≤ w) (hp : p ≤ 1 - w)
    (hq : 1 + w ≤ q) : (1+u)*(1+1/2^53)*p ≤ 1 ∧ 1 ≤ (1-u)*(1-1/2^53)*q := by
  have s0 : 0 ≤ (1+u)*(1+1/2^53) := by positivity
  have t0 : 0 ≤ (1-u)*(1-1/2^53) := by apply mul_nonneg <;> linarith
  have a := mul_le_mul_of_nonneg_left (hp.trans (sub_le_sub_left h 1)) s0
  have b := mul_le_mul_of_nonneg_left ((add_le_add_right h 1).trans hq) t0
  have uu : u*u ≤ 1/2^30*u := mul_le_mul_of_nonneg_right u1 u0
  have u3 : 0 ≤ u*u := mul_nonneg u0 u0
  constructor
  · refine a.trans ?_
    ring_nf
    linarith
  · refine le_trans ?_ b
    ring_nf
    linarith

end AsIfReal.Math64
