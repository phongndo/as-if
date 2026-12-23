import AsIfReal.Math64.Exact
import AsIfReal.Math64.Convert

/-!
The rounding test for a binary32 result from a binary64 number `d` with a relative error bound:
`(float)(d * a)` against `(float)(d * b)` for constants `a < 1 < b`. When both are the same word,
that word is the rounding of the exact result `v` (`rounds32_test`, for either sign). `round32_cases`
is for `v > 0` and the constants `1 - 2^-k` and `1 + 2^-k`. It also says what is known when the test
fails: the two words are neighbors and `v` lies between them, so one comparison with their midpoint
decides.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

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

/-! Both outcomes of the test, for a positive number. -/

/-- A code is at most `2n` times the distance to the next one, less one distance. -/
private theorem point_gap {f : Format} (i : ℕ) : point f (i+1) ≤ 2*f.n*gap f i := by
  have h : value f.n (i+1) ≤ 2*f.n*spacing f.n i := by
    rw [step f.nt]; exact EFT.room f i
  have h : (value f.n (i+1) : ℝ) ≤ 2*f.n*spacing f.n i := by exact_mod_cast h
  unfold point gap
  rw [← mul_div_assoc]
  gcongr

/-- An interval that is short against the distance of the words around it holds one midpoint at
most. -/
private theorem split_near {f : Format} {A B v : ℝ} {m n : ℕ} (hA : Nearest f A m) (hB : Nearest f B n)
    (av : A ≤ v) (vb : v ≤ B) (short : 4*f.n*(B - A) < A) (ne : m ≠ n) :
    n = m+1 ∧ m < f.inf ∧ point f m < v ∧ v < point f (m+1) := by
  have le := hA.mono hB (av.trans vb)
  have top := hB.1
  have n0 : (0:ℝ) < f.n := by exact_mod_cast f.nt
  have AB : 0 ≤ B - A := by linarith
  have up : A ≤ cut f m := by
    by_contra c
    exact Nat.lt_irrefl _ ((hA.2 m (by omega)).mpr (.inl (not_le.mp c)))
  have low {i : ℕ} (h : i < n) : cut f i ≤ B := by
    rcases (hB.2 i (by omega)).mp h with c | c
    exacts [c.le, c.1.le]
  have g := gap_pos (f := f) m
  have small : 2*(B - A) < gap f m := by
    have a := point_gap (f := f) m
    have b := cut_lt_point (f := f) (Nat.lt_succ_self m)
    have : f.n*(4*(B-A)) < f.n*(2*gap f m) := by linarith
    have := lt_of_mul_lt_mul_left this n0.le
    linarith
  have c := low (show m < n by omega)
  have eq : n = m+1 := by
    by_contra h
    have d := low (show m+1 < n by omega)
    have g' := gap_pos (f := f) (m+1)
    rw [cut_eq, point_succ (m+1), point_succ m] at d
    rw [cut_eq, point_succ m] at up
    linarith
  rw [cut_eq, point_succ] at c up
  refine ⟨eq, by omega, ?_, ?_⟩
  · linarith
  · rw [point_succ]; linarith

/-- The code of an infinity stands for the number after the largest finite one. -/
theorem point32_inf : point .binary32 0x7f800000 = 2^128 := by
  have h : value Format.binary32.n 0x7f800000 = 2^277 := by decide +kernel
  unfold point
  rw [h, show Format.binary32.q = 149 from rfl, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_iff (by positivity), ← pow_add]

/-- The largest finite number is one distance, `2^104`, below that. -/
theorem point32_top : point .binary32 0x7f7fffff = 2^128 - 2^104 := by
  have g : gap .binary32 0x7f7fffff = 2^104 := by
    have h : spacing Format.binary32.n 0x7f7fffff = 2^253 := by decide +kernel
    unfold gap
    rw [h, show Format.binary32.q = 149 from rfl, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_iff (by positivity), ← pow_add]
  have h := point_succ (f := .binary32) 0x7f7fffff
  rw [g, show 0x7f7fffff + 1 = 0x7f800000 from rfl, point32_inf] at h
  exact eq_sub_of_add_eq h.symm

/-- Beyond every midpoint. -/
private theorem nearest32_large {v : ℝ} (h : 2^999 ≤ v) : Nearest .binary32 v 0x7f800000 := by
  refine ⟨le_rfl, fun i hi => iff_of_true hi (.inl ?_)⟩
  have hi : i < 0x7f800000 := hi
  refine (cut_lt_point hi).trans_le (le_trans (le_of_eq point32_inf) (le_trans ?_ h))
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- Below every midpoint. -/
private theorem nearest32_small {v : ℝ} (h : v ≤ 1/2^999) : Nearest .binary32 v 0 := by
  refine ⟨Nat.zero_le _, fun i _ => iff_of_false (Nat.not_lt_zero _) ?_⟩
  have c : (1:ℝ)/2^999 < cut .binary32 i := by
    refine lt_of_lt_of_le ?_ (cut_le (Nat.zero_le i))
    have e : cut .binary32 0 = 1/2^150 := by
      unfold cut
      rw [show value Format.binary32.n 0 + value Format.binary32.n (0+1) = 1 by decide +kernel,
        show Format.binary32.q + 1 = 150 from rfl, Nat.cast_one]
    rw [e]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by norm_num))
  rintro (g | g) <;> linarith [g]

/-- The conversion of a number that is not negative, or of positive infinity, as a code. -/
private theorem d2f_nonneg {a : W64} (ha : finite a) (s : a.toNat < 2^63) :
    Nearest .binary32 (real64 a) (d2f a).toNat := by
  obtain ⟨n, t⟩ := d2f_code ha
  obtain ⟨-, p, -⟩ := real64_code a
  have h := mt t.mp (not_le.mpr s)
  rwa [Nat.mod_eq_of_lt (not_le.mp h), abs_of_nonneg (p s)] at n

/-- **Both outcomes of the rounding test for binary32**, for every finite `d > 0`, from underflow to
overflow. `m` and `n` are the codes of `(float)(d * a)` and `(float)(d * b)`.

* If they are equal, `m` is the rounding of `v`. It may be 0 or the infinity.
* Otherwise `n = m+1`, and `v` lies strictly between the numbers with these codes. If `n` is the
  infinity, `0x7f800000`, then `point .binary32 n` is `2^128` (`point32_inf`): `v` is above the
  largest finite number and below `2^128`, and it may round to either.

The condition on `k` leaves room for the error `u` of `d` and for the rounding of the products. -/
theorem round32_cases {d a b : W64} {v u : ℝ} {k : ℕ} (hd : finite d) (d0 : 0 < real64 d)
    (v0 : 0 < v) (err : |real64 d - v| ≤ u*v) (k30 : 30 ≤ k) (room : u + 1/2^52 ≤ 1/2^k)
    (ha : finite a) (hb : finite b) (ea : real64 a = 1 - 1/2^k) (eb : real64 b = 1 + 1/2^k) :
    let m := (d2f (dmul d a)).toNat
    let n := (d2f (dmul d b)).toNat
    (m = n → Nearest .binary32 v m) ∧
      (m ≠ n → n = m+1 ∧ m < 0x7f800000 ∧ point .binary32 m < v ∧ v < point .binary32 (m+1)) := by
  have w0 : (0:ℝ) < 1/2^k := by positivity
  have w1 : (1:ℝ)/2^k ≤ 1/2^30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) k30)
  generalize (1:ℝ)/2^k = w at *
  have u0 : 0 ≤ u := by
    by_contra c
    have := mul_neg_of_neg_of_pos (not_le.mp c) v0
    linarith [abs_nonneg (real64 d - v)]
  have u1 : u ≤ 1/2^30 := by linarith
  have uv := mul_le_mul_of_nonneg_right u1 v0.le
  have e := abs_le.mp err
  have da := dmul_rounded hd ha
  have db := dmul_rounded hd hb
  have a0 : 0 < real64 d * real64 a := mul_pos d0 (by rw [ea]; linarith)
  have b0 : 0 < real64 d * real64 b := mul_pos d0 (by rw [eb]; linarith)
  have wd := mul_le_mul_of_nonneg_left w1 d0.le
  have wd0 := mul_pos d0 w0
  have fa := (da.mono (rounded_self hd) (by rw [ea]; linarith))
  have pa := da.pos a0
  have pb := db.pos b0
  -- The magnitude of `d` decides between the test itself and the two trivial ranges.
  rcases lt_or_ge (real64 d) (1/2^1000) with small | lo
  · have t : (1:ℝ)/2^999 = 2*(1/2^1000) := by
      rw [show (1000:ℕ) = 999+1 from rfl, pow_succ]; field_simp
    have two : (2:ℝ)^(-999:ℤ) = 1/2^999 := by rw [zpow_neg, one_div]; rfl
    have T : (0:ℝ) < 1/2^1000 := by positivity
    have la := da.le_pow (e := -999) (by norm_num) (by norm_num) (by
      rw [two, abs_of_pos a0, ea, t]; linarith)
    have lb := db.le_pow (e := -999) (by norm_num) (by norm_num) (by
      rw [two, abs_of_pos b0, eb, t]; linarith)
    rw [two] at la lb
    have one : (1:ℝ)/2^999 ≤ 2^1023 := by
      refine le_trans ?_ (one_le_pow₀ (n := 1023) (show (1:ℝ) ≤ 2 by norm_num))
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have na := d2f_nonneg (da.finite (by rw [abs_of_pos a0, ea]; linarith)) pa
    have nb := d2f_nonneg (db.finite (by rw [abs_of_pos b0, eb]; linarith)) pb
    have za := na.unique (nearest32_small ((le_abs_self _).trans la))
    have zb := nb.unique (nearest32_small ((le_abs_self _).trans lb))
    refine ⟨fun _ => ?_, fun ne => absurd (za.trans zb.symm) ne⟩
    rw [za]
    exact nearest32_small (by linarith)
  rcases lt_or_ge (2^1000) (real64 d) with large | hi
  · have t : (2:ℝ)^1000 = 2*2^999 := pow_succ' 2 999
    have T : (0:ℝ) < 2^999 := by positivity
    obtain ⟨c, fc, hc⟩ := exists_pow (e := 999) (by norm_num) (by norm_num)
    have hc : real64 c = 2^999 := hc
    have code {x : W64} {z : ℝ} (h : Rounded64 z x) (s : x.toNat < 2^63) (z0 : 2^999 ≤ z) :
        (d2f x).toNat = 0x7f800000 := by
      by_cases f : finite x
      · refine (d2f_nonneg f s).unique (nearest32_large ?_)
        have := h.word_le fc (by rw [hc]; exact z0)
        rwa [hc] at this
      · have top := h.near.1
        have f := mt finite_code.mpr f
        rw [Nat.mod_eq_of_lt s] at top f
        have : x = posInf := by
          apply BitVec.eq_of_toNat_eq
          exact le_antisymm top (not_lt.mp f)
        rw [this, d2f_special.2.2.1]
        rfl
    have za := code da pa (by rw [ea]; linarith)
    have zb := code db pb (by rw [eb]; linarith)
    refine ⟨fun _ => ?_, fun ne => absurd (za.trans zb.symm) ne⟩
    rw [za]
    exact nearest32_large (by linarith)
  have d1 := abs_of_pos d0
  obtain ⟨ga, xa⟩ := mul_one_near hd ha (by rwa [d1]) (by rwa [d1]) (by rw [ea]; linarith)
    (by rw [ea]; linarith)
  obtain ⟨gb, xb⟩ := mul_one_near hd hb (by rwa [d1]) (by rwa [d1]) (by rw [eb]; linarith)
    (by rw [eb]; linarith)
  have mg := margin u0 u1 room ea.le eb.ge
  obtain ⟨av, vb⟩ := enclose v0 err (by linarith) xa xb (by rw [ea]; linarith) (by rw [eb]; linarith)
    mg.1 mg.2
  have na := d2f_nonneg ga pa
  have nb := d2f_nonneg gb pb
  refine ⟨fun eq => ?_, fun ne => ?_⟩
  · rw [← eq] at nb
    exact na.between nb av vb
  · refine split_near na nb av vb ?_ ne
    rw [abs_of_pos a0] at xa
    rw [abs_of_pos b0] at xb
    have xa := abs_le.mp xa
    have xb := abs_le.mp xb
    rw [ea] at xa
    rw [eb] at xb
    rw [show Format.binary32.n = 2^23 from rfl, Nat.cast_pow, Nat.cast_ofNat]
    linarith

end AsIfReal.Math64
