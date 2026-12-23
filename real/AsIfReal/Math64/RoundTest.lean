import AsIfReal.Math64.Exact

/-!
The rounding test for a binary64 result from a double-double `hi + lo` with an error bound:
`hi + (lo - e)` against `hi + (lo + e)`, computed in binary64. When both are the same number, that
number is the rounding of the exact result `v`. `rounded64_test` says how much of `e` the test
itself takes: the bound `d` for `|v - (hi + lo)|` needs `d + (|lo| + e)/2^53 ≤ e`, because `lo - e`
and `lo + e` are rounded too. The two final sums are rounded once and are what the test compares.

`Rounded64.scale` is the step after the test when the result still has to be multiplied by a power
of two. It holds for normal results only. A subnormal result has fewer bits, and rounding it a
second time may go wrong.

A test that fails says nothing about the result.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {v s t : ℝ} {x y : W64}

/-! The test. -/

/-- **Both ends of an interval round to one word**, so every number in it does. -/
theorem rounded64_between (hs : Rounded64 s y) (ht : Rounded64 t y) (sv : s ≤ v) (vt : v ≤ t) :
    Rounded64 v y := by
  refine ⟨?_, fun p => ht.pos (p.trans_le vt), fun n => hs.neg (sv.trans_lt n)⟩
  have zero {w : ℝ} (hw : Rounded64 w y) (z : w = 0) : y.toNat % 2^63 = 0 := by
    have := hw.near
    rw [z, abs_zero] at this
    exact this.zero
  rcases lt_trichotomy v 0 with c | c | c
  · have s0 := sv.trans_lt c
    have near := hs.near
    rw [abs_of_neg s0] at near
    rw [abs_of_neg c]
    rcases le_or_gt t 0 with t0 | t0
    · have nt := ht.near
      rw [abs_of_nonpos t0] at nt
      exact nt.between near (by linarith) (by linarith)
    · have := hs.neg s0
      have := ht.pos t0
      omega
  · have m : y.toNat % 2^63 = 0 := by
      rcases sv.trans_eq c |>.lt_or_eq with s0 | s0
      · rcases (c.symm.trans_le vt).lt_or_eq with t0 | t0
        · have := hs.neg s0
          have := ht.pos t0
          omega
        · exact zero ht t0.symm
      · exact zero hs s0
    rw [m, c, abs_zero]
    have := nearest_point (f := .binary64) (Nat.zero_le _)
    rwa [point_zero] at this
  · have t0 := c.trans_le vt
    have near := ht.near
    rw [abs_of_pos t0] at near
    rw [abs_of_pos c]
    rcases le_or_gt 0 s with s0 | s0
    · have ns := hs.near
      rw [abs_of_nonneg s0] at ns
      exact ns.between near (by linarith) (by linarith)
    · have := hs.neg s0
      have := ht.pos t0
      omega

/-- C compares the results as numbers. That compares the words, except for zeros. -/
theorem deq_word (hx : x.toNat % 2^63 ≤ 0x7ff0000000000000)
    (hy : y.toNat % 2^63 ≤ 0x7ff0000000000000)
    (h : deq x y = true) : x = y ∨ (x.toNat % 2^63 = 0 ∧ y.toNat % 2^63 = 0) := by
  have lx := x.isLt
  have ly := y.isLt
  have wx := Ordered.word_of_nonnan .binary64 (d := x.toNat) lx hx
  have wy := Ordered.word_of_nonnan .binary64 (d := y.toNat) ly hy
  unfold deq Ordered.ordEq at h
  rw [decide_eq_true_eq] at h
  have h := h.2
  rw [wx, wy] at h
  unfold Ordered.signed Ordered.zero at h
  rw [show Format.binary64.sign = 2^63 from rfl,
    show Format.binary64.inf = 0x7ff0000000000000 from rfl] at h
  by_cases s : 2^63 ≤ x.toNat <;> by_cases t : 2^63 ≤ y.toNat <;>
    simp only [decide_eq_true_eq, s, t, ↓reduceIte] at h
  · exact .inl (BitVec.eq_of_toNat_eq (by omega))
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inl (BitVec.eq_of_toNat_eq (by omega))

/-- **The test for any two ends**: `hi + a` and `hi + b` are computed in binary64 and compared with
`==`, and `v` lies between the exact sums. The words `a` and `b` may come from any operations. -/
theorem rounded64_ends {hi a b : W64} (fh : finite hi) (fa : finite a) (fb : finite b)
    (low : real64 hi + real64 a ≤ v) (high : v ≤ real64 hi + real64 b)
    (same : deq (dadd hi a) (dadd hi b) = true) : Rounded64 v (dadd hi a) := by
  have ha := dadd_rounded fh fa
  have hb := dadd_rounded fh fb
  rcases deq_word ha.near.1 hb.near.1 same with e | ⟨za, zb⟩
  · rw [← e] at hb
    exact rounded64_between ha hb low high
  · have zero {c : W64} (fc : finite c) (h : Rounded64 (real64 hi + real64 c) (dadd hi c))
        (z : (dadd hi c).toNat % 2^63 = 0) : real64 hi + real64 c = 0 := by
      have f : finite (dadd hi c) := by
        rw [finite_code, z]; decide
      have e := h.error_int f (n := Float64.val hi + Float64.val c) (by
        rw [real64, real64, Int.cast_add, add_div])
      have r : real64 (dadd hi c) = 0 := by
        rw [← abs_eq_zero, (real64_code _).1, z, point_zero]
      rw [r, zero_sub, abs_neg] at e
      have := abs_nonneg (real64 hi + real64 c)
      exact abs_eq_zero.mp (by linarith)
    have sa := zero fa ha za
    have sb := zero fb hb zb
    rw [sa] at low ha
    rw [sb] at high
    rwa [show v = 0 from le_antisymm high low]

/-- **The rounding test for binary64.** `hi + lo` is within `d` of `v`. The bound `e` of the test
must be larger than `d` by the rounding errors of `lo - e` and `lo + e`. -/
theorem rounded64_test {hi lo e : W64} {d : ℝ} (fh : finite hi) (fl : finite lo) (fe : finite e)
    (rl : |real64 lo| ≤ 2^1000) (re : real64 e ≤ 2^1000)
    (err : |v - (real64 hi + real64 lo)| ≤ d)
    (room : d + (|real64 lo| + real64 e)/2^53 ≤ real64 e)
    (same : deq (dadd hi (dsub lo e)) (dadd hi (dadd lo e)) = true) :
    Rounded64 v (dadd hi (dsub lo e)) := by
  have d0 := (abs_nonneg _).trans err
  have l0 := abs_nonneg (real64 lo)
  have e0 : 0 ≤ real64 e := by
    by_contra c
    have : (|real64 lo| + real64 e)/2^53 ≥ real64 e/2^53 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    linarith
  have big : (2:ℝ)^1000 + 2^1000 ≤ 2^1023 := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have ae := abs_of_nonneg e0
  have ts : |real64 lo - real64 e| ≤ |real64 lo| + real64 e := by
    have := abs_sub (real64 lo) (real64 e); rwa [ae] at this
  have ta : |real64 lo + real64 e| ≤ |real64 lo| + real64 e := by
    have := abs_add_le (real64 lo) (real64 e); rwa [ae] at this
  obtain ⟨f1, e1⟩ := dsub_spec fl fe (by linarith)
  obtain ⟨f2, e2⟩ := dadd_spec fl fe (by linarith)
  have e1 := abs_le.mp (e1.trans (div_le_div_of_nonneg_right ts (by positivity)))
  have e2 := abs_le.mp (e2.trans (div_le_div_of_nonneg_right ta (by positivity)))
  have err := abs_le.mp err
  exact rounded64_ends fh f1 f2 (by linarith) (by linarith) same

/-! A power of two after the test. -/

namespace RoundTest

/-- Normal codes: `j` binades up is a factor of `2^j`. -/
theorem point_shift {f : Format} {i : ℕ} (hi : f.n ≤ i) (j : ℕ) :
    point f (i + j*f.n) = point f i * 2^j := by
  have q : (i + j*f.n)/f.n = i/f.n + j := Nat.add_mul_div_right _ _ f.nt
  have r : (i + j*f.n)%f.n = i%f.n := Nat.add_mul_mod_self_right _ _ _
  have p : 1 ≤ i/f.n := (Nat.one_le_div_iff f.nt).mpr hi
  have e : value f.n (i + j*f.n) = value f.n i * 2^j := by
    unfold value spacing
    rw [q, r, ite_eq_right (by omega), ite_eq_right (by omega),
      show i/f.n + j - 1 = i/f.n - 1 + j by omega,
      pow_add, mul_assoc]
  unfold point
  rw [e]
  push_cast
  ring

theorem cut_shift {f : Format} {i : ℕ} (hi : f.n ≤ i) (j : ℕ) :
    cut f (i + j*f.n) = cut f i * 2^j := by
  rw [cut_eq, cut_eq, point_shift hi, show i + j*f.n + 1 = i + 1 + j*f.n by omega,
    point_shift (by omega)]
  ring

/-- The two comparisons that decide a rounding. -/
theorem nearest_iff {f : Format} {m : ℕ} (m0 : 0 < m) (hm : m < f.inf) : Nearest f v m ↔
    (cut f (m-1) < v ∨ (cut f (m-1) = v ∧ (m-1) % 2 = 1)) ∧
      ¬(cut f m < v ∨ (cut f m = v ∧ m % 2 = 1)) := by
  constructor
  · intro h
    exact ⟨(h.2 (m-1) (by omega)).mp (by omega), mt (h.2 m hm).mpr (Nat.lt_irrefl _)⟩
  · rintro ⟨a, b⟩
    have lo : cut f (m-1) ≤ v := by rcases a with a | a; exacts [a.le, a.1.le]
    have hi : v ≤ cut f m := by by_contra c; exact b (.inl (not_le.mp c))
    refine ⟨hm.le, fun i _ => ?_⟩
    rcases Nat.lt_trichotomy (i+1) m with c | c | c
    · exact iff_of_true (by omega) (.inl ((cut_lt (by omega)).trans_le lo))
    · obtain rfl : i = m-1 := by omega
      exact iff_of_true (by omega) a
    · refine iff_of_false (by omega) ?_
      rcases Nat.eq_or_lt_of_le (show m ≤ i by omega) with rfl | lt
      · exact b
      · have := cut_lt (f := f) lt
        rintro (g | g) <;> linarith [g]

/-- Rounding commutes with a power of two while the results stay normal. -/
theorem nearest_shift {m j : ℕ} (m0 : 2^53 ≤ m) (hm : m + j*2^52 < 0x7ff0000000000000) :
    Nearest .binary64 (v * 2^j) (m + j*2^52) ↔ Nearest .binary64 v m := by
  have p : (0:ℝ) < 2^j := by positivity
  have c1 : cut .binary64 (m-1 + j*2^52) = cut .binary64 (m-1) * 2^j :=
    cut_shift (f := .binary64) (show 2^52 ≤ m-1 by omega) j
  have c2 : cut .binary64 (m + j*2^52) = cut .binary64 m * 2^j :=
    cut_shift (f := .binary64) (show 2^52 ≤ m by omega) j
  rw [nearest_iff (by omega) (show m + j*2^52 < Format.binary64.inf from hm),
    nearest_iff (by omega) (show m < Format.binary64.inf from by
      rw [show Format.binary64.inf = 0x7ff0000000000000 from rfl]; omega),
    show m + j*2^52 - 1 = m-1 + j*2^52 by omega, c1, c2,
    mul_lt_mul_iff_left₀ p, mul_left_inj' p.ne',
    mul_lt_mul_iff_left₀ p, mul_left_inj' p.ne', show (m-1 + j*2^52) % 2 = (m-1) % 2 by omega,
    show (m + j*2^52) % 2 = m % 2 by omega]

end RoundTest

open RoundTest in
/-- **A power of two after the rounding.** `y` is the rounding of `v`, and `y * 2^k` is computed in
binary64. The product is exact, and it is the rounding of `v * 2^k`, when `y` and the product are at
least `2^-1021` and the product at most `2^1023` in magnitude. -/
theorem Rounded64.scale (h : Rounded64 v y) (fy : Float64.finite y) {p : W64}
    (fp : Float64.finite p) {k : ℤ} (hp : real64 p = 2^k) (n1 : 1/2^1021 ≤ |real64 y|)
    (n2 : 1/2^1021 ≤ |real64 y| * 2^k) (top : |real64 y| * 2^k ≤ 2^1023) :
    Rounded64 (v * 2^k) (dmul y p) ∧ Float64.finite (dmul y p) ∧
      real64 (dmul y p) = real64 y * 2^k := by
  have P : (0:ℝ) < 2^k := by positivity
  have size : |real64 y * 2^k| = |real64 y| * 2^k := by rw [abs_mul, abs_of_pos P]
  obtain ⟨fz, ez⟩ := dmul_pow fy fp hp (by rwa [size]) (.inl (by
    rw [size]
    refine le_trans ?_ n2
    rw [show (-1022:ℤ) = -(1022:ℕ) from rfl, zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨?_, fz, ez⟩
  obtain ⟨cy, py, qy⟩ := real64_code y
  obtain ⟨cz, pz, qz⟩ := real64_code (dmul y p)
  have y0 : (0:ℝ) < |real64 y| := lt_of_lt_of_le (by positivity) n1
  have least : point .binary64 (2^53) = 1/2^1021 := by
    have h : value Format.binary64.n (2^53) = 2^53 := by decide +kernel
    unfold point
    rw [h, show Format.binary64.q = 53 + 1021 from rfl, pow_add, Nat.cast_pow, Nat.cast_ofNat,
      div_mul_eq_div_div, div_self (by positivity)]
  have codes : point .binary64 ((dmul y p).toNat % 2^63) =
      point .binary64 (y.toNat % 2^63) * 2^k := by
    rw [← cz, ← cy, ez, size]
  rw [cy, ← least] at n1
  rw [← size, ← ez, cz, ← least] at n2
  have n1 := point_le_iff.mp n1
  have n2 := point_le_iff.mp n2
  have fy : y.toNat % 2^63 < 0x7ff0000000000000 := fy
  have fz : (dmul y p).toNat % 2^63 < 0x7ff0000000000000 := fz
  have same {i j : ℕ} (e : point .binary64 i = point .binary64 j) : i = j :=
    le_antisymm (point_le_iff.mp e.le) (point_le_iff.mp e.ge)
  refine ⟨?_, fun c => ?_, fun c => ?_⟩
  · have near := h.near
    rw [abs_mul, abs_of_pos P]
    generalize (dmul y p).toNat % 2^63 = z at *
    generalize y.toNat % 2^63 = m at *
    rcases le_total 0 k with c | c
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le c
      rw [zpow_natCast] at codes ⊢
      have e : z = m + j*2^52 := same (codes.trans (point_shift (f := .binary64)
        (show 2^52 ≤ m by omega) j).symm)
      rw [e] at fz ⊢
      exact (nearest_shift n1 fz).mpr near
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      obtain rfl : k = -(j:ℤ) := by omega
      have back (r : ℝ) : r * 2^(-(j:ℤ)) * 2^j = r := by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), neg_add_cancel,
          zpow_zero, mul_one]
      have e : m = z + j*2^52 := same (by
        rw [show z + j*2^52 = z + j*Format.binary64.n from rfl, point_shift (f := .binary64)
          (show 2^52 ≤ z by omega) j, codes, back])
      rw [e] at fy near
      refine (nearest_shift n2 fy).mp ?_
      rwa [back]
  · have v0 : 0 < v := (mul_pos_iff_of_pos_right P).mp c
    have := py (h.pos v0)
    by_contra g
    have := qz (not_lt.mp g)
    rw [ez] at this
    rw [abs_of_nonneg ‹0 ≤ real64 y›] at y0
    linarith [mul_pos y0 P]
  · have v0 : v < 0 := neg_of_mul_neg_left c P.le
    have := qy (h.neg v0)
    by_contra g
    have := pz (not_le.mp g)
    rw [ez] at this
    rw [abs_of_nonpos ‹real64 y ≤ 0›] at y0
    linarith [mul_pos y0 P]

/-- **The test with a scaled result**: `(hi + (lo - e)) * 2^k` is the rounding of `v * 2^k`. -/
theorem rounded64_test_scaled {hi lo e p : W64} {d : ℝ} {k : ℤ} (fh : finite hi) (fl : finite lo)
    (fe : finite e) (rl : |real64 lo| ≤ 2^1000) (re : real64 e ≤ 2^1000)
    (err : |v - (real64 hi + real64 lo)| ≤ d)
    (room : d + (|real64 lo| + real64 e)/2^53 ≤ real64 e)
    (same : deq (dadd hi (dsub lo e)) (dadd hi (dadd lo e)) = true)
    (fy : finite (dadd hi (dsub lo e))) (fp : finite p) (hp : real64 p = 2^k)
    (n1 : 1/2^1021 ≤ |real64 (dadd hi (dsub lo e))|)
    (n2 : 1/2^1021 ≤ |real64 (dadd hi (dsub lo e))| * 2^k)
    (top : |real64 (dadd hi (dsub lo e))| * 2^k ≤ 2^1023) :
    Rounded64 (v * 2^k) (dmul (dadd hi (dsub lo e)) p) :=
  ((rounded64_test fh fl fe rl re err room same).scale fy fp hp n1 n2 top).1

end AsIfReal.Math64
