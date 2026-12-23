import AsIfReal.Math64.ExpTable
import AsIfReal.Math64.Exact

/-!
**The common part of the exponentials.** `asif_m64_exp_core(rh, rl, j)` is `2^(j/128) * exp(rh+rl)`
with an error below `17/16 * 2^-70 * 2^(j/128)`: `core_spec`.
-/

namespace AsIfReal.Math64.ExpCore
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! Errors of products, and one operation with a bound for its exact result. -/

theorem mul_near {a A b B ea eb MA MB : ℝ} (h1 : |a - A| ≤ ea) (h2 : |b - B| ≤ eb)
    (m1 : |A| ≤ MA) (m2 : |B| ≤ MB) : |a*b - A*B| ≤ ea*MB + MA*eb + ea*eb := by
  have e1 : 0 ≤ ea := (abs_nonneg _).trans h1
  have M1 : 0 ≤ MA := (abs_nonneg _).trans m1
  calc |a*b - A*B| = |(a-A)*B + A*(b-B) + (a-A)*(b-B)| := by congr 1; ring
    _ ≤ |(a-A)*B| + |A*(b-B)| + |(a-A)*(b-B)| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by simp only [abs_mul]; gcongr

theorem near_trans {a b c d e : ℝ} (h1 : |a - b| ≤ d) (h2 : |b - c| ≤ e) : |a - c| ≤ d + e := by
  calc |a - c| = |(a - b) + (b - c)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

theorem add_near {a A b B d e : ℝ} (h1 : |a - A| ≤ d) (h2 : |b - B| ≤ e) :
    |(a + b) - (A + B)| ≤ d + e := by
  calc |(a + b) - (A + B)| = |(a - A) + (b - B)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

theorem size_near {a A e M : ℝ} (h : |a - A| ≤ e) (m : |A| ≤ M) : |a| ≤ M + e := by
  calc |a| = |A + (a - A)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add m h)

theorem size_mul {a b M N : ℝ} (h1 : |a| ≤ M) (h2 : |b| ≤ N) : |a*b| ≤ M*N := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem size_add {a b M N : ℝ} (h1 : |a| ≤ M) (h2 : |b| ≤ N) : |a+b| ≤ M+N :=
  (abs_add_le _ _).trans (add_le_add h1 h2)

variable {a b c : W64} {M v : ℝ}

theorem range (h : |v| ≤ M) (m : M ≤ 4) : |v| ≤ 2^1023 := by
  have : (2:ℝ)^2 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  linarith

theorem small : tiny ≤ 1/2^300 := tiny_le (by norm_num)

theorem add_op (ha : finite a) (hb : finite b) (h : |real64 a + real64 b| ≤ M) (m : M ≤ 4) :
    finite (dadd a b) ∧ |real64 (dadd a b) - (real64 a + real64 b)| ≤ M/2^53 := by
  obtain ⟨f, e⟩ := dadd_spec ha hb (range h m)
  exact ⟨f, e.trans (by gcongr)⟩

theorem sub_op (ha : finite a) (hb : finite b) (h : |real64 a - real64 b| ≤ M) (m : M ≤ 4) :
    finite (dsub a b) ∧ |real64 (dsub a b) - (real64 a - real64 b)| ≤ M/2^53 := by
  obtain ⟨f, e⟩ := dsub_spec ha hb (range h m)
  exact ⟨f, e.trans (by gcongr)⟩

theorem mul_op (ha : finite a) (hb : finite b) (h : |real64 a * real64 b| ≤ M) (m : M ≤ 4) :
    finite (dmul a b) ∧ |real64 (dmul a b) - real64 a * real64 b| ≤ M/2^53 + 1/2^300 := by
  obtain ⟨f, e⟩ := dmul_spec ha hb (range h m)
  exact ⟨f, e.trans (add_le_add (by gcongr) small)⟩

theorem fma_op (ha : finite a) (hb : finite b) (hc : finite c)
    (h : |real64 a * real64 b + real64 c| ≤ M) (m : M ≤ 4) : finite (dfma a b c) ∧
      |real64 (dfma a b c) - (real64 a * real64 b + real64 c)| ≤ M/2^53 + 1/2^300 := by
  obtain ⟨f, e⟩ := dfma_spec ha hb hc (range h m)
  exact ⟨f, e.trans (add_le_add (by gcongr) small)⟩

/-- The error is half a unit of the last place below a power of two. -/
theorem fma_pow (ha : finite a) (hb : finite b) (hc : finite c) {k : ℕ} (hk : k ≤ 1000)
    (h : |real64 a * real64 b + real64 c| ≤ 1/2^k) : finite (dfma a b c) ∧
      |real64 (dfma a b c) - (real64 a * real64 b + real64 c)| ≤ 1/2^(k+54) ∧
      |real64 (dfma a b c)| ≤ 1/2^k := by
  have r := dfma_rounded ha hb hc
  have one : (1:ℝ)/2^k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have f := r.finite (range h (one.trans (by norm_num)))
  have z (n : ℕ) : (1:ℝ)/2^n = 2^(-(n:ℤ)) := by rw [zpow_neg, zpow_natCast, one_div]
  rw [z] at h
  refine ⟨f, ?_, ?_⟩
  · have := r.error_pow f (e := -k) (by omega) h
    rwa [show -(k:ℤ) - 54 = -((k+54 : ℕ) : ℤ) by push_cast; ring, ← z] at this
  · rw [z]; exact r.le_pow (by omega) (by omega) h

/-- A constant from its significand. -/
theorem const {m : ℤ} {k n : ℕ} (h : Float64.val c = m * 2^k) (e : n + k = 1074) :
    real64 c = m/2^n := by
  unfold real64
  rw [h, ← e, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_mul_right _ _ (by positivity)]

/-! The series. -/

/-- `exp x - 1 - x` without its terms from `x^7` on. -/
noncomputable def tail (x : ℝ) : ℝ := x^3*(1/6 + x/24 + x^2*(1/120 + x/720)) + x^2/2

theorem exp_tail {x : ℝ} (h : |x| ≤ 0.00271) : |exp x - (1 + x + tail x)| ≤ 2.15/10^22 := by
  have s := exp_bound (h.trans (by norm_num)) (show 0 < 8 by norm_num)
  have e : ∑ m ∈ Finset.range 8, x^m/(m.factorial : ℝ) = 1 + x + tail x + x^7/5040 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, tail]; push_cast; ring
  rw [e] at s
  have t : |x|^8*((Nat.succ 8 : ℕ)/((Nat.factorial 8 : ℕ)*(8:ℕ)) : ℝ) ≤ 1/10^25 := by
    calc _ ≤ (0.00271:ℝ)^8*((Nat.succ 8 : ℕ)/((Nat.factorial 8 : ℕ)*(8:ℕ)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have u : |x^7/5040| ≤ 2.14/10^22 := by
    rw [abs_div, abs_pow, abs_of_pos (show (0:ℝ) < 5040 by norm_num)]
    calc |x|^7/5040 ≤ 0.00271^7/5040 := by gcongr
      _ ≤ _ := by norm_num
  have w : |(1 + x + tail x + x^7/5040) - (1 + x + tail x)| ≤ 2.14/10^22 := by
    rwa [add_sub_cancel_left]
  exact (near_trans (s.trans t) w).trans (by norm_num)

theorem tail_size {x : ℝ} (h : |x| ≤ 0.00271) :
    |x^3*(1/6 + x/24 + x^2*(1/120 + x/720))| ≤ 3.4/10^9 ∧ |x^2/2| ≤ 3.6721/10^6 := by
  have x2 : |x^2| ≤ 0.00271^2 := by rw [abs_pow]; gcongr
  have x3 : |x^3| ≤ 0.00271^3 := by rw [abs_pow]; gcongr
  have d (c : ℝ) (hc : 0 < c) : |x/c| ≤ 0.00271/c := by rw [abs_div, abs_of_pos hc]; gcongr
  constructor
  · refine (size_mul x3 (size_add (size_add (M := 1/6) (by norm_num [abs_of_pos]) (d 24 (by norm_num)))
      (size_mul x2 (size_add (M := 1/120) (by norm_num [abs_of_pos]) (d 720 (by norm_num)))))).trans ?_
    norm_num
  · rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc |x^2|/2 ≤ 0.00271^2/2 := by gcongr
      _ ≤ _ := by norm_num

/-! `exp(r) - 1 - rh` -/

/-- The words up to `q` in the C code. -/
def rest (rh rl : W64) : W64 :=
  dfma (dmul rh 0x3fe0000000000000#64) rh
    (dfma (dmul rh (dmul rh rh))
      (dfma (dmul rh rh) (dfma rh 0x3f56c16c16c16c17#64 0x3f81111111111111#64)
        (dfma rh 0x3fa5555555555555#64 0x3fc5555555555555#64)) (dfma rl rh rl))

theorem half_spec {rh : W64} (fh : finite rh) (hx : |real64 rh| ≤ 0.00271) :
    finite (dmul rh 0x3fe0000000000000#64) ∧
      |real64 (dmul rh 0x3fe0000000000000#64) - real64 rh/2| ≤ 1/2^300 := by
  have e : real64 0x3fe0000000000000#64 = 2^(-1:ℤ) := by
    rw [const (m := 1) (k := 1073) (n := 1) (by decide +kernel) (by norm_num)]; norm_num
  have h : real64 rh * 2^(-1:ℤ) = real64 rh/2 := by norm_num; ring
  obtain ⟨f, g⟩ := dmul_pow_error fh (b := 0x3fe0000000000000#64) (by unfold finite; decide) e (by
    rw [h, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact range (M := 1) (v := |real64 rh|/2) (by
      rw [abs_of_nonneg (by positivity)]; linarith) (by norm_num) |> (le_trans (le_abs_self _)))
  rw [h] at g
  exact ⟨f, g.trans small⟩

/-- The coefficients of the cubic part. -/
theorem coeff_spec {rh s : W64} (fh : finite rh) (fs : finite s) (hx : |real64 rh| ≤ 0.00271)
    (hs : |real64 s - real64 rh^2| ≤ 1/2^69) :
    let c := dfma s (dfma rh 0x3f56c16c16c16c17#64 0x3f81111111111111#64)
      (dfma rh 0x3fa5555555555555#64 0x3fc5555555555555#64)
    finite c ∧ |real64 c - (1/6 + real64 rh/24 + real64 rh^2*(1/120 + real64 rh/720))| ≤ 1/2^53 := by
  have c3 : |real64 0x3fc5555555555555#64 - 1/6| ≤ 1/2^56 := by
    rw [const (m := 0x15555555555555) (k := 1019) (n := 55) (by decide +kernel) (by norm_num)]
    norm_num [abs_le]
  have c4 : |real64 0x3fa5555555555555#64 - 1/24| ≤ 1/2^58 := by
    rw [const (m := 0x15555555555555) (k := 1017) (n := 57) (by decide +kernel) (by norm_num)]
    norm_num [abs_le]
  have c5 : |real64 0x3f81111111111111#64 - 1/120| ≤ 1/2^60 := by
    rw [const (m := 0x11111111111111) (k := 1015) (n := 59) (by decide +kernel) (by norm_num)]
    norm_num [abs_le]
  have c6 : |real64 0x3f56c16c16c16c17#64 - 1/720| ≤ 1/2^62 := by
    rw [const (m := 0x16c16c16c16c17) (k := 1012) (n := 62) (by decide +kernel) (by norm_num)]
    norm_num [abs_le]
  have f3 : finite 0x3fc5555555555555#64 := by unfold finite; decide
  have f4 : finite 0x3fa5555555555555#64 := by unfold finite; decide
  have f5 : finite 0x3f81111111111111#64 := by unfold finite; decide
  have f6 : finite 0x3f56c16c16c16c17#64 := by unfold finite; decide
  generalize 0x3fc5555555555555#64 = w3 at *
  generalize 0x3fa5555555555555#64 = w4 at *
  generalize 0x3f81111111111111#64 = w5 at *
  generalize 0x3f56c16c16c16c17#64 = w6 at *
  have x0 : |real64 rh - real64 rh| ≤ 0 := by simp
  have s1 : |real64 rh^2| ≤ 0.00271^2 := by rw [abs_pow]; gcongr
  have n (k : ℝ) (hk : 0 < k) : |1/k| ≤ 1/k := (abs_of_pos (by positivity)).le
  -- `1/6 + x/24`
  have a1 := add_near (mul_near x0 c4 hx (n 24 (by norm_num))) c3
  have a2 := size_near a1 (M := 0.17) ((size_add (size_mul hx (n 24 (by norm_num)))
    (n 6 (by norm_num))).trans (by norm_num))
  obtain ⟨fa, a3⟩ := fma_op fh f4 f3 (a2.trans (c := 0.18) (by norm_num)) (by norm_num)
  have a4 := near_trans a3 a1
  -- `1/120 + x/720`
  have b1 := add_near (mul_near x0 c6 hx (n 720 (by norm_num))) c5
  have b0 := (size_add (size_mul hx (n 720 (by norm_num))) (n 120 (by norm_num))).trans
    (c := 0.0084) (by norm_num)
  have b2 := size_near b1 b0
  obtain ⟨fb, b3⟩ := fma_op fh f6 f5 (b2.trans (c := 0.0085) (by norm_num)) (by norm_num)
  have b4 := near_trans b3 b1
  have a0 := (size_add (size_mul hx (n 24 (by norm_num))) (n 6 (by norm_num))).trans
    (c := 0.17) (by norm_num)
  have c1 := add_near (mul_near hs b4 s1 b0) a4
  have c2 := size_near c1 (size_add (size_mul s1 b0) a0)
  obtain ⟨fc, c3⟩ := fma_op fs fb fa (c2.trans (c := 0.18) (by norm_num)) (by norm_num)
  refine ⟨fc, ?_⟩
  have e := near_trans c3 c1
  rw [show real64 rh^2*(real64 rh*(1/720) + 1/120) + (real64 rh*(1/24) + 1/6) =
    1/6 + real64 rh/24 + real64 rh^2*(1/120 + real64 rh/720) by ring] at e
  exact e.trans (by norm_num)

theorem rest_spec {rh rl : W64} (fh : finite rh) (fl : finite rl) (hx : |real64 rh| ≤ 0.00271)
    (hy : |real64 rl| ≤ 1/2^61) : finite (rest rh rl) ∧ |real64 (rest rh rl)| ≤ 1/2^18 ∧
      |real64 (rest rh rl) - (tail (real64 rh) + real64 rl*(1 + real64 rh))| ≤ 1/2^72 + 1/2^76 := by
  have x0 : |real64 rh - real64 rh| ≤ 0 := by simp
  have s0 := size_mul hx hx
  obtain ⟨fs, s1⟩ := mul_op fh fh s0 (by norm_num)
  have s2 : |real64 (dmul rh rh) - real64 rh^2| ≤ 1/2^69 := by
    rw [pow_two]; exact s1.trans (by norm_num)
  obtain ⟨fg, g⟩ := half_spec fh hx
  obtain ⟨fc, c⟩ := coeff_spec fh fs hx s2
  -- The cube.
  have x2 : |real64 rh^2| ≤ 0.00271^2 := by rw [abs_pow]; gcongr
  have w0 := mul_near x0 s2 hx x2
  obtain ⟨fw, w1⟩ := mul_op fh fs (M := 0.00000002) ((size_near w0 (size_mul hx x2)).trans
    (by norm_num)) (by norm_num)
  have w2 := near_trans w1 w0
  -- The low part.
  have m0 : |real64 rl * real64 rh + real64 rl| ≤ 1.01/2^61 :=
    (size_add (size_mul hy hx) hy).trans (by norm_num)
  obtain ⟨fm, m1⟩ := fma_op fl fh fl m0 (by norm_num)
  -- Their sum.
  obtain ⟨t1, t2⟩ := tail_size hx
  have k0 : |1/6 + real64 rh/24 + real64 rh^2*(1/120 + real64 rh/720)| ≤ 0.17 := by
    have d (c : ℝ) (hc : 0 < c) : |real64 rh/c| ≤ 0.00271/c := by
      rw [abs_div, abs_of_pos hc]; gcongr
    refine (size_add (size_add (M := 1/6) (by norm_num [abs_of_pos]) (d 24 (by norm_num)))
      (size_mul x2 (size_add (M := 1/120) (by norm_num [abs_of_pos]) (d 720 (by norm_num))))).trans ?_
    norm_num
  have v0 := add_near (mul_near w2 c (size_mul hx x2) k0) m1
  have t1' : |real64 rh * real64 rh^2 * (1/6 + real64 rh/24 + real64 rh^2*(1/120 + real64 rh/720))| ≤
      3.4/10^9 := by
    rw [show real64 rh * real64 rh^2 = real64 rh^3 by ring]; exact t1
  obtain ⟨fv, v1⟩ := fma_op fw fc fm (M := 3.5/10^9) ((size_near v0 (size_add t1' m0)).trans
    (by norm_num)) (by norm_num)
  have v2 := near_trans v1 v0
  -- The square.
  have q0 := add_near (mul_near g x0 (MA := 0.00271/2) (by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr) hx) v2
  have t2' : |real64 rh/2 * real64 rh| ≤ 3.6721/10^6 := by
    rw [show real64 rh/2 * real64 rh = real64 rh^2/2 by ring]; exact t2
  obtain ⟨fq, q1, q2⟩ := fma_pow fg fh fv (k := 18) (by norm_num)
    ((size_near q0 (size_add t2' (size_add t1' m0))).trans (by norm_num))
  refine ⟨fq, q2, ?_⟩
  have q3 := near_trans q1 q0
  rw [show real64 rh/2 * real64 rh + (real64 rh * real64 rh^2 *
    (1/6 + real64 rh/24 + real64 rh^2*(1/120 + real64 rh/720)) + (real64 rl * real64 rh + real64 rl)) =
    tail (real64 rh) + real64 rl*(1 + real64 rh) by unfold tail; ring] at q3
  exact q3.trans (by norm_num)

/-! The product with the table entry. -/

/-- `low` in the C code, from the parts `p` and `h` of the two exact steps. -/
def low (rh tl : W64) (p h : W64) : W64 :=
  dadd (dadd (dfma tl (dfma (dmul rh 0x3fe0000000000000#64) rh rh) tl) p) h

theorem low_spec {rh tl p h : W64} (fh : finite rh) (ft : finite tl) (fp : finite p) (fe : finite h)
    (hx : |real64 rh| ≤ 0.00271) (ht : |real64 tl| ≤ 1/2^53) (hp : |real64 p| ≤ 1/2^60)
    (he : |real64 h| ≤ 1/2^51) :
    finite (low rh tl p h) ∧ |real64 (low rh tl p h)| ≤ 1/2^50 ∧ |real64 (low rh tl p h) -
      (real64 tl*(1 + real64 rh + real64 rh^2/2) + real64 p + real64 h)| ≤ 1/2^102 := by
  obtain ⟨fg, g⟩ := half_spec fh hx
  have x0 : |real64 rh - real64 rh| ≤ 0 := by simp
  have t0 : |real64 tl - real64 tl| ≤ 0 := by simp
  have p0 : |real64 p - real64 p| ≤ 0 := by simp
  have h0 : |real64 h - real64 h| ≤ 0 := by simp
  have g0 : |real64 rh/2| ≤ 0.001355 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; linarith
  have d0 := add_near (mul_near g x0 g0 hx) x0
  have D := (size_add (size_mul g0 hx) hx).trans (c := 0.00272) (by norm_num)
  obtain ⟨fd, d1⟩ := fma_op fg fh fh ((size_near d0 D).trans (c := 0.0028) (by norm_num)) (by norm_num)
  have d2 := near_trans d1 d0
  have a0 := add_near (mul_near t0 d2 ht D) t0
  have A := (size_add (size_mul ht D) ht).trans (c := 1.01/2^53) (by norm_num)
  obtain ⟨fa, a1⟩ := fma_op ft fd ft ((size_near a0 A).trans (c := 1.02/2^53) (by norm_num))
    (by norm_num)
  have b0 := add_near (near_trans a1 a0) p0
  have B := size_add A hp
  obtain ⟨fb, b1⟩ := add_op fa fp ((size_near b0 B).trans (c := 1/2^52) (by norm_num)) (by norm_num)
  have c0 := add_near (near_trans b1 b0) h0
  have C := size_add B he
  obtain ⟨fc, c1⟩ := add_op fb fe ((size_near c0 C).trans (c := 1/2^50) (by norm_num)) (by norm_num)
  have c2 := near_trans c1 c0
  refine ⟨fc, (size_near c2 C).trans (by norm_num), ?_⟩
  rw [show real64 tl*(1 + real64 rh + real64 rh^2/2) + real64 p + real64 h =
    real64 tl*(real64 rh/2*real64 rh + real64 rh) + real64 tl + real64 p + real64 h by ring]
  exact c2.trans (by norm_num)

/-- The sum of all errors. `T` is the power of two, `E` and `Y` the exponentials of `x` and `y`. -/
theorem total {x y T th tl q hh hl ph pl lw lo E Y : ℝ} (hx : |x| ≤ 0.00271) (hy : |y| ≤ 1/2^61)
    (T1 : 1 ≤ T) (t1 : 1 ≤ th) (t3 : |tl| ≤ 1/2^53) (tT : |th + tl - T| ≤ 1/2^106)
    (hE : |E - (1 + x + tail x)| ≤ 2.15/10^22) (hY : |Y - 1 - y| ≤ y^2)
    (hq : |q - (tail x + y*(1+x))| ≤ 1/2^72 + 1/2^76) (hh1 : hh + hl = th + ph)
    (hp : |ph + pl - th*x| ≤ 1/2^300)
    (hl1 : |lw - (tl*(1 + x + x^2/2) + pl + hl)| ≤ 1/2^102) (hl2 : |lo - (th*q + lw)| ≤ 1/2^71) :
    |hh + lo - T*(E*Y)| ≤ 17/2^74*T := by
  obtain ⟨s1, s2⟩ := tail_size hx
  have ty : |y^2| ≤ 1/2^122 := by
    rw [abs_pow]; calc |y|^2 ≤ (1/2^61)^2 := by gcongr
      _ = _ := by norm_num
  have hY : |Y - (1 + y)| ≤ 1/2^122 := by
    rw [show Y - (1 + y) = Y - 1 - y by ring]; exact hY.trans ((le_abs_self _).trans ty)
  have tail1 : |tail x| ≤ 3.6756/10^6 := (size_add s1 s2).trans (by norm_num)
  have one : |(1:ℝ)| ≤ 1 := by norm_num
  have E1 : |1 + x + tail x| ≤ 1.0028 := (size_add (size_add one hx) tail1).trans (by norm_num)
  have Y1 : |1 + y| ≤ 1.0001 := (size_add one hy).trans (by norm_num)
  -- `E*Y` against the two sums in the program.
  have e0 := mul_near hE hY E1 Y1
  have e1 : |E*Y - (1 + x + tail x + y*(1+x))| ≤ 2.18/10^22 := by
    have : |(1 + x + tail x)*(1+y) - (1 + x + tail x + y*(1+x))| ≤ 3.6756/10^6*(1/2^61) := by
      rw [show (1 + x + tail x)*(1+y) - (1 + x + tail x + y*(1+x)) = tail x*y by ring]
      exact size_mul tail1 hy
    exact (near_trans e0 this).trans (by norm_num)
  have e2 : |E*Y - (1 + x + x^2/2)| ≤ 1/2^28 := by
    have : |(1 + x + tail x + y*(1+x)) - (1 + x + x^2/2)| ≤ 3.4/10^9 + 1/2^61*1.0028 := by
      rw [show (1 + x + tail x + y*(1+x)) - (1 + x + x^2/2) =
        x^3*(1/6 + x/24 + x^2*(1/120 + x/720)) + y*(1+x) by unfold tail; ring]
      exact size_add s1 (size_mul hy ((size_add one hx).trans (by norm_num)))
    exact (near_trans e1 this).trans (by norm_num)
  have e3 : |E*Y| ≤ 1.01 := (size_near e0 (size_mul E1 Y1)).trans (by norm_num)
  have th0 : |th| ≤ T + 1/2^52 := by
    rw [abs_of_nonneg (by linarith)]
    have a := (abs_le.mp tT).2
    have b := (abs_le.mp t3).1
    linarith [show (1:ℝ)/2^53 + 1/2^106 ≤ 1/2^52 by norm_num]
  have m1 := size_mul th0 (show |(q - (tail x + y*(1+x))) - (E*Y - (1 + x + tail x + y*(1+x)))| ≤
    1/2^72 + 1/2^76 + 2.18/10^22 from (abs_sub _ _).trans (add_le_add hq e1))
  have m2 := size_mul t3 e2
  have m3 := size_mul tT e3
  have split : hh + lo - T*(E*Y) = (lo - (th*q + lw)) + (lw - (tl*(1 + x + x^2/2) + pl + hl)) +
      (ph + pl - th*x) + th*((q - (tail x + y*(1+x))) - (E*Y - (1 + x + tail x + y*(1+x)))) -
      tl*(E*Y - (1 + x + x^2/2)) + (th + tl - T)*(E*Y) + ((hh + hl) - (th + ph)) := by ring
  rw [split, hh1, sub_self, add_zero]
  refine (size_add ((abs_sub _ _).trans (add_le_add (size_add (size_add (size_add hl2 hl1) hp) m1) m2))
    m3).trans ?_
  have num : (1:ℝ)/2^72 + 1/2^76 + 2.18/10^22 ≤ 4.44/10^22 := by norm_num
  have num2 : (1:ℝ)/2^71 + 1/2^102 + 1/2^300 + 1/2^52*(4.44/10^22) + 1/2^53*(1/2^28) + 1/2^106*1.01 ≤
    4.25/10^22 := by norm_num
  have num3 : (4.44:ℝ)/10^22 + 4.25/10^22 ≤ 17/2^74 := by norm_num
  have := mul_le_mul_of_nonneg_left num (show (0:ℝ) ≤ T + 1/2^52 by positivity)
  have := mul_le_mul_of_nonneg_right num3 (show 0 ≤ T by linarith)
  have := mul_le_mul_of_nonneg_left T1 (show (0:ℝ) ≤ 4.25/10^22 by norm_num)
  linarith

/-- **The core.** `hi + lo` is `2^(j/128) * exp(rh + rl)` with an error below `17/16 * 2^-70`, relative
to the power of two. -/
theorem core_spec {rh rl : W64} {j : W} (fh : finite rh) (fl : finite rl)
    (hx : |real64 rh| ≤ 0.00271) (hy : |real64 rl| ≤ 1/2^61) (hj : j.toNat < 128) :
    let r := asif_m64_exp_core rh rl j
    finite r.hi ∧ finite r.lo ∧ 0.99 ≤ real64 r.hi ∧ real64 r.hi ≤ 2.01 ∧ |real64 r.lo| ≤ 7.4/10^6 ∧
      |real64 r.hi + real64 r.lo - (2:ℝ)^((j.toNat:ℝ)/128) * exp (real64 rh + real64 rl)| ≤
        17/2^74 * (2:ℝ)^((j.toNat:ℝ)/128) := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ExpTable.entry hj
  have e : asif_m64_exp_core rh rl j = ⟨(asif_m64_fast_two_sum (ExpTable.hi j.toNat)
      (asif_m64_two_prod (ExpTable.hi j.toNat) rh).hi).hi, dfma (ExpTable.hi j.toNat) (rest rh rl)
      (low rh (ExpTable.lo j.toNat) (asif_m64_two_prod (ExpTable.hi j.toNat) rh).lo
        (asif_m64_fast_two_sum (ExpTable.hi j.toNat)
          (asif_m64_two_prod (ExpTable.hi j.toNat) rh).hi).lo)⟩ := rfl
  rw [e]
  clear e
  have T1 : (1:ℝ) ≤ (2:ℝ)^((j.toNat:ℝ)/128) := one_le_rpow (by norm_num) (by positivity)
  generalize (2:ℝ)^((j.toNat:ℝ)/128) = T at *
  generalize ExpTable.hi j.toNat = th at *
  generalize ExpTable.lo j.toNat = tl at *
  have ht : |real64 th| ≤ 1.9893 := by rw [abs_of_nonneg (by linarith)]; exact h2
  obtain ⟨fq, q1, q2⟩ := rest_spec fh fl hx hy
  have P := size_mul ht hx
  obtain ⟨⟨fp, fp'⟩, -, p1, p2⟩ := two_prod f1 fh (range P (by norm_num))
  have p1 := p1.trans small
  have p2 : |real64 (asif_m64_two_prod th rh).lo| ≤ 1/2^60 := by
    refine p2.trans ?_
    have := small
    have : |real64 th * real64 rh|/2^53 ≤ 1.9893*0.00271/2^53 := by gcongr
    linarith [show (1.9893:ℝ)*0.00271/2^53 + 2*(1/2^300) ≤ 1/2^60 by norm_num]
  unfold realDD at p1
  generalize (asif_m64_two_prod th rh).hi = ph at *
  generalize (asif_m64_two_prod th rh).lo = pl at *
  have p3 : |real64 ph| ≤ 0.0054 := by
    have := size_add (size_near p1 P) ((abs_neg (real64 pl)).le.trans p2)
    rw [add_neg_cancel_right] at this
    exact this.trans (by norm_num)
  have big (v : ℝ) (h : |v| ≤ 4) : |v| ≤ 2^1020 := by
    have : (2:ℝ)^2 ≤ 2^1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨⟨fs, fs'⟩, -, s1, s2⟩ := fast_two_sum f1 fp (big _ (by linarith)) (big _ (by linarith))
    (.inl (by rw [abs_of_nonneg (show 0 ≤ real64 th by linarith)]; linarith))
  have s2 : |real64 (asif_m64_fast_two_sum th ph).lo| ≤ 1/2^51 := by
    refine s2.trans ?_
    have := size_add ht p3
    have : |real64 th + real64 ph|/2^53 ≤ (1.9893 + 0.0054)/2^53 := by gcongr
    exact this.trans (by norm_num)
  unfold realDD at s1
  generalize (asif_m64_fast_two_sum th ph).hi = hh at *
  generalize (asif_m64_fast_two_sum th ph).lo = hl at *
  obtain ⟨fw, w1, w2⟩ := low_spec fh f2 fp' fs' hx h3 p2 s2
  generalize low rh tl pl hl = lw at *
  -- A finer bound for `q` than the power of two, for the last rounding.
  have q3 : |real64 (rest rh rl)| ≤ 3.6757/10^6 := by
    obtain ⟨s1, s2⟩ := tail_size hx
    refine (size_near q2 (size_add (size_add s1 s2) (size_mul hy (size_add (M := 1) (by norm_num)
      hx)))).trans (by norm_num)
  generalize rest rh rl = q at *
  have o0 := size_add (size_mul ht q3) w1
  obtain ⟨fo, o1, -⟩ := fma_pow f1 fq fw (k := 17) (by norm_num) (o0.trans (by norm_num))
  have o2 := (size_near o1 o0).trans (c := 7.4/10^6) (by norm_num)
  have p4 := abs_le.mp p3
  have s3 := abs_le.mp s2
  refine ⟨fs, fo, ?_, ?_, o2, ?_⟩
  · linarith [show (1:ℝ)/2^51 ≤ 0.001 by norm_num]
  · linarith [show (1:ℝ)/2^51 ≤ 0.001 by norm_num]
  · rw [exp_add]
    exact total hx hy T1 h1 h3 h4 (exp_tail hx) (by
      have := abs_exp_sub_one_sub_id_le (hy.trans (by norm_num)); exact this) q2 s1 p1 w2 o1

end AsIfReal.Math64.ExpCore
