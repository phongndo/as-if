import AsIfReal.Math64.Atan2Fast

/-!
The table and the series in the fast path of `atan2f`, with bounds for their errors.
-/

namespace AsIfReal.Math64.Atan2
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {a b c t : W64}

/-! The table. -/

/-- The angle at a point of the table. -/
noncomputable def A (i : ℕ) : ℝ := arctan (i/4)

/-- The part of the angle that the table holds. -/
noncomputable def base (steep left : Bool) (i : ℕ) : ℝ :=
  cond steep (cond left (π/2 + A i) (π/2 - A i)) (cond left (π - A i) (A i))

theorem A_zero : A 0 = 0 := by unfold A; simp
theorem A_four : A 4 = π/4 := by unfold A; rw [← arctan_one]; norm_num

theorem A_bounds : (0.24497866312686415 < A 1 ∧ A 1 < 0.24497866312686416) ∧
    (0.46364760900080611 < A 2 ∧ A 2 < 0.46364760900080612) ∧
    (0.64350110879328438 < A 3 ∧ A 3 < 0.64350110879328439) := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have q := abs_le.mp quarter
  have t := abs_le.mp third
  have s := abs_le.mp seventh
  have e1 : A 1 = arctan (1/4) := by unfold A; norm_num
  have e2 : A 2 = π/4 - arctan (1/3) := by rw [← half_eq]; unfold A; norm_num
  have e3 : A 3 = π/4 - arctan (1/7) := by rw [← three_quarters_eq]; unfold A; norm_num
  rw [e1, e2, e3]
  norm_num at h1 h2 q t s ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [q.1, q.2, t.1, t.2, s.1, s.2]

theorem entry {m : ℤ} {k n : ℕ} {K : ℝ} (h : Float64.val c = m * 2^k) (e : n + k = 1074)
    (fc : finite c) (near : K*(1 - 1/2^52) ≤ m/2^n ∧ (m:ℝ)/2^n ≤ K*(1 + 1/2^52)) :
    finite c ∧ |real64 c - K| ≤ K/2^52 := by
  refine ⟨fc, ?_⟩
  rw [constant h e, abs_le]
  constructor <;> linarith [near.1, near.2]

theorem zero_entry : finite 0#64 ∧ |real64 0#64 - 0| ≤ 0/2^52 := by
  rw [real64_zero]; exact ⟨finite_zero, by simp⟩

theorem table_spec (steep left : Bool) {i : ℕ} (hi : i ≤ 4) :
    let c := get ASIF_M64_ATAN2_BASE
      ((5#32 * ((2#32 * bit steep) + bit left)) + BitVec.ofNat 32 i)
    finite c ∧ |real64 c - base steep left i| ≤ base steep left i/2^52 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := A_bounds
  have z := A_zero
  have f := A_four
  norm_num at h1 h2 a1 a2 b1 b2 c1 c2
  unfold base
  cases steep <;> cases left <;> simp only [Bool.cond_true, Bool.cond_false]
  · -- `atan(i/4)`
    interval_cases i
    · rw [z]; exact zero_entry
    · exact entry (m := 0x1f5b75f92c80dd) (k := 1019) (n := 55)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x1dac670561bb4f) (k := 1020) (n := 54)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x14978fa3269ee1) (k := 1021) (n := 53)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x1921fb54442d18) (k := 1021) (n := 53)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
  · -- `pi - atan(i/4)`
    interval_cases i
    · exact entry (m := 0x1921fb54442d18) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x172c43f4b1650a) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x156c6e7397f5ae) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x13fc176b7a8560) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x12d97c7f3321d2) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
  · -- `pi/2 - atan(i/4)`
    interval_cases i
    · exact entry (m := 0x1921fb54442d18) (k := 1022) (n := 52)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x15368c951e9cfd) (k := 1022) (n := 52)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x11b6e192ebbe44) (k := 1022) (n := 52)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x1dac670561bb4f) (k := 1021) (n := 53)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x1921fb54442d18) (k := 1021) (n := 53)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
  · -- `pi/2 + atan(i/4)`
    interval_cases i
    · exact entry (m := 0x1921fb54442d18) (k := 1022) (n := 52)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x1d0d6a1369bd34) (k := 1022) (n := 52)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x10468a8ace4df6) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x11b6e192ebbe44) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)
    · exact entry (m := 0x12d97c7f3321d2) (k := 1023) (n := 51)
        (by decide +kernel) rfl (fin (by decide +kernel)) (by norm_num; constructor <;> linarith)

/-! The series. -/

private theorem coefficients :
    |real64 0x3fc999999999999a#64 - 1/5| ≤ 1/2^55 ∧
    |real64 (dneg 0x3fd5555555555555#64) - -(1/3)| ≤ 1/2^55 ∧
    |real64 0x3fbc71c71c71c71c#64 - 1/9| ≤ 1/2^55 ∧
    |real64 (dneg 0x3fc2492492492492#64) - -(1/7)| ≤ 1/2^55 ∧
    |real64 0x3fb3b13b13b13b14#64 - 1/13| ≤ 1/2^55 ∧
    |real64 (dneg 0x3fb745d1745d1746#64) - -(1/11)| ≤ 1/2^55 ∧
    |real64 (dneg 0x3fb1111111111111#64) - -(1/15)| ≤ 1/2^55 := by
  simp only [real64_dneg]
  rw [constant (c := 0x3fc999999999999a#64) (m := 0x1999999999999a) (k := 1019) (n := 55)
      (by decide +kernel) rfl,
    constant (c := 0x3fd5555555555555#64) (m := 0x15555555555555) (k := 1020) (n := 54)
      (by decide +kernel) rfl,
    constant (c := 0x3fbc71c71c71c71c#64) (m := 0x1c71c71c71c71c) (k := 1018) (n := 56)
      (by decide +kernel) rfl,
    constant (c := 0x3fc2492492492492#64) (m := 0x12492492492492) (k := 1019) (n := 55)
      (by decide +kernel) rfl,
    constant (c := 0x3fb3b13b13b13b14#64) (m := 0x13b13b13b13b14) (k := 1018) (n := 56)
      (by decide +kernel) rfl,
    constant (c := 0x3fb745d1745d1746#64) (m := 0x1745d1745d1746) (k := 1018) (n := 56)
      (by decide +kernel) rfl,
    constant (c := 0x3fb1111111111111#64) (m := 0x11111111111111) (k := 1018) (n := 56)
      (by decide +kernel) rfl]
  simp only [abs_le]
  norm_num

/-- One fused operation on approximate operands, for numbers below 1. -/
theorem fma_near {x y z X Y Z δ ε ζ M N : ℝ} (fa : finite a) (fb : finite b) (fc : finite c)
    (ea : real64 a = x) (eb : real64 b = y) (ec : real64 c = z)
    (hx : |x - X| ≤ δ) (hy : |y - Y| ≤ ε) (hz : |z - Z| ≤ ζ) (mx : |X| ≤ M) (my : |Y| ≤ N)
    (one : |x*y + z| ≤ 1) : finite (dfma a b c) ∧
      |real64 (dfma a b c) - (X*Y + Z)| ≤ δ*N + M*ε + δ*ε + ζ + 1/2^53 + 1/2^900 := by
  subst ea eb ec
  obtain ⟨f, e⟩ := dfma_spec fa fb fc (one.trans (one_le_pow₀ (by norm_num)))
  refine ⟨f, ?_⟩
  have s : tiny ≤ 1/2^900 := tiny_le (by norm_num)
  have m : |real64 a * real64 b - X*Y| ≤ δ*N + M*ε + δ*ε := by
    have d0 := (abs_nonneg _).trans hx
    have M0 := (abs_nonneg _).trans mx
    calc _ = |(real64 a - X)*Y + X*(real64 b - Y) + (real64 a - X)*(real64 b - Y)| := by
          congr 1; ring
      _ ≤ |(real64 a - X)*Y| + |X*(real64 b - Y)| + |(real64 a - X)*(real64 b - Y)| :=
        abs_add_three _ _ _
      _ ≤ _ := by rw [abs_mul, abs_mul, abs_mul]; gcongr
  have o : |real64 a * real64 b + real64 c|/2^53 ≤ 1/2^53 := by gcongr
  rw [abs_le] at *
  constructor <;> linarith [e.1, e.2, m.1, m.2, hz.1, hz.2]

/-- `e` in the C code. -/
def rest (s z : W64) : W64 :=
  dfma z (dfma z (dfma z (dneg 0x3fb1111111111111#64)
      (dfma s 0x3fb3b13b13b13b14#64 (dneg 0x3fb745d1745d1746#64)))
    (dfma s 0x3fbc71c71c71c71c#64 (dneg 0x3fc2492492492492#64)))
    (dfma s 0x3fc999999999999a#64 (dneg 0x3fd5555555555555#64))
theorem rest_spec {s z : W64} {x : ℝ} (fs : finite s) (fz : finite z) (hx : |x| ≤ 0.126)
    (es : |real64 s - x^2| ≤ 1/2^58) (ez : |real64 z - x^4| ≤ 1/2^62) :
    finite (rest s z) ∧ |real64 (rest s z) - poly x| ≤ 2.5/2^53 := by
  obtain ⟨k5, k3, k9, k7, k13, k11, k15⟩ := coefficients
  have x2 : |x^2| ≤ 0.016 := by
    rw [abs_pow]; calc |x|^2 ≤ 0.126^2 := by gcongr
      _ ≤ 0.016 := by norm_num
  have x4 : |x^4| ≤ 0.00026 := by
    rw [abs_pow]; calc |x|^4 ≤ 0.126^4 := by gcongr
      _ ≤ 0.00026 := by norm_num
  have s0 : 0 ≤ x^2 := by positivity
  have z0 : 0 ≤ x^4 := by positivity
  rw [abs_of_nonneg s0] at x2
  rw [abs_of_nonneg z0] at x4
  have es' := abs_le.mp es
  have ez' := abs_le.mp ez
  -- The three coefficients of `1`, `x^4` and `x^8`.
  have pair {c1 c2 : W64} {C1 C2 : ℝ} (f1 : finite c1) (f2 : finite c2)
      (e1 : |real64 c1 - C1| ≤ 1/2^55) (e2 : |real64 c2 - C2| ≤ 1/2^55) (p0 : 0 ≤ C1)
      (p1 : C1 ≤ 1/5) (q0 : -(1/3) ≤ C2) (q1 : C2 ≤ 0) :
      finite (dfma s c1 c2) ∧ |real64 (dfma s c1 c2) - (x^2*C1 + C2)| ≤ 1.3/2^53 := by
    have b1 := abs_le.mp e1
    have b2 := abs_le.mp e2
    obtain ⟨f, e⟩ := fma_near fs f1 f2 rfl rfl rfl es e1 e2 (M := 0.016) (N := 1/5)
      (by rwa [abs_of_nonneg s0]) (by rwa [abs_of_nonneg p0]) (by
        have h1 : |real64 s| ≤ 0.02 := by rw [abs_le]; constructor <;> linarith [es'.1, es'.2]
        have h2 : |real64 c1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [b1.1, b1.2]
        have h3 : |real64 c2| ≤ 0.9 := by rw [abs_le]; constructor <;> linarith [b2.1, b2.2]
        calc _ ≤ |real64 s * real64 c1| + |real64 c2| := abs_add_le _ _
          _ ≤ 0.02 * 1 + 0.9 := by rw [abs_mul]; gcongr
          _ ≤ 1 := by norm_num)
    exact ⟨f, e.trans (by norm_num)⟩
  obtain ⟨fp, p⟩ := pair (fin (by decide)) (fin (by decide +kernel)) k5 k3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq, q⟩ := pair (fin (by decide)) (fin (by decide +kernel)) k9 k7 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fr, r⟩ := pair (fin (by decide)) (fin (by decide +kernel)) k13 k11 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  -- One step of the sum in `x^4`.
  have next {u v : W64} {U V : ℝ} (fu : finite u) (fv : finite v) (eu : |real64 u - U| ≤ 2.5/2^53)
      (ev : |real64 v - V| ≤ 1.3/2^53) (hu : |U| ≤ 0.2) (hv : |V| ≤ 0.4) :
      finite (dfma z u v) ∧ |real64 (dfma z u v) - (x^4*U + V)| ≤ 2.5/2^53 := by
    have b1 := abs_le.mp eu
    have b2 := abs_le.mp ev
    have b3 := abs_le.mp hu
    have b4 := abs_le.mp hv
    obtain ⟨f, e⟩ := fma_near fz fu fv rfl rfl rfl ez eu ev (M := 0.00026) (N := 0.2)
      (by rwa [abs_of_nonneg z0]) hu (by
        have h1 : |real64 z| ≤ 0.1 := by rw [abs_le]; constructor <;> linarith [ez'.1, ez'.2]
        have h2 : |real64 u| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]
        have h3 : |real64 v| ≤ 0.9 := by
          rw [abs_le]; constructor <;> linarith [b2.1, b2.2, b4.1, b4.2]
        calc _ ≤ |real64 z * real64 u| + |real64 v| := abs_add_le _ _
          _ ≤ 0.1 * 1 + 0.9 := by rw [abs_mul]; gcongr
          _ ≤ 1 := by norm_num)
    exact ⟨f, e.trans (by norm_num)⟩
  have size {C1 C2 : ℝ} (p0 : 0 ≤ C1) (p1 : C1 ≤ 1/5) (q0 : -(1/3) ≤ C2) (q1 : C2 ≤ 0) :
      C2 ≤ x^2*C1 + C2 ∧ x^2*C1 + C2 ≤ C2 + 0.0032 := by
    have h1 : 0 ≤ x^2*C1 := mul_nonneg s0 p0
    have h2 : x^2*C1 ≤ 0.016*(1/5) := mul_le_mul x2 p1 p0 (by norm_num)
    constructor <;> linarith
  have R := size (C1 := 1/13) (C2 := -(1/11)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have Q := size (C1 := 1/9) (C2 := -(1/7)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have P := size (C1 := 1/5) (C2 := -(1/3)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨f1, e1⟩ := next (fin (by decide +kernel)) fr (k15.trans (by norm_num)) r
    (by rw [abs_neg, abs_of_pos] <;> norm_num)
    (by rw [abs_le]; constructor <;> linarith [R.1, R.2])
  have S1 : |x^4*(-(1/15)) + (x^2*(1/13) + -(1/11))| ≤ 0.1 := by
    rw [abs_le]; constructor <;> linarith [R.1, R.2]
  obtain ⟨f2, e2⟩ := next f1 fq e1 q (S1.trans (by norm_num))
    (by rw [abs_le]; constructor <;> linarith [Q.1, Q.2])
  have S2 : |x^4*(x^4*(-(1/15)) + (x^2*(1/13) + -(1/11))) + (x^2*(1/9) + -(1/7))| ≤ 0.2 := by
    have : |x^4*(x^4*(-(1/15)) + (x^2*(1/13) + -(1/11)))| ≤ 0.00026*0.1 := by
      rw [abs_mul, abs_of_nonneg z0]; gcongr
    have := abs_le.mp this
    rw [abs_le]; constructor <;> linarith [Q.1, Q.2, this.1, this.2]
  obtain ⟨f3, e3⟩ := next f2 fp e2 p S2 (by rw [abs_le]; constructor <;> linarith [P.1, P.2])
  refine ⟨f3, ?_⟩
  have : poly x = x^4*(x^4*(x^4*(-(1/15)) + (x^2*(1/13) + -(1/11))) + (x^2*(1/9) + -(1/7))) +
      (x^2*(1/5) + -(1/3)) := by unfold poly; ring
  rw [this]
  exact e3

theorem poly_size {x : ℝ} (hx : |x| ≤ 0.126) : |poly x| ≤ 0.34 := by
  have x2 : x^2 ≤ 0.126^2 := by rw [← sq_abs]; gcongr
  have s0 : 0 ≤ x^2 := by positivity
  have z0 : 0 ≤ x^4 := by positivity
  have x4 : x^4 ≤ 0.00026 := by
    rw [show x^4 = |x|^4 by rw [← abs_pow, abs_of_nonneg z0]]
    calc |x|^4 ≤ 0.126^4 := by gcongr
      _ ≤ 0.00026 := by norm_num
  have a : |x^2/13 - 1/11 + x^4*(-1/15)| ≤ 0.1 := by
    norm_num at x2 x4; rw [abs_le]; constructor <;> linarith
  have b : |x^4*(x^2/13 - 1/11 + x^4*(-1/15))| ≤ 0.00026*0.1 := by
    rw [abs_mul, abs_of_nonneg z0]; gcongr
  have b := abs_le.mp b
  have c : |x^2/9 - 1/7 + x^4*(x^2/13 - 1/11 + x^4*(-1/15))| ≤ 0.2 := by
    norm_num at x2 b ⊢; rw [abs_le]; constructor <;> linarith [b.1, b.2]
  have d : |x^4*(x^2/9 - 1/7 + x^4*(x^2/13 - 1/11 + x^4*(-1/15)))| ≤ 0.00026*0.2 := by
    rw [abs_mul, abs_of_nonneg z0]; gcongr
  have d := abs_le.mp d
  unfold poly
  norm_num at x2 d ⊢; rw [abs_le]; constructor <;> linarith [d.1, d.2]

/-- The sum of the errors of the last two operations and of the series, for `η` as a bound for the
errors of underflow. -/
theorem series_total {x s w E o P η : ℝ} (hx : |x| ≤ 0.126) (e0 : 0 ≤ η) (e1 : η ≤ 1/2^60)
    (hs : |s - x^2| ≤ |x^2|/2^53 + η) (hw : |w - x*s| ≤ |x*s|/2^53 + η)
    (hP : |P| ≤ 0.34) (hE : |E - P| ≤ 2.5/2^53) (ho : |o - (w*E + x)| ≤ |w*E + x|/2^53 + η) :
    |o - (x + x^3*P)| ≤ 1.1*|x|/2^53 + 4*η := by
  have a0 := abs_nonneg x
  have x2 : |x^2| ≤ 0.015876 := by
    rw [abs_pow]; calc |x|^2 ≤ 0.126^2 := by gcongr
      _ = 0.015876 := by norm_num
  have hs' : |s - x^2| ≤ 0.015876/2^53 + η := hs.trans (by gcongr)
  have s1 : |s| ≤ 0.015877 := size_of (hs'.trans (add_le_add_right e1 _)) x2 (by norm_num)
  have xs : |x*s| ≤ 0.015877*|x| := by rw [abs_mul, mul_comm]; gcongr
  have d1 : |x*s - x^3| ≤ |x| * (0.015876/2^53) + η := by
    calc |x*s - x^3| = |x| * |s - x^2| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |x| * (0.015876/2^53 + η) := by gcongr
      _ ≤ |x| * (0.015876/2^53) + 1*η := by rw [mul_add]; gcongr; linarith
      _ = _ := by ring
  have d2 : |w - x^3| ≤ |x| * (0.0318/2^53) + 2*η := by
    have h : |x*s|/2^53 ≤ 0.015877*|x|/2^53 := by gcongr
    have a := abs_le.mp hw
    have b := abs_le.mp d1
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have x3 : |x^3| ≤ 0.015876*|x| := by
    calc |x^3| = |x^2| * |x| := by rw [← abs_mul, ← pow_succ]
      _ ≤ _ := by gcongr
  have E1 : |E| ≤ 0.341 := size_of hE hP (by norm_num)
  have d3 : |w*E - x^3*P| ≤ |x| * (0.051/2^53) + η := by
    calc |w*E - x^3*P| = |(w - x^3)*E + x^3*(E - P)| := by congr 1; ring
      _ ≤ |w - x^3| * |E| + |x^3| * |E - P| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ (|x| * (0.0318/2^53) + 2*η)*0.341 + 0.015876*|x| * (2.5/2^53) := by gcongr
      _ ≤ _ := by linarith
  have m : |x^3*P| ≤ 0.0054*|x| := by
    calc |x^3*P| = |x^3| * |P| := abs_mul _ _
      _ ≤ 0.015876*|x| * 0.34 := by gcongr
      _ ≤ _ := by linarith
  have m2 : |w*E + x| ≤ 1.006*|x| + η := by
    have a := abs_le.mp d3
    have b := abs_le.mp m
    have c := abs_le.mp (le_refl |x|)
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have m3 : |w*E + x|/2^53 ≤ (1.006*|x| + η)/2^53 := by gcongr
  have a := abs_le.mp ho
  have b := abs_le.mp d3
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The arctangent of a small number.** -/
theorem series_spec (ft : finite t) (hx : |real64 t| ≤ 0.126) :
    finite (asif_m64_atan_series t) ∧
      |real64 (asif_m64_atan_series t) - arctan (real64 t)| ≤ 3.3*|real64 t|/2^53 + 1/2^898 := by
  have big {v M : ℝ} (h : |v| ≤ M) (m : M ≤ 1) : |v| ≤ 2^1023 :=
    (h.trans m).trans (one_le_pow₀ (by norm_num))
  have η : tiny ≤ 1/2^900 := tiny_le (by norm_num)
  have η0 := tiny_pos
  have x2 : |real64 t^2| ≤ 0.015876 := by
    rw [abs_pow]; calc |real64 t|^2 ≤ 0.126^2 := by gcongr
      _ = 0.015876 := by norm_num
  have x4 : |real64 t^4| ≤ 0.00026 := by
    rw [abs_pow]; calc |real64 t|^4 ≤ 0.126^4 := by gcongr
      _ ≤ 0.00026 := by norm_num
  obtain ⟨fs, s1⟩ := dmul_spec ft ft (by rw [← pow_two]; exact big x2 (by norm_num))
  rw [← pow_two] at s1
  have s2 : |real64 (dmul t t) - real64 t^2| ≤ 1.02/2^59 := by
    have h : |real64 t^2|/2^53 ≤ 0.015876/2^53 := by gcongr
    exact s1.trans ((add_le_add h η).trans (by norm_num))
  have sq : |real64 (dmul t t) * real64 (dmul t t) - real64 t^4| ≤ 1.05/2^64 := by
    calc _ = |(real64 (dmul t t) - real64 t^2)*(real64 (dmul t t) - real64 t^2) +
          2*(real64 t^2*(real64 (dmul t t) - real64 t^2))| := by congr 1; ring
      _ ≤ 1.02/2^59*(1.02/2^59) + 2*(0.015876*(1.02/2^59)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_two]; gcongr
      _ ≤ _ := by norm_num
  have m4 : |real64 (dmul t t) * real64 (dmul t t)| ≤ 0.0003 := size_of sq x4 (by norm_num)
  obtain ⟨fz, z1⟩ := dmul_spec fs fs (big m4 (by norm_num))
  have z2 : |real64 (dmul (dmul t t) (dmul t t)) - real64 t^4| ≤ 1/2^62 := by
    have h : |real64 (dmul t t) * real64 (dmul t t)|/2^53 ≤ 0.0003/2^53 := by gcongr
    exact near_trans (z1.trans (add_le_add h η)) sq (by norm_num)
  obtain ⟨fe, e1⟩ := rest_spec fs fz hx (s2.trans (by norm_num)) z2
  have hP := poly_size hx
  have ms : |real64 (dmul t t)| ≤ 0.016 := size_of s2 x2 (by norm_num)
  have mw : |real64 t * real64 (dmul t t)| ≤ 0.126*0.016 := by rw [abs_mul]; gcongr
  obtain ⟨fw, w1⟩ := dmul_spec ft fs (big mw (by norm_num))
  have mw2 : |real64 (dmul t (dmul t t))| ≤ 0.01 := by
    have h : |real64 t * real64 (dmul t t)|/2^53 ≤ 0.126*0.016/2^53 := by gcongr
    exact size_of (w1.trans (add_le_add h η)) mw (by norm_num)
  have me : |real64 (rest (dmul t t) (dmul (dmul t t) (dmul t t)))| ≤ 0.35 :=
    size_of e1 hP (by norm_num)
  obtain ⟨fo, o1⟩ := dfma_spec fw fe ft (big (M := 0.01*0.35 + 0.126) ((abs_add_le _ _).trans
    (by rw [abs_mul]; gcongr)) (by norm_num))
  have T := series_total (η := 1/2^900) hx (by positivity) (by norm_num)
    (s1.trans (add_le_add_right η _)) (w1.trans (add_le_add_right η _)) hP e1
    (o1.trans (add_le_add_right η _))
  have L := series_poly (t := real64 t) (hx.trans_lt (by norm_num))
  have cut : |real64 t|^17/17 ≤ 2.14*|real64 t|/2^53 := by
    calc |real64 t|^17/17 = |real64 t|^16*|real64 t|/17 := by rw [← pow_succ]
      _ ≤ 0.126^16*|real64 t|/17 := by gcongr
      _ = 0.126^16/17*|real64 t| := by ring
      _ ≤ 2.14/2^53*|real64 t| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      _ = _ := by ring
  refine ⟨fo, ?_⟩
  -- The C code, with a name for `rest`.
  change |real64 (dfma (dmul t (dmul t t)) (rest (dmul t t) (dmul (dmul t t) (dmul t t))) t) -
    _| ≤ _
  have a := abs_le.mp T
  have b := abs_le.mp L
  have p := abs_nonneg (real64 t)
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

end AsIfReal.Math64.Atan2
