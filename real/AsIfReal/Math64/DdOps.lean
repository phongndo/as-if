import AsIfReal.Math64.DoubleDouble
import AsIfReal.Math64.Round
import AsIf.Math64.Source.Dd

/-!
Quotients and roots of double-doubles, and one rule for each operation of `kernels/math64/dd.h`.

`Approx κ ε x X` says that the double-double `x` stands for the real number `X`: its low word is at
most `κ` times the high one, and its relative error is at most `ε`. The rules `Approx.mul`,
`Approx.div` and so on take such operands and give such a result. All bounds are numbers in a proof
that uses them, so `norm_num` proves the two inequalities at the end of each rule. `Mid` is the
range of magnitudes that the operands may have.

The remainders in the quotient and in the root are exact: `quotient_rest` and `root_rest`.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x y : Sdd} {a b c : W64} {κ ν μ ε δ E C X Y : ℝ}

namespace DdOps

/-! Exact remainders. -/

theorem two_ne : (2:ℝ) ≠ 0 := by norm_num

theorem exponent_lt {i j : ℤ} (h : (2:ℝ)^i < 2^j) : i < j :=
  (zpow_lt_zpow_iff_right₀ (by norm_num)).mp h

theorem to_zpow (n : ℕ) : (1:ℝ)/2^n = 2^(-n:ℤ) := by rw [zpow_neg, zpow_natCast, one_div]

/-- A word that is not tiny, with all 53 bits of its integer. -/
theorem full (fc : finite c) (n : 1/2^1000 ≤ |real64 c|) : ∃ m e : ℤ, real64 c = m*2^e ∧
    |(m:ℝ)| ≤ 2^53 - 1 ∧ 2^52 ≤ |(m:ℝ)| ∧ |real64 c| = |(m:ℝ)| * 2^e := by
  obtain ⟨m, e, h, m1, -, -, m2⟩ := mantissa fc
  have p : (0:ℝ) < 2^e := by positivity
  have s : |real64 c| = |(m:ℝ)| * 2^e := by rw [h, abs_mul, abs_of_pos p]
  refine ⟨m, e, h, ?_, ?_, s⟩
  · have : |m| ≤ 2^53 - 1 := by omega
    rw [← Int.cast_abs]
    exact_mod_cast this
  · rcases m2 with m2 | m2
    · by_contra k
      have lt : |real64 c| < 2^(52:ℤ) * 2^(-1074:ℤ) := by
        have := mul_lt_mul_of_pos_right (not_le.mp k) p
        rw [← s, m2] at this
        exact_mod_cast this
      rw [← zpow_add₀ two_ne] at lt
      have := (n.trans_lt lt)
      rw [to_zpow] at this
      have := exponent_lt this
      omega
    · rw [← Int.cast_abs]
      exact_mod_cast m2

/-- **The remainder of a rounded quotient is a word**, so the fused operation returns it. -/
theorem quotient_rest (ha : finite a) (hb : finite b) (a1 : 1/2^450 ≤ |real64 a|)
    (a2 : |real64 a| ≤ 2^450) (b1 : 1/2^450 ≤ |real64 b|) (b2 : |real64 b| ≤ 2^450) :
    finite (ddiv a b) ∧
      |real64 (ddiv a b) - real64 a/real64 b| ≤ |real64 a/real64 b|/2^53 ∧
      finite (dfma (dneg (ddiv a b)) b a) ∧
      real64 (dfma (dneg (ddiv a b)) b a) = real64 a - real64 (ddiv a b) * real64 b := by
  have B0 : 0 < |real64 b| := lt_of_lt_of_le (by positivity) b1
  have A0 : 0 < |real64 a| := lt_of_lt_of_le (by positivity) a1
  have nb : real64 b ≠ 0 := abs_pos.mp B0
  have R := ddiv_rounded ha hb nb
  have v1 : 1/2^900 ≤ |real64 a/real64 b| := by
    rw [abs_div, le_div_iff₀ B0]
    calc 1/2^900 * |real64 b| ≤ 1/2^900 * 2^450 := by gcongr
      _ = 1/2^450 := by rw [show 900 = 450 + 450 from rfl, pow_add]; field_simp
      _ ≤ _ := a1
  have v2 : |real64 a/real64 b| ≤ 2^900 := by
    rw [abs_div, div_le_iff₀ B0]
    calc |real64 a| ≤ 2^450 := a2
      _ = 2^900 * (1/2^450) := by rw [show 900 = 450 + 450 from rfl, pow_add]; field_simp
      _ ≤ _ := by gcongr
  have fq := R.finite (v2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have err := R.error_normal fq (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) v1)
  refine ⟨fq, err, ?_⟩
  clear v2
  generalize ddiv a b = q at *
  have near := abs_sub_abs_le_abs_sub (real64 q) (real64 a/real64 b)
  have near' := abs_sub_abs_le_abs_sub (real64 a/real64 b) (real64 q)
  rw [abs_sub_comm] at near'
  have q1 : 1/2^1000 ≤ |real64 q| := by
    have : (1:ℝ)/2^1000 ≤ 1/2^900 * (1/2) := by
      rw [div_mul_div_comm, one_mul, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    generalize (1:ℝ)/2^1000 = w at *
    generalize (1:ℝ)/2^900 = z at *
    linarith
  obtain ⟨m, e, hm, m1, m2, m3⟩ := full ha (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) a1)
  obtain ⟨n, f, hn, n1, n2, n3⟩ := full hb (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) b1)
  obtain ⟨p, g, hp, p1, p2, p3⟩ := full fq q1
  -- The error is at most one unit in the last place of the quotient.
  have eg : (0:ℝ) < 2^g := by positivity
  have ef : (0:ℝ) < 2^f := by positivity
  have ee : (0:ℝ) < 2^e := by positivity
  have unit : |real64 q - real64 a/real64 b| ≤ 2^g := by
    have := mul_le_mul_of_nonneg_right p1 eg.le
    rw [← p3] at this
    linarith
  have size : |real64 a - real64 q * real64 b| ≤ |real64 b| * 2^g := by
    have : real64 a - real64 q * real64 b = -(real64 b * (real64 q - real64 a/real64 b)) := by
      field_simp; ring
    rw [this, abs_neg, abs_mul]
    gcongr
  have prod : |real64 a| = |real64 a/real64 b| * |real64 b| := by
    rw [abs_div, div_mul_cancel₀ _ B0.ne']
  have low : |real64 q| * |real64 b| / 2 ≤ |real64 a| := by
    rw [prod, div_le_iff₀ (by norm_num), mul_right_comm]
    gcongr
    linarith [abs_nonneg (real64 a/real64 b)]
  have high : |real64 a| ≤ 2 * (|real64 q| * |real64 b|) := by
    rw [prod, ← mul_assoc]
    gcongr
    linarith [abs_nonneg (real64 a/real64 b)]
  have e1 : f + g ≤ e := by
    have : (2:ℝ)^(103 + (f + g)) < 2^(53 + e) := by
      calc (2:ℝ)^(103 + (f + g)) = (2^52*2^g) * (2^52*2^f) / 2 := by
            rw [zpow_add₀ two_ne, zpow_add₀ two_ne]; norm_num; ring
        _ ≤ |real64 q| * |real64 b| / 2 := by rw [p3, n3]; gcongr
        _ ≤ |real64 a| := low
        _ < 2^53 * 2^e := by rw [m3]; gcongr; linarith
        _ = _ := by rw [zpow_add₀ two_ne]; norm_num
    have := exponent_lt this
    omega
  have e2 : -1074 ≤ f + g := by
    have : (2:ℝ)^(-450:ℤ) < 2^(107 + (f + g)) := by
      calc (2:ℝ)^(-450:ℤ) = 1/2^450 := by rw [to_zpow]; norm_num
        _ ≤ |real64 a| := a1
        _ ≤ 2 * (|real64 q| * |real64 b|) := high
        _ < 2 * ((2^53*2^g) * (2^53*2^f)) := by rw [p3, n3]; gcongr <;> linarith
        _ = _ := by rw [zpow_add₀ two_ne, zpow_add₀ two_ne]; norm_num; ring
    have := exponent_lt this
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, e = f + g + j := ⟨(e - (f+g)).toNat, by omega⟩
  have eq : real64 (dneg q) * real64 b + real64 a = ((m*2^j - p*n : ℤ) : ℝ) * 2^(f+g) := by
    rw [real64_dneg, hm, hn, hp, hj, zpow_add₀ two_ne (f+g) j, zpow_natCast, zpow_add₀ two_ne f g]
    push_cast
    ring
  have fits : |real64 (dneg q) * real64 b + real64 a| ≤ 2^53 * 2^(f+g) := by
    rw [real64_dneg, show -real64 q * real64 b + real64 a = real64 a - real64 q * real64 b by ring,
      zpow_add₀ two_ne]
    refine size.trans ?_
    rw [n3, ← mul_assoc]
    gcongr
    linarith
  have pos : (0:ℝ) < 2^(f+g) := by positivity
  obtain ⟨fr, er⟩ := (dfma_rounded (finite_dneg.mpr fq) hb ha).exact_of eq (by
    rw [eq, abs_mul, abs_of_pos pos] at fits
    have := le_of_mul_le_mul_right fits pos
    rw [← Int.cast_abs] at this
    exact_mod_cast this) e2 (by
    rw [real64_dneg, show -real64 q * real64 b + real64 a = real64 a - real64 q * real64 b by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc |real64 a| + |real64 q| * |real64 b| ≤ 2^450 + 2 * 2^450 :=
          add_le_add a2 (by linarith)
      _ ≤ 2^452 := by rw [show 452 = 450 + 2 from rfl, pow_add]; linarith [two_pow_pos 450]
      _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact ⟨fr, by rw [er, real64_dneg]; ring⟩

/-- **The remainder of a rounded root is a word.** -/
theorem root_rest (ha : finite a) (a1 : 1/2^450 ≤ real64 a) (a2 : real64 a ≤ 2^450) :
    finite (dsqrt a) ∧ |real64 (dsqrt a) - √(real64 a)| ≤ √(real64 a)/2^53 ∧
      finite (dfma (dneg (dsqrt a)) (dsqrt a) a) ∧
      real64 (dfma (dneg (dsqrt a)) (dsqrt a) a) = real64 a - real64 (dsqrt a)^2 := by
  have A0 : 0 < real64 a := lt_of_lt_of_le (by positivity) a1
  have R := dsqrt_rounded ha A0.le
  obtain ⟨fq, err⟩ := dsqrt_spec ha A0.le
  refine ⟨fq, err, ?_⟩
  generalize dsqrt a = q at *
  have S0 : 0 < √(real64 a) := Real.sqrt_pos.mpr A0
  have sq : √(real64 a) * √(real64 a) = real64 a := Real.mul_self_sqrt A0.le
  generalize √(real64 a) = S at *
  have n := abs_le.mp err
  have Q0 : 0 < real64 q := by linarith
  have q1 : 1/2^1000 ≤ |real64 q| := by
    rw [abs_of_pos Q0]
    by_contra lt
    have lt := not_le.mp lt
    have : S < 2*(1/2^1000) := by linarith
    have : real64 a < 2*(1/2^1000) * (2*(1/2^1000)) := by rw [← sq]; gcongr
    have : (2*(1/2^1000) * (2*(1/2^1000)) : ℝ) ≤ 1/2^450 := by
      rw [show (2*(1/2^1000) * (2*(1/2^1000)) : ℝ) = 1/2^1998 by
        rw [show 1998 = 999 + 999 from rfl, show 1000 = 999 + 1 from rfl, pow_add, pow_add]
        field_simp]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith
  obtain ⟨m, e, hm, m1, m2, m3⟩ := full ha (by
    rw [abs_of_pos A0]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans a1)
  obtain ⟨p, g, hp, p1, p2, p3⟩ := full fq q1
  rw [abs_of_pos A0] at m3
  rw [abs_of_pos Q0] at p3
  have eg : (0:ℝ) < 2^g := by positivity
  have ee : (0:ℝ) < 2^e := by positivity
  have low : real64 q * real64 q / 2 ≤ real64 a := by
    have := mul_le_mul (show real64 q ≤ (1+1/2^53)*S by linarith)
      (show real64 q ≤ (1+1/2^53)*S by linarith) Q0.le (by positivity)
    nlinarith [mul_pos S0 S0]
  have high : real64 a ≤ 2 * (real64 q * real64 q) := by
    have := mul_le_mul (show (1-1/2^53)*S ≤ real64 q by linarith)
      (show (1-1/2^53)*S ≤ real64 q by linarith) (by positivity) Q0.le
    nlinarith [mul_pos S0 S0]
  have e1 : g + g ≤ e := by
    have : (2:ℝ)^(103 + (g + g)) < 2^(53 + e) := by
      calc (2:ℝ)^(103 + (g + g)) = (2^52*2^g) * (2^52*2^g) / 2 := by
            rw [zpow_add₀ two_ne, zpow_add₀ two_ne]; norm_num; ring
        _ ≤ real64 q * real64 q / 2 := by rw [p3]; gcongr
        _ ≤ real64 a := low
        _ < 2^53 * 2^e := by rw [m3]; gcongr; linarith
        _ = _ := by rw [zpow_add₀ two_ne]; norm_num
    have := exponent_lt this
    omega
  have e2 : -1074 ≤ g + g := by
    have : (2:ℝ)^(-450:ℤ) < 2^(107 + (g + g)) := by
      calc (2:ℝ)^(-450:ℤ) = 1/2^450 := by rw [to_zpow]; norm_num
        _ ≤ real64 a := a1
        _ ≤ 2 * (real64 q * real64 q) := high
        _ < 2 * ((2^53*2^g) * (2^53*2^g)) := by rw [p3]; gcongr <;> linarith
        _ = _ := by rw [zpow_add₀ two_ne, zpow_add₀ two_ne]; norm_num; ring
    have := exponent_lt this
    omega
  have e3 : g ≤ 900 := by
    have : (2:ℝ)^(103 + (g + g)) ≤ 2^(450:ℤ) := by
      calc (2:ℝ)^(103 + (g + g)) = (2^52*2^g) * (2^52*2^g) / 2 := by
            rw [zpow_add₀ two_ne, zpow_add₀ two_ne]; norm_num; ring
        _ ≤ real64 q * real64 q / 2 := by rw [p3]; gcongr
        _ ≤ real64 a := low
        _ ≤ 2^450 := a2
        _ = _ := by rw [← zpow_natCast]; rfl
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  -- The root is off by at most half a unit in the last place.
  have half : |real64 q - S| ≤ 2^g/2 := by
    have top : S ≤ 2^(53+g) := by
      by_contra lt
      obtain ⟨c, fc, hc⟩ := exists_pow (e := 53+g) (by omega) (by omega)
      have := R.word_le fc (by rw [hc]; exact (not_le.mp lt).le)
      rw [hc, p3, zpow_add₀ two_ne] at this
      have := le_of_mul_le_mul_right this eg
      norm_num at this p1
      linarith
    have := R.error_pow fq (e := 53+g) (by omega) (by rwa [abs_of_pos S0])
    rwa [show 53 + g - 54 = g - 1 by ring, zpow_sub₀ two_ne, zpow_one] at this
  obtain ⟨j, hj⟩ : ∃ j : ℕ, e = g + g + j := ⟨(e - (g+g)).toNat, by omega⟩
  have eq : real64 (dneg q) * real64 q + real64 a = ((m*2^j - p*p : ℤ) : ℝ) * 2^(g+g) := by
    rw [real64_dneg, hm, hp, hj, zpow_add₀ two_ne (g+g) j, zpow_natCast, zpow_add₀ two_ne g g]
    push_cast
    ring
  have fits : |real64 (dneg q) * real64 q + real64 a| ≤ 2^53 * 2^(g+g) := by
    rw [real64_dneg, show -real64 q * real64 q + real64 a = (S - real64 q) * (S + real64 q) by
      rw [← sq]; ring, zpow_add₀ two_ne, abs_mul, abs_sub_comm S,
      abs_of_pos (show 0 < S + real64 q by linarith)]
    have h := abs_le.mp half
    have t : S + real64 q ≤ 2^54 * 2^g := by
      have := mul_le_mul_of_nonneg_right p1 eg.le
      rw [← p3] at this
      linarith
    calc |real64 q - S| * (S + real64 q) ≤ 2^g/2 * (2^54 * 2^g) := by gcongr
      _ = _ := by ring
  have pos : (0:ℝ) < 2^(g+g) := by positivity
  obtain ⟨fr, er⟩ := (dfma_rounded (finite_dneg.mpr fq) fq ha).exact_of eq (by
    rw [eq, abs_mul, abs_of_pos pos] at fits
    have := le_of_mul_le_mul_right fits pos
    rw [← Int.cast_abs] at this
    exact_mod_cast this) e2 (by
    rw [real64_dneg, show -real64 q * real64 q + real64 a = real64 a - real64 q * real64 q by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos Q0, abs_of_pos A0]
    calc real64 a + real64 q * real64 q ≤ 2^450 + 2 * 2^450 := add_le_add a2 (by linarith)
      _ ≤ 2^452 := by rw [show 452 = 450 + 2 from rfl, pow_add]; linarith [two_pow_pos 450]
      _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact ⟨fr, by rw [er, real64_dneg]; ring⟩

/-! The error of the low word, over real numbers. `P` is the size of the result. -/

private theorem abs_two {p q P Q : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q) : |p + q| ≤ P + Q :=
  (abs_add_le p q).trans (add_le_add hp hq)

private theorem near_two {w v e V : ℝ} (h : |w - v| ≤ e) (hv : |v| ≤ V) : |w| ≤ V + e := by
  have := abs_sub_abs_le_abs_sub w v
  linarith

/-- The quotient: `q + d + l` is the exact quotient of the high words, `w` is the low word of the
divisor and `t = q*w`. -/
theorem quotient_error {P T q d l t w s1 s2 r Z : ℝ} (P0 : 0 ≤ P) (κ0 : 0 ≤ κ) (ν0 : 0 ≤ ν)
    (ν1 : ν ≤ 1/2^30) (κ1 : κ ≤ 1/2^30) (T1 : T ≤ P/2^150) (hd : |d| ≤ P/2^53)
    (hl : |l| ≤ κ*P) (ht : |t| ≤ (1+1/2^53)*(ν*P)) (hw : |w| ≤ ν) (tq : t = q*w)
    (h1 : |s1 - (d + l)| ≤ |d + l|/2^53) (h2 : |s2 - (s1 - t)| ≤ |s1 - t|/2^53 + T)
    (h3 : |r - s2| ≤ |s2|/2^53 + T) (hZ : Z*(1+w) = q + d + l) :
    |r| ≤ (1+1/2^24)*(1/2^53 + κ + ν)*P ∧
      |q + r - Z| ≤ (1+1/2^24)*((1/2^53 + κ + ν)*(2/2^53 + ν) + (1/2^53 + κ)/2^53)*P := by
  have p1 := mul_nonneg κ0 P0
  have p2 := mul_nonneg ν0 P0
  have p3 := mul_nonneg κ0 p2
  have p4 := mul_nonneg ν0 p2
  have p5 := mul_le_mul_of_nonneg_right κ1 p2
  have p6 := mul_le_mul_of_nonneg_right ν1 p2
  have a1 := abs_two hd hl
  have a2 := near_two (h1.trans (div_le_div_of_nonneg_right a1 (by positivity))) a1
  have a3 : |s1 - t| ≤ (1+1/2^53)*(1/2^53 + κ + ν)*P := by
    have := (abs_sub s1 t).trans (add_le_add a2 ht)
    linarith
  have h2' := h2.trans (add_le_add_left (div_le_div_of_nonneg_right a3 (by positivity)) T)
  have a4 := near_two h2' a3
  have h3' := h3.trans (add_le_add_left (div_le_div_of_nonneg_right a4 (by positivity)) T)
  have a5 := near_two h3' a4
  have h1' := h1.trans (div_le_div_of_nonneg_right a1 (by positivity))
  refine ⟨by linarith, ?_⟩
  -- The low word stands for `n/(1+w)`.
  obtain ⟨n, hn⟩ : ∃ n, n = d + l - t := ⟨_, rfl⟩
  have b1 : |r - n| ≤ (1+1/2^25)*((1/2^53 + κ + ν)*(2/2^53) + (1/2^53 + κ)/2^53)*P := by
    rw [show r - n = (r - s2) + (s2 - (s1 - t)) + (s1 - (d + l)) by rw [hn]; ring]
    refine (abs_two (abs_two h3' h2') h1').trans ?_
    linarith
  have b2 : |n| ≤ (1+1/2^53)*(1/2^53 + κ + ν)*P := by
    rw [hn]
    refine ((abs_sub _ _).trans (add_le_add a1 ht)).trans ?_
    linarith
  have w1 := abs_le.mp (hw.trans ν1)
  have wp : 0 < 1 + w := by linarith
  have eq : q + r - Z = (r - n) + n*(w/(1+w)) := by
    have : Z = q + n/(1+w) := by
      rw [eq_comm, ← mul_left_inj' wp.ne', hZ, add_mul, div_mul_cancel₀ _ wp.ne', hn, tq]
      ring
    rw [this]
    field_simp
    ring
  have w2 : |w/(1+w)| ≤ (1+1/2^28)*ν := by
    rw [abs_div, abs_of_pos wp, div_le_iff₀ wp]
    have : (1+1/2^28)*ν*(1-1/2^30) ≤ (1+1/2^28)*ν*(1+w) := by gcongr; linarith
    linarith
  have b3 : |n*(w/(1+w))| ≤ (1+1/2^53)*(1/2^53 + κ + ν)*P * ((1+1/2^28)*ν) := by
    rw [abs_mul]
    gcongr
  rw [eq]
  refine (abs_two b1 b3).trans ?_
  linarith

/-- The root: `S` is the root of the high word and `q` its rounding, `Z` the exact root, and `d` the
remainder. -/
theorem root_error {S T q d l s1 s2 r Z : ℝ} (S0 : 0 < S) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1/2^30)
    (T0 : 0 ≤ T) (T1 : T ≤ S/2^150) (hq : |q - S| ≤ S/2^53) (hd : d = S^2 - q^2)
    (hl : |l| ≤ κ*S^2) (h1 : |s1 - (d + l)| ≤ |d + l|/2^53) (h2 : |s2 - s1*(1/2)| ≤ T*S)
    (h3 : |r - s2/q| ≤ |s2/q|/2^53 + T) (Z0 : 0 < Z) (hZ : Z^2 = S^2 + l) :
    |r| ≤ (1+1/2^24)*(1/2^53 + κ/2)*S ∧
      |q + r - Z| ≤ (1+1/2^24)*((2/2^53 + κ)*(2/2^53 + κ/4))*S := by
  have p1 := mul_nonneg κ0 S0.le
  have p2 := mul_nonneg κ0 p1
  have p3 := mul_le_mul_of_nonneg_right κ1 p1
  have q1 := abs_le.mp hq
  have q0 : 0 < q := by linarith
  -- All quotients by `q`, in terms of `S`.
  have d1 : |d| ≤ (1+1/2^54)*(2/2^53)*S*S := by
    rw [hd, show S^2 - q^2 = -(q - S)*(q + S) by ring, abs_mul, abs_neg]
    calc |q - S| * |q + S| ≤ S/2^53 * ((2+1/2^53)*S) := by
          gcongr
          rw [abs_of_pos (by linarith)]
          linarith
      _ = _ := by ring
  obtain ⟨n, hn⟩ : ∃ n, n = d + l := ⟨_, rfl⟩
  have n1 : |n| ≤ (1+1/2^54)*(2/2^53 + κ)*S*S := by
    have := mul_nonneg p1 S0.le
    rw [hn]
    refine (abs_two d1 hl).trans ?_
    linarith
  have over {v B : ℝ} (h : |v| ≤ B*S) (B0 : 0 ≤ B) : |v/q| ≤ (1+1/2^52)*B := by
    rw [abs_div, abs_of_pos q0, div_le_iff₀ q0]
    refine h.trans ?_
    have : (1+1/2^52)*B*((1-1/2^53)*S) ≤ (1+1/2^52)*B*q := by gcongr; linarith
    have := mul_nonneg B0 S0.le
    linarith
  have m1 := over n1 (by positivity)
  rw [← hn] at h1
  have e1 : |s1/q - n/q| ≤ (1+1/2^52)*((1+1/2^54)*(2/2^53 + κ)*S/2^53) := by
    rw [← sub_div]
    refine over (h1.trans ?_) (by positivity)
    rw [div_mul_eq_mul_div]
    gcongr
  have e2 : |s2/q - s1/q*(1/2)| ≤ (1+1/2^52)*T := by
    rw [div_mul_eq_mul_div, ← sub_div]
    exact over h2 T0
  have a1 := near_two e1 m1
  have a2 : |s1/q*(1/2)| ≤ ((1+1/2^52)*((1+1/2^54)*(2/2^53 + κ)*S) +
      (1+1/2^52)*((1+1/2^54)*(2/2^53 + κ)*S/2^53))*(1/2) := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
    gcongr
  have a3 := near_two e2 a2
  have h3' := h3.trans (add_le_add_left (div_le_div_of_nonneg_right a3 (by positivity)) T)
  have a4 := near_two h3' a3
  refine ⟨by linarith, ?_⟩
  -- The exact root is `q + n/(Z+q)`.
  have zq : (Z - q)*(Z + q) = n := by rw [hn, hd]; linarith [hZ]
  have Zlow : (1-1/2^29)*S ≤ Z := by
    by_contra lt
    have lt := not_le.mp lt
    have l1 := abs_le.mp hl
    have : Z^2 < ((1-1/2^29)*S)^2 := by gcongr
    have s2 : κ*S^2 ≤ 1/2^30*S^2 := by gcongr
    have : 0 < S^2 := by positivity
    linarith
  have sum : (2-1/2^28)*S ≤ Z + q := by linarith
  have pos : 0 < Z + q := by linarith
  have dz : |Z - q| ≤ (1+1/2^27)*((2/2^53 + κ)/2)*S := by
    have : |Z - q| * (Z + q) ≤ (1+1/2^54)*(2/2^53 + κ)*S*S := by
      have : |Z - q| * (Z + q) = |n| := by rw [← zq, abs_mul, abs_of_pos pos]
      rwa [this]
    have low : |Z - q| * ((2-1/2^28)*S) ≤ |Z - q| * (Z + q) := by gcongr
    have := le_of_mul_le_mul_right (a := S) (b := |Z - q| * (2-1/2^28))
      (c := (1+1/2^54)*(2/2^53 + κ)*S) (by linarith) S0
    linarith
  have last : |n/q*(1/2) - (Z - q)| ≤ (1+1/2^25)*((2/2^53 + κ)*(2/2^53 + κ)/8)*S := by
    have eq : n/q*(1/2) - (Z - q) = (Z - q)*(Z - q)/q*(1/2) := by
      rw [← zq]; field_simp; ring
    rw [eq, abs_mul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
    have := over (v := (Z - q)*(Z - q))
      (B := (1+1/2^27)*((2/2^53 + κ)/2)*((1+1/2^27)*((2/2^53 + κ)/2)*S)) (by
        rw [abs_mul]
        calc _ ≤ ((1+1/2^27)*((2/2^53 + κ)/2)*S) * ((1+1/2^27)*((2/2^53 + κ)/2)*S) := by gcongr
          _ = _ := by ring) (by positivity)
    linarith
  rw [show q + r - Z = (r - s2/q) + (s2/q - s1/q*(1/2)) + (s1/q - n/q)*(1/2) +
    (n/q*(1/2) - (Z - q)) by ring]
  have e3 : |(s1/q - n/q)*(1/2)| ≤ (1+1/2^52)*((1+1/2^54)*(2/2^53 + κ)*S/2^53)*(1/2) := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
    gcongr
  refine (abs_two (abs_two (abs_two h3' e2) e3) last).trans ?_
  linarith

/-- A bound against the high words as one against the exact result `Z`, and `H` is the high word. -/
theorem to_result {P Z H l e m c : ℝ} (P0 : 0 ≤ P) (m0 : 0 ≤ m) (c0 : 0 ≤ c)
    (hZ : (1-1/2^28)*P ≤ Z) (hH : (1-1/2^52)*P ≤ H) (hl : l ≤ (1+1/2^24)*m*P)
    (he : e ≤ (1+1/2^24)*c*P) : l ≤ (1+1/2^20)*m*H ∧ e ≤ (1+1/2^20)*c*Z := by
  have v : P ≤ (1+1/2^27)*Z := by linarith
  have h : P ≤ (1+1/2^27)*H := by linarith
  have V0 : 0 ≤ Z := by linarith
  have H0 : 0 ≤ H := by linarith
  have e1 := mul_le_mul_of_nonneg_left v c0
  have e2 := mul_le_mul_of_nonneg_left h m0
  have p1 := mul_nonneg c0 V0
  have p2 := mul_nonneg m0 H0
  constructor <;> linarith

theorem small_part {v : ℝ} (h : 1/2^900 ≤ v) : tiny ≤ v/2^151 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  rw [tiny, show 1075 = 900 + 24 + 151 from rfl, pow_add, div_mul_eq_mul_div, one_mul,
    div_mul_cancel_right₀ (by positivity), one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem wide {v : ℝ} (h : |v| ≤ 2^460 + 2^460) : |v| ≤ 2^1023 := by
  refine h.trans ?_
  rw [← two_mul, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

end DdOps
open DdOps

/-- **The relative error of a quotient of double-doubles**, in the form of `ddMul_spec`. With
`κ = ν = u` it is `11u²`. -/
theorem dd_div_spec (hx : Low κ x) (hy : Low ν y) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1/2^30) (ν0 : 0 ≤ ν)
    (ν1 : ν ≤ 1/2^30) (x1 : 1/2^450 ≤ |real64 x.hi|) (x2 : |real64 x.hi| ≤ 2^450)
    (y1 : 1/2^450 ≤ |real64 y.hi|) (y2 : |real64 y.hi| ≤ 2^450) :
    let r := asif_m64_dd_div x y
    Low ((1+1/2^20)*(1/2^53 + κ + ν)) r ∧ |realDD r - realDD x/realDD y| ≤
      (1+1/2^20)*((1/2^53 + κ + ν)*(2/2^53 + ν) + (1/2^53 + κ)/2^53) * |realDD x/realDD y| := by
  have t0 := tiny_pos
  have Y0 : 0 < |real64 y.hi| := lt_of_lt_of_le (by positivity) y1
  have ny : real64 y.hi ≠ 0 := abs_pos.mp Y0
  obtain ⟨fq, eq, fr, er⟩ := quotient_rest hx.1.1 hy.1.1 x1 x2 y1 y2
  unfold asif_m64_dd_div
  extract_lets q r s
  have fq : finite q := fq
  have fr : finite r := fr
  have eq : |real64 q - real64 x.hi/real64 y.hi| ≤ |real64 x.hi/real64 y.hi|/2^53 := eq
  have er : real64 r = real64 x.hi - real64 q * real64 y.hi := er
  clear_value q r
  obtain ⟨P, hP⟩ : ∃ P, P = |real64 x.hi/real64 y.hi| := ⟨_, rfl⟩
  have PY : P * |real64 y.hi| = |real64 x.hi| := by rw [hP, abs_div, div_mul_cancel₀ _ Y0.ne']
  have P1 : 1/2^900 ≤ P := by
    rw [hP, abs_div, le_div_iff₀ Y0]
    calc 1/2^900 * |real64 y.hi| ≤ 1/2^900 * 2^450 := by gcongr
      _ = 1/2^450 := by rw [show 900 = 450 + 450 from rfl, pow_add]; field_simp
      _ ≤ _ := x1
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) P1
  rw [← hP] at eq
  have over {v B : ℝ} (h : |v| ≤ B * |real64 y.hi|) : |v/real64 y.hi| ≤ B := by
    rwa [abs_div, div_le_iff₀ Y0]
  have back {v B : ℝ} (h : |v/real64 y.hi| ≤ B) : |v| ≤ B * |real64 y.hi| := by
    rwa [abs_div, div_le_iff₀ Y0] at h
  have dY : real64 r/real64 y.hi = real64 x.hi/real64 y.hi - real64 q := by
    rw [er, sub_div, mul_div_cancel_right₀ _ ny]
  have hd : |real64 r/real64 y.hi| ≤ P/2^53 := by rw [dY, abs_sub_comm]; exact eq
  have hl : |real64 x.lo/real64 y.hi| ≤ κ*P := over (by rw [mul_assoc, PY]; exact hx.2)
  have hw : |real64 y.lo/real64 y.hi| ≤ ν := over hy.2
  have hq : |real64 q| ≤ (1+1/2^53)*P := by
    have := abs_sub_abs_le_abs_sub (real64 q) (real64 x.hi/real64 y.hi)
    rw [← hP] at this
    linarith
  have ht : |real64 q * (real64 y.lo/real64 y.hi)| ≤ (1+1/2^53)*(ν*P) := by
    rw [abs_mul]
    calc _ ≤ ((1+1/2^53)*P)*ν := by gcongr
      _ = _ := by ring
  -- The three operations of the low word.
  have big {v B : ℝ} (h : |v/real64 y.hi| ≤ B*P) (hB : B ≤ 2) : |v| ≤ 2^460 := by
    refine (back h).trans ?_
    rw [mul_assoc, PY]
    calc B * |real64 x.hi| ≤ 2 * 2^450 := by gcongr
      _ = 2^451 := by rw [← pow_succ']
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have g1 : |real64 r + real64 x.lo| ≤ 2^460 + 2^460 :=
    (abs_add_le _ _).trans (add_le_add (big (B := 1/2^53) (by linarith) (by norm_num))
      (big hl (by linarith)))
  obtain ⟨f1, e1⟩ := dadd_spec fr hx.1.2 (wide g1)
  have g1' : |real64 (dadd r x.lo)/real64 y.hi| ≤ (1+1/2^53)*(1/2^53 + κ)*P := by
    refine over ?_
    have a := abs_sub_abs_le_abs_sub (real64 (dadd r x.lo)) (real64 r + real64 x.lo)
    have b := (abs_add_le (real64 r) (real64 x.lo)).trans (add_le_add (back hd) (back hl))
    linarith
  have g2 : |real64 (dneg q) * real64 y.lo| ≤ 2^460 := by
    have : real64 (dneg q) * real64 y.lo/real64 y.hi =
        -(real64 q * (real64 y.lo/real64 y.hi)) := by rw [real64_dneg]; ring
    refine big (B := (1+1/2^53)*ν) ?_ (by linarith)
    rw [this, abs_neg]
    linarith
  obtain ⟨f2, e2⟩ := dfma_spec (finite_dneg.mpr fq) hy.1.2 f1
    (wide ((abs_add_le _ _).trans (add_le_add g2 (big g1' (by linarith)))))
  generalize hs1 : dadd r x.lo = s1 at *
  have g3 : |real64 (dfma (dneg q) y.lo s1)/real64 y.hi| ≤ 4*P := by
    refine over ?_
    have a := abs_sub_abs_le_abs_sub (real64 (dfma (dneg q) y.lo s1))
      (real64 (dneg q) * real64 y.lo + real64 s1)
    have b := (abs_add_le (real64 (dneg q) * real64 y.lo) (real64 s1))
    have c : |real64 (dneg q) * real64 y.lo| ≤ 1*|real64 x.hi| := by
      rw [real64_dneg, abs_mul, abs_neg, ← PY]
      calc |real64 q| * |real64 y.lo| ≤ ((1+1/2^53)*P) * (ν*|real64 y.hi|) := by
            gcongr; exact hy.2
        _ = ((1+1/2^53)*ν) * (P*|real64 y.hi|) := by ring
        _ ≤ _ := by gcongr; linarith
    have d := back g1'
    have e : (1+1/2^53)*(1/2^53 + κ)*P*|real64 y.hi| ≤ 1*|real64 x.hi| := by
      rw [mul_assoc, PY]
      gcongr
      linarith
    have t : tiny ≤ 1*|real64 x.hi| := by
      have : (1:ℝ)/2^900 ≤ 1/2^450 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have := small_part (this.trans x1)
      linarith [abs_nonneg (real64 x.hi)]
    rw [mul_assoc, PY]
    linarith
  obtain ⟨f3, e3⟩ := ddiv_spec f2 hy.1.1 ny (by
    refine (g3.trans ?_).trans (pow_le_pow_right₀ (by norm_num) (show 902 ≤ 1023 by norm_num))
    have : P ≤ 2^900 := by
      rw [hP, abs_div, div_le_iff₀ Y0]
      calc |real64 x.hi| ≤ 2^450 := x2
        _ = 2^900 * (1/2^450) := by rw [show 900 = 450 + 450 from rfl, pow_add]; field_simp
        _ ≤ _ := by gcongr
    rw [show 902 = 900 + 2 from rfl, pow_add]
    linarith)
  generalize hs2 : dfma (dneg q) y.lo s1 = s2 at *
  obtain ⟨l, hl'⟩ : ∃ l, l = ddiv s2 y.hi := ⟨_, rfl⟩
  have hs : s = ⟨q, l⟩ := by rw [hl', ← hs2, ← hs1]
  rw [← hl'] at f3 e3
  clear_value s
  subst hs
  have T2 : tiny/|real64 y.hi| ≤ P/2^151 := by
    rw [div_le_iff₀ Y0, div_mul_eq_mul_div, PY]
    exact small_part ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans x1)
  have T3 := small_part P1
  have T0 : 0 < tiny/|real64 y.hi| := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = realDD x/realDD y := ⟨_, rfl⟩
  have w1 := abs_le.mp (hw.trans ν1)
  have wp : 0 < 1 + real64 y.lo/real64 y.hi := by linarith
  have eZ : Z*(1 + real64 y.lo/real64 y.hi) =
      real64 q + real64 r/real64 y.hi + real64 x.lo/real64 y.hi := by
    have ne : real64 y.hi + real64 y.lo ≠ 0 := by
      intro h
      rw [← mul_div_cancel_left₀ (real64 y.lo) ny, mul_div_assoc] at h
      have : real64 y.hi * (1 + real64 y.lo/real64 y.hi) = 0 := by linarith
      exact (mul_ne_zero ny wp.ne') this
    rw [hZ, dY]
    unfold realDD
    field_simp
    ring
  obtain ⟨l1, l2⟩ := quotient_error (T := tiny/|real64 y.hi| + tiny) P0.le κ0 ν0 ν1 κ1
    (by linarith) hd hl ht hw rfl (s1 := real64 s1/real64 y.hi) (s2 := real64 s2/real64 y.hi)
    (r := real64 l) (by
      rw [← add_div, ← sub_div, abs_div, abs_div, div_right_comm]
      gcongr) (by
      have : real64 s1/real64 y.hi - real64 q * (real64 y.lo/real64 y.hi) =
          (real64 (dneg q) * real64 y.lo + real64 s1)/real64 y.hi := by rw [real64_dneg]; ring
      rw [this, ← sub_div, abs_div, abs_div, div_right_comm]
      have := div_le_div_of_nonneg_right e2 Y0.le
      rw [add_div] at this
      linarith) (by linarith) eZ
  have hZP : (1-1/2^28)*P ≤ |Z| := by
    have a : (1-κ)*P ≤ |Z| * (1+ν) := by
      have : |Z| * |1 + real64 y.lo/real64 y.hi| =
          |real64 x.hi/real64 y.hi + real64 x.lo/real64 y.hi| := by
        rw [← abs_mul, eZ, dY]; congr 1; ring
      have b := abs_sub_abs_le_abs_sub (real64 x.hi/real64 y.hi) (-(real64 x.lo/real64 y.hi))
      rw [abs_neg, sub_neg_eq_add, ← this, ← hP] at b
      have : |Z| * |1 + real64 y.lo/real64 y.hi| ≤ |Z| * (1+ν) := by
        rw [abs_of_pos wp]
        gcongr
        exact (le_abs_self _).trans hw
      linarith
    have b := mul_le_mul_of_nonneg_right κ1 P0.le
    have c := mul_le_mul_of_nonneg_left ν1 (abs_nonneg Z)
    linarith
  have hH : (1-1/2^52)*P ≤ |real64 q| := by
    have := abs_sub_abs_le_abs_sub (real64 x.hi/real64 y.hi) (real64 q)
    rw [abs_sub_comm, ← hP] at this
    linarith
  obtain ⟨k1, k2⟩ := to_result P0.le (by positivity) (by positivity) hZP hH l1 l2
  rw [← hZ]
  exact ⟨⟨⟨fq, f3⟩, k1⟩, k2⟩

/-- **The relative error of the root of a double-double.** With `κ = u` it is below `7u²`. -/
theorem dd_sqrt_spec (hx : Low κ x) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1/2^30) (x1 : 1/2^450 ≤ real64 x.hi)
    (x2 : real64 x.hi ≤ 2^450) :
    let r := asif_m64_dd_sqrt x
    Low ((1+1/2^20)*(1/2^53 + κ/2)) r ∧ |realDD r - √(realDD x)| ≤
      (1+1/2^20)*((2/2^53 + κ)*(2/2^53 + κ/4)) * √(realDD x) := by
  have t0 := tiny_pos
  have X0 : 0 < real64 x.hi := lt_of_lt_of_le (by positivity) x1
  obtain ⟨fq, eq, fr, er⟩ := root_rest hx.1.1 x1 x2
  unfold asif_m64_dd_sqrt
  extract_lets q d r
  have fq : finite q := fq
  have fd : finite d := fr
  have eq : |real64 q - √(real64 x.hi)| ≤ √(real64 x.hi)/2^53 := eq
  have ed : real64 d = real64 x.hi - real64 q^2 := er
  clear_value q d
  have S0 : 0 < √(real64 x.hi) := Real.sqrt_pos.mpr X0
  have sq : √(real64 x.hi)^2 = real64 x.hi := Real.sq_sqrt X0.le
  have S1 : 1/2^225 ≤ √(real64 x.hi) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) x1)
    rw [div_pow, one_pow, ← pow_mul]
  have S2 : √(real64 x.hi) ≤ 2^225 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact x2
  have lo := hx.2
  rw [abs_of_pos X0, ← sq] at lo
  rw [← sq] at ed x1 x2
  generalize √(real64 x.hi) = S at *
  have n := abs_le.mp eq
  have Q0 : 0 < real64 q := by linarith
  have SS : 0 < S^2 := by positivity
  have d1 : |real64 d| ≤ S^2 := by
    rw [ed, abs_le]
    have : real64 q^2 ≤ ((1+1/2^53)*S)^2 := by gcongr; linarith
    constructor <;> nlinarith [sq_nonneg (real64 q)]
  have l1 : |real64 x.lo| ≤ S^2 := lo.trans (by nlinarith)
  have up : (2:ℝ)^450 ≤ 2^460 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a1 := (abs_add_le (real64 d) (real64 x.lo)).trans (add_le_add d1 l1)
  obtain ⟨f1, e1⟩ := dadd_spec fd hx.1.2 (wide (a1.trans (by linarith)))
  have half : real64 0x3fe0000000000000#64 = 2^(-1:ℤ) := by
    rw [(real64_power (b := 1022) (by decide) (by norm_num) (by norm_num)).2]; norm_num
  have fh : finite 0x3fe0000000000000#64 := by unfold Float64.finite; decide
  have b1 : |real64 (dadd d x.lo)| ≤ 3*S^2 := by
    have := abs_sub_abs_le_abs_sub (real64 (dadd d x.lo)) (real64 d + real64 x.lo)
    linarith
  generalize h1 : dadd d x.lo = s1 at *
  have two : (2:ℝ)^(-1:ℤ) = 1/2 := by norm_num
  obtain ⟨f2, e2⟩ := dmul_pow_error f1 fh half (wide (by
    rw [two, abs_mul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
    linarith))
  rw [two] at e2
  have t3 : tiny ≤ S^2/2^151 := small_part ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans x1)
  have t2 : tiny ≤ S/2^151 := small_part ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans S1)
  have b2 : |real64 (dmul s1 0x3fe0000000000000#64)| ≤ 2*S^2 := by
    have := abs_sub_abs_le_abs_sub (real64 (dmul s1 0x3fe0000000000000#64)) (real64 s1 * (1/2))
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)] at this
    linarith
  generalize h2 : dmul s1 0x3fe0000000000000#64 = s2 at *
  obtain ⟨f3, e3⟩ := ddiv_spec f2 fq Q0.ne' (by
    rw [abs_div, abs_of_pos Q0, div_le_iff₀ Q0]
    have : S ≤ 2*real64 q := by linarith
    calc |real64 s2| ≤ 2*S^2 := b2
      _ = 2*S*S := by ring
      _ ≤ 2*2^225*(2*real64 q) := by gcongr
      _ = 2^227*real64 q := by rw [show 227 = 225 + 2 from rfl, pow_add]; ring
      _ ≤ _ := by gcongr <;> norm_num)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = √(realDD x) := ⟨_, rfl⟩
  have xp : 0 < realDD x := by
    have := abs_le.mp lo
    have : κ*S^2 ≤ 1/2^30*S^2 := by gcongr
    unfold realDD
    linarith
  have Z0 : 0 < Z := hZ ▸ Real.sqrt_pos.mpr xp
  have ZZ : Z^2 = S^2 + real64 x.lo := by rw [hZ, Real.sq_sqrt xp.le, realDD, sq]
  have T4 : tiny/S*S = tiny := div_mul_cancel₀ _ S0.ne'
  have T5 : tiny/S ≤ S/2^151 := by
    rw [div_le_iff₀ S0]
    linarith
  have T6 : 0 < tiny/S := by positivity
  obtain ⟨k1, k2⟩ := root_error (T := tiny/S + tiny) S0 κ0 κ1 (by linarith) (by linarith) eq ed lo
    e1 (by rw [add_mul, T4]; have := mul_pos t0 S0; linarith)
    (e3.trans (by linarith)) Z0 ZZ
  have hZP : (1-1/2^28)*S ≤ Z := by
    by_contra lt
    have : Z^2 < ((1-1/2^28)*S)^2 := by gcongr; exact not_le.mp lt
    have := abs_le.mp lo
    have : κ*S^2 ≤ 1/2^30*S^2 := by gcongr
    linarith
  obtain ⟨m1, m2⟩ := to_result S0.le (by positivity) (by positivity) hZP
    (show (1-1/2^52)*S ≤ real64 q by linarith) k1 k2
  rw [← hZ]
  subst h1 h2
  exact ⟨⟨⟨fq, f3⟩, by rwa [← abs_of_pos Q0] at m1⟩, m2⟩

/-! ## Approximations of real numbers -/

/-- The double-double `x` stands for the number `X`: its low word is at most `κ` times the high one,
and its relative error is at most `ε`. -/
structure Approx (κ ε : ℝ) (x : Sdd) (X : ℝ) : Prop where
  low : Low κ x
  near : |realDD x - X| ≤ ε * |X|

/-- A magnitude far from both ends of the format. -/
def Mid (v : ℝ) : Prop := 1/2^400 ≤ |v| ∧ |v| ≤ 2^400

/-- A word stands for itself. -/
theorem Approx.word (ha : finite a) : Approx 0 0 ⟨a, 0#64⟩ (real64 a) := by
  have z : real64 0#64 = 0 := real64_zero
  exact ⟨⟨⟨ha, finite_zero⟩, by rw [z]; simp⟩, by unfold realDD; rw [z]; simp⟩

theorem Approx.of_low (h : Low κ x) : Approx κ 0 x (realDD x) := ⟨h, by simp⟩

theorem Approx.mono (h : Approx κ ε x X) (k : κ ≤ μ) (e : ε ≤ E) : Approx μ E x X :=
  ⟨h.low.mono k, h.near.trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))⟩

/-- The errors of two steps. -/
theorem DdOps.two_steps {v Y X : ℝ} (h : |v - Y| ≤ ε * |Y|) (n : |Y - X| ≤ δ * |X|) (ε0 : 0 ≤ ε)
    (e : (1+ε)*(1+δ) ≤ 1+E) : |v - X| ≤ E * |X| := by
  have a := abs_sub_abs_le_abs_sub Y X
  have b : ε * |Y| ≤ ε * ((1+δ) * |X|) := by gcongr; linarith
  have c := mul_le_mul_of_nonneg_right e (abs_nonneg X)
  rw [show v - X = (v - Y) + (Y - X) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem Approx.trans (h : Approx κ ε x Y) (n : |Y - X| ≤ δ * |X|) (ε0 : 0 ≤ ε)
    (e : (1+ε)*(1+δ) ≤ 1+E) : Approx κ E x X := ⟨h.low, two_steps h.near n ε0 e⟩

theorem DdOps.factor_of {v X : ℝ} (h : |v - X| ≤ ε * |X|) (ε0 : 0 ≤ ε) :
    ∃ d, |d| ≤ ε ∧ v = X*(1+d) := by
  by_cases z : X = 0
  · refine ⟨0, by simpa, ?_⟩
    rw [z, abs_zero, mul_zero, sub_zero] at h
    rw [z, zero_mul]
    exact abs_nonpos_iff.mp h
  · refine ⟨(v - X)/X, ?_, by field_simp; ring⟩
    rwa [abs_div, div_le_iff₀ (abs_pos.mpr z)]

/-- The relative error as a factor. -/
theorem Approx.factor (h : Approx κ ε x X) (ε0 : 0 ≤ ε) :
    ∃ d, |d| ≤ ε ∧ realDD x = X*(1+d) := factor_of h.near ε0

theorem Approx.neg (h : Approx κ ε x X) : Approx κ ε ⟨dneg x.hi, dneg x.lo⟩ (-X) := by
  refine ⟨⟨⟨finite_dneg.mpr h.low.1.1, finite_dneg.mpr h.low.1.2⟩, ?_⟩, ?_⟩
  · rw [real64_dneg, real64_dneg, abs_neg, abs_neg]; exact h.low.2
  · have : realDD ⟨dneg x.hi, dneg x.lo⟩ - -X = -(realDD x - X) := by
      unfold realDD; rw [real64_dneg, real64_dneg]; ring
    rw [this, abs_neg, abs_neg]; exact h.near

/-- The high word is close to the number too. -/
theorem Approx.hi (h : Approx κ ε x X) (κ1 : κ ≤ 1/2^20) (ε1 : ε ≤ 1/2^20) :
    (1-1/2^18)*|X| ≤ |real64 x.hi| ∧ |real64 x.hi| ≤ (1+1/2^18)*|X| := by
  have a := abs_sub_abs_le_abs_sub (realDD x) X
  have b := abs_sub_abs_le_abs_sub X (realDD x)
  rw [abs_sub_comm] at b
  have c := h.near
  obtain ⟨d, e⟩ := h.low.near
  have f := mul_le_mul_of_nonneg_right κ1 (abs_nonneg (real64 x.hi))
  have g := mul_le_mul_of_nonneg_right ε1 (abs_nonneg X)
  constructor <;> linarith

theorem DdOps.Low.nonneg (h : Low κ x) (n : real64 x.hi ≠ 0) : 0 ≤ κ :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.2) (abs_pos.mpr n)

/-- What the operations need from an operand. -/
theorem DdOps.operand (h : Approx κ ε x X) (r : Mid X) (κ1 : κ ≤ 1/2^20) (ε1 : ε ≤ 1/2^20) :
    0 ≤ κ ∧ 0 ≤ ε ∧ 1/2^401 ≤ |real64 x.hi| ∧ |real64 x.hi| ≤ 2^401 := by
  obtain ⟨a, b⟩ := h.hi κ1 ε1
  obtain ⟨r1, r2⟩ := r
  have X0 : 0 < |X| := lt_of_lt_of_le (by positivity) r1
  have lo : 1/2^401 ≤ |real64 x.hi| := by
    have : (1:ℝ)/2^401 = 1/2^400*(1/2) := by rw [pow_succ]; ring
    rw [this]
    generalize (1:ℝ)/2^400 = z at *
    linarith
  refine ⟨DdOps.Low.nonneg h.low (abs_pos.mp (lt_of_lt_of_le (by positivity) lo)),
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.near) X0, lo, ?_⟩
  rw [show (2:ℝ)^401 = 2^400*2 from pow_succ _ _]
  generalize (2:ℝ)^400 = z at *
  linarith

theorem DdOps.product_range {p q : ℝ} (p1 : 1/2^401 ≤ |p|) (p2 : |p| ≤ 2^401) (q1 : 1/2^401 ≤ |q|)
    (q2 : |q| ≤ 2^401) : |p*q| ≤ 2^1000 ∧ (2:ℝ)^(-900:ℤ) ≤ |p*q| := by
  rw [abs_mul]
  constructor
  · calc |p| * |q| ≤ 2^401*2^401 := by gcongr
      _ = 2^802 := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  · calc (2:ℝ)^(-900:ℤ) ≤ 2^(-802:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1/2^401*(1/2^401) := by
        rw [to_zpow, ← zpow_add₀ two_ne]; norm_num
      _ ≤ _ := by gcongr

theorem DdOps.wider {v : ℝ} (h1 : 1/2^401 ≤ v) (h2 : v ≤ 2^401) : 1/2^450 ≤ v ∧ v ≤ 2^450 :=
  ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans
    h1, h2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩

/-- **Normalization** keeps the number, also for a large low word. -/
theorem Approx.norm (h : Approx κ ε x X) (κ1 : κ ≤ 1/2) (ε1 : ε ≤ 1/2^20) (r : |X| ≤ 2^1000) :
    Approx (1/2^53) ε (asif_m64_dd_norm x) X := by
  have a := h.low.2.trans (mul_le_mul_of_nonneg_right κ1 (abs_nonneg _))
  have b := (abs_sub_abs_le_abs_sub _ _).trans
    (h.near.trans (mul_le_mul_of_nonneg_right ε1 (abs_nonneg X)))
  have c := abs_sub (realDD x) (real64 x.lo)
  rw [show realDD x - real64 x.lo = real64 x.hi by unfold realDD; ring] at c
  obtain ⟨l, e⟩ := ddNorm_spec h.low (κ1.trans (by norm_num)) (by
    have : (2:ℝ)^1000*4 ≤ 2^1020 := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have := abs_nonneg X
    generalize (2:ℝ)^1000 = u at *
    generalize (2:ℝ)^1020 = w at *
    linarith)
  refine ⟨l, ?_⟩
  change |realDD (ddNorm x) - X| ≤ _
  rw [e]
  exact h.near

theorem Approx.mul (hx : Approx κ ε x X) (hy : Approx ν δ y Y) (rx : Mid X) (ry : Mid Y)
    (κ1 : κ ≤ 1/2^30) (ν1 : ν ≤ 1/2^30) (ε1 : ε ≤ 1/2^20) (δ1 : δ ≤ 1/2^20)
    (k : (1+1/2^20)*(1/2^53 + κ + ν) ≤ μ)
    (e : (1+ε)*(1+δ)*(1 + (1+1/2^20)*(κ*ν + (2/2^53 + 2*κ + ν)/2^53)) ≤ 1+E) :
    Approx μ E (asif_m64_dd_mul x y) (X*Y) := by
  obtain ⟨κ0, ε0, x1, x2⟩ := operand hx rx (κ1.trans (by norm_num)) ε1
  obtain ⟨ν0, δ0, y1, y2⟩ := operand hy ry (ν1.trans (by norm_num)) δ1
  obtain ⟨r, n⟩ := product_range x1 x2 y1 y2
  obtain ⟨l, h⟩ := ddMul_spec hx.low hy.low κ0 κ1 ν0 ν1 r n
  refine ⟨l.mono k, two_steps (δ := (1+ε)*(1+δ) - 1) h ?_ (by positivity) (by linarith)⟩
  obtain ⟨p, hp, ep⟩ := hx.factor ε0
  obtain ⟨q, hq, eq⟩ := hy.factor δ0
  rw [ep, eq, show X*(1+p)*(Y*(1+q)) - X*Y = (p + q + p*q)*(X*Y) by ring, abs_mul]
  gcongr
  have : |p*q| ≤ ε*δ := by rw [abs_mul]; gcongr
  have := abs_add_three p q (p*q)
  linarith

theorem Approx.mul_d (hx : Approx κ ε x X) (ha : finite a) (rx : Mid X) (ra : Mid (real64 a))
    (κ1 : κ ≤ 1/2^30) (ε1 : ε ≤ 1/2^20) (k : (1+1/2^20)*(1/2^53 + κ) ≤ μ)
    (e : (1+ε)*(1 + (1+1/2^20)*((1/2^53 + κ)/2^53)) ≤ 1+E) :
    Approx μ E (asif_m64_dd_mul_d x a) (X*real64 a) := by
  obtain ⟨κ0, ε0, x1, x2⟩ := operand hx rx (κ1.trans (by norm_num)) ε1
  obtain ⟨-, -, y1, y2⟩ := operand (Approx.word ha) ra (by norm_num) (by norm_num)
  obtain ⟨r, n⟩ := product_range x1 x2 y1 y2
  obtain ⟨l, h⟩ := ddMulD_spec hx.low ha κ0 κ1 r n
  refine ⟨l.mono k, two_steps (δ := ε) h ?_ (by positivity) (by linarith)⟩
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx.near (abs_nonneg _)

theorem Approx.div (hx : Approx κ ε x X) (hy : Approx ν δ y Y) (rx : Mid X) (ry : Mid Y)
    (κ1 : κ ≤ 1/2^30) (ν1 : ν ≤ 1/2^30) (ε1 : ε ≤ 1/2^20) (δ1 : δ ≤ 1/2^20)
    (k : (1+1/2^20)*(1/2^53 + κ + ν) ≤ μ)
    (e : (1+ε)*(1 + (1+1/2^20)*((1/2^53 + κ + ν)*(2/2^53 + ν) + (1/2^53 + κ)/2^53)) ≤
      (1+E)*(1-δ)) : Approx μ E (asif_m64_dd_div x y) (X/Y) := by
  obtain ⟨κ0, ε0, x1, x2⟩ := operand hx rx (κ1.trans (by norm_num)) ε1
  obtain ⟨ν0, δ0, y1, y2⟩ := operand hy ry (ν1.trans (by norm_num)) δ1
  obtain ⟨x1, x2⟩ := wider x1 x2
  obtain ⟨y1, y2⟩ := wider y1 y2
  obtain ⟨l, h⟩ := dd_div_spec hx.low hy.low κ0 κ1 ν0 ν1 x1 x2 y1 y2
  have d1 : 0 < 1 - δ := by linarith
  refine ⟨l.mono k, two_steps (δ := (1+ε)/(1-δ) - 1) h ?_ (by positivity) ?_⟩
  · obtain ⟨p, hp, ep⟩ := hx.factor ε0
    obtain ⟨q, hq, eq⟩ := hy.factor δ0
    have Y0 : Y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) ry.1)
    have b := abs_le.mp hq
    have pos : 0 < 1 + q := by linarith
    rw [ep, eq, show X*(1+p)/(Y*(1+q)) - X/Y = ((p - q)/(1+q))*(X/Y) by field_simp; ring, abs_mul]
    gcongr
    rw [abs_div, abs_of_pos pos, div_sub_one d1.ne', div_le_div_iff₀ pos d1]
    have := abs_sub p q
    calc |p - q| * (1-δ) ≤ (ε + δ)*(1-δ) := by gcongr; linarith
      _ ≤ (ε + δ)*(1 + q) := by gcongr; linarith
      _ = _ := by ring
  · rw [add_sub_cancel, ← mul_div_assoc, div_le_iff₀ d1]
    linarith

theorem Approx.sqrt (hx : Approx κ ε x X) (pos : 0 < X) (rx : Mid X) (κ1 : κ ≤ 1/2^30)
    (ε1 : ε ≤ 1/2^20) (k : (1+1/2^20)*(1/2^53 + κ/2) ≤ μ)
    (e : (1 + ε*(1+ε)/2)*(1 + (1+1/2^20)*((2/2^53 + κ)*(2/2^53 + κ/4))) ≤ 1+E) :
    Approx μ E (asif_m64_dd_sqrt x) (√X) := by
  obtain ⟨κ0, ε0, x1, x2⟩ := operand hx rx (κ1.trans (by norm_num)) ε1
  obtain ⟨x1, x2⟩ := wider x1 x2
  obtain ⟨p, hp, ep⟩ := hx.factor ε0
  have b := abs_le.mp hp
  have H0 : 0 < real64 x.hi := by
    by_contra n
    have l := abs_le.mp hx.low.2
    rw [abs_of_nonpos (not_lt.mp n)] at l
    have : κ*(-real64 x.hi) ≤ 1/2^30*(-real64 x.hi) := by gcongr; linarith
    have : 0 < realDD x := by rw [ep]; exact mul_pos pos (by linarith)
    unfold realDD at this
    linarith
  rw [abs_of_pos H0] at x1 x2
  obtain ⟨l, h⟩ := dd_sqrt_spec hx.low κ0 κ1 x1 x2
  refine ⟨l.mono k, two_steps (δ := ε*(1+ε)/2) (Y := √(realDD x))
    (ε := (1+1/2^20)*((2/2^53 + κ)*(2/2^53 + κ/4)))
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg (realDD x))]) ?_ (by positivity) (by linarith)⟩
  · have p0 : 0 ≤ 1 + p := by linarith
    have r0 := Real.sqrt_nonneg (1+p)
    have sq := Real.sq_sqrt p0
    rw [ep, Real.sqrt_mul pos.le, show √X*√(1+p) - √X = (√(1+p) - 1)*√X by ring, abs_mul]
    gcongr
    generalize √(1+p) = r at *
    have low : 1 - ε ≤ r := by
      by_contra lt
      have : r^2 < (1-ε)^2 := by gcongr; exact not_le.mp lt
      nlinarith
    have eq : |r - 1| * (r + 1) = |p| := by
      rw [show p = (r - 1)*(r + 1) by linarith, abs_mul, abs_of_pos (show 0 < r + 1 by linarith)]
    have a : |r - 1| * (2 - ε) ≤ ε := by
      refine le_trans ?_ (eq.trans_le hp)
      gcongr
      linarith
    have c : ε ≤ ε*(1+ε)/2 * (2-ε) := by nlinarith [mul_nonneg ε0 ε0]
    exact le_of_mul_le_mul_right (a.trans c) (by linarith)

/-- **Sums.** `C` measures cancellation: it is 1 for operands of one sign. See `far_same_sign` and
`far_larger`. -/
theorem Approx.add (hx : Approx κ ε x X) (hy : Approx κ ε y Y) (rx : |X| ≤ 2^900) (ry : |Y| ≤ 2^900)
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1/2^30) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1/2^30) (C1 : 1 ≤ C) (C2 : C ≤ 2^8)
    (far : |X| + |Y| ≤ C * |X + Y|) (k : (1+1/2^18)*(1/2^53 + κ*C) ≤ μ)
    (e : (1+C*ε)*(1 + (1+1/2^18)*((1/2^53 + 2*(κ*C))/2^53)) ≤ 1+E) :
    Approx μ E (asif_m64_dd_add x y) (X + Y) := by
  have n1 := hx.near
  have n2 := hy.near
  have range {z : Sdd} {Z : ℝ} (h : Approx κ ε z Z) (r : |Z| ≤ 2^900) :
      |real64 z.hi - Z| ≤ 1/2^28*|Z| ∧ |real64 z.hi| ≤ 2^1000 := by
    have a := h.near
    have b := h.low.2
    obtain ⟨-, u⟩ := h.hi (κ1.trans (by norm_num)) (ε1.trans (by norm_num))
    have f := mul_le_mul_of_nonneg_right κ1 (abs_nonneg (real64 z.hi))
    have g := mul_le_mul_of_nonneg_right ε1 (abs_nonneg Z)
    have := abs_nonneg Z
    constructor
    · rw [show real64 z.hi - Z = (realDD z - Z) - real64 z.lo by unfold realDD; ring]
      refine (abs_sub _ _).trans ?_
      linarith
    · have : (2:ℝ)^900*2 ≤ 2^1000 := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith
  obtain ⟨a1, a2⟩ := range hx rx
  obtain ⟨b1, b2⟩ := range hy ry
  have S0 := abs_nonneg (X + Y)
  have CS : C * |X + Y| ≤ 2^8 * |X + Y| := by gcongr
  have CS0 : 0 ≤ C * |X + Y| := by positivity
  have far' : |real64 x.hi| + |real64 y.hi| ≤ (1+1/2^18)/(1+1/2^20)*C *
      |real64 x.hi + real64 y.hi| := by
    have c1 := abs_sub_abs_le_abs_sub (real64 x.hi) X
    have c2 := abs_sub_abs_le_abs_sub (real64 y.hi) Y
    have c3 := abs_sub_abs_le_abs_sub (X + Y) (real64 x.hi + real64 y.hi)
    have c4 := abs_add_le (real64 x.hi - X) (real64 y.hi - Y)
    rw [abs_sub_comm, show real64 x.hi + real64 y.hi - (X + Y) =
      (real64 x.hi - X) + (real64 y.hi - Y) by ring] at c3
    have low : (1-1/2^19)*|X + Y| ≤ |real64 x.hi + real64 y.hi| := by linarith
    have : (1+1/2^18)/(1+1/2^20)*C*((1-1/2^19)*|X + Y|) ≤
        (1+1/2^18)/(1+1/2^20)*C * |real64 x.hi + real64 y.hi| := by gcongr
    refine le_trans ?_ this
    rw [show (1+1/2^18)/(1+1/2^20)*C*((1-1/2^19)*|X + Y|) =
      (1+1/2^18)/(1+1/2^20)*(1-1/2^19)*(C*|X + Y|) by ring]
    have : (1+1/2^27 : ℝ)*(C*|X + Y|) ≤ (1+1/2^18)/(1+1/2^20)*(1-1/2^19)*(C*|X + Y|) := by
      gcongr; norm_num
    linarith
  have sm : κ*C ≤ 1/2^21 := by
    calc κ*C ≤ 1/2^30*2^8 := by gcongr
      _ ≤ _ := by norm_num
  have kC := mul_nonneg κ0 (zero_le_one.trans C1)
  obtain ⟨l, h⟩ := ddAdd_spec hx.low hy.low a2 b2 κ0 (C := (1+1/2^18)/(1+1/2^20)*C) (by positivity)
    (by
      calc κ*((1+1/2^18)/(1+1/2^20)*C) = (1+1/2^18)/(1+1/2^20)*(κ*C) := by ring
        _ ≤ (1+1/2^18)/(1+1/2^20)*(1/2^30*2^8) := by gcongr
        _ ≤ _ := by norm_num) far'
  have r : κ*((1+1/2^18)/(1+1/2^20)*C)*(1+1/2^20) = (1+1/2^18)*(κ*C) := by field_simp
  refine ⟨l.mono (le_trans ?_ k), two_steps (δ := C*ε) h ?_ (by positivity) ?_⟩
  · linarith
  · rw [show realDD x + realDD y - (X + Y) = (realDD x - X) + (realDD y - Y) by ring]
    refine (abs_add_le _ _).trans ((add_le_add n1 n2).trans ?_)
    rw [← mul_add, mul_comm C, mul_assoc]
    gcongr
  · refine le_trans ?_ e
    rw [mul_comm]
    gcongr ?_ * ?_
    linarith

end AsIfReal.Math64
