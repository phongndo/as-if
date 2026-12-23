import AsIfReal.Math64.Ops

/-!
Error-free transformations of binary64 words over the real numbers: TwoSum, FastTwoSum and TwoProd,
as `kernels/math64/base.h` has them. Each gives a pair whose unevaluated sum is the exact result.
FastTwoSum without its order condition and TwoProd with underflow have a small error instead.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {a b : W64}

/-- The number that an unevaluated sum of two words stands for. -/
noncomputable def realDD (r : Sdd) : ℝ := real64 r.hi + real64 r.lo

/-- Both words of a pair are finite. -/
def finiteDD (r : Sdd) : Prop := finite r.hi ∧ finite r.lo

/-- A result of at most `2^e` in magnitude, for the bounds in this file. -/
private theorem pow_split (e : ℕ) : (2:ℝ)^(e+1) = 2^e + 2^e := by rw [pow_succ]; ring

theorem add_abs {x y : ℝ} {e : ℕ} (hx : |x| ≤ 2^e) (hy : |y| ≤ 2^e) : |x + y| ≤ 2^(e+1) := by
  rw [pow_split]; exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem sub_abs {x y : ℝ} {e : ℕ} (hx : |x| ≤ 2^e) (hy : |y| ≤ 2^e) : |x - y| ≤ 2^(e+1) := by
  rw [pow_split]; exact (abs_sub _ _).trans (add_le_add hx hy)

/-- A rounding stays below a power of two. -/
theorem Rounded64.below {v : ℝ} {y : W64} (h : Rounded64 v y) {e : ℕ} (he : e ≤ 1023)
    (le : |v| ≤ 2^e) : Float64.finite y ∧ |real64 y| ≤ 2^e := by
  refine ⟨h.finite (le.trans (pow_le_pow_right₀ (by norm_num) he)), ?_⟩
  have := h.le_pow (e := e) (by omega) (by omega) (by rwa [zpow_natCast])
  rwa [zpow_natCast] at this

private theorem real_of_val {x y : ℤ} {c d : W64}
    (h : Float64.val c + Float64.val d = x + y) : real64 c + real64 d = (x:ℝ)/2^F.q + (y:ℝ)/2^F.q := by
  rw [real64_unit, real64_unit, ← add_div, ← add_div, ← Int.cast_add, h, Int.cast_add]

/-- **TwoSum.** The pair is the exact sum, and its high word the rounded one. -/
theorem two_sum (ha : finite a) (hb : finite b) (ra : |real64 a| ≤ 2^1020) (rb : |real64 b| ≤ 2^1020) :
    let r := asif_m64_two_sum a b
    finiteDD r ∧ r.hi = dadd a b ∧ realDD r = real64 a + real64 b ∧
      |real64 r.lo| ≤ |real64 a + real64 b|/2^53 := by
  have s := (dadd_rounded ha hb).below (e := 1021) (by norm_num) (add_abs ra rb)
  have v := (dsub_rounded s.1 ha).finite ((sub_abs s.2 (ra.trans (pow_le_pow_right₀ (by norm_num)
    (by norm_num)))).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨-, fe, eq⟩ := Float64.twoSum_exact ha hb s.1 v
  have sum : real64 (dadd a b) + real64 (Float64.residual a b) = real64 a + real64 b :=
    real_of_val eq
  have err := (dadd_spec ha hb ((add_abs ra rb).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))).2
  refine ⟨⟨s.1, fe⟩, rfl, sum, ?_⟩
  change |real64 (Float64.residual a b)| ≤ _
  rw [show real64 (Float64.residual a b) = -(real64 (dadd a b) - (real64 a + real64 b)) by linarith,
    abs_neg]
  exact err

/-- **FastTwoSum** for `|b| ≤ |a|`, or `a = 0`. -/
theorem fast_two_sum (ha : finite a) (hb : finite b) (ra : |real64 a| ≤ 2^1020)
    (rb : |real64 b| ≤ 2^1020) (order : |real64 b| ≤ |real64 a| ∨ real64 a = 0) :
    let r := asif_m64_fast_two_sum a b
    finiteDD r ∧ r.hi = dadd a b ∧ realDD r = real64 a + real64 b ∧
      |real64 r.lo| ≤ |real64 a + real64 b|/2^53 := by
  have s := (dadd_rounded ha hb).below (e := 1021) (by norm_num) (add_abs ra rb)
  have err := (dadd_spec ha hb ((add_abs ra rb).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))).2
  have key : finite (dsub b (dsub (dadd a b) a)) ∧
      real64 (dadd a b) + real64 (dsub b (dsub (dadd a b) a)) = real64 a + real64 b := by
    rcases order with order | z
    · have o : (Float64.val b).natAbs ≤ (Float64.val a).natAbs := by
        rw [real64_unit, real64_unit, abs_div, abs_div, abs_of_pos (two_pow_pos F.q),
          div_le_div_iff_of_pos_right (two_pow_pos F.q), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
          Int.abs_eq_natAbs, Int.abs_eq_natAbs] at order
        omega
      obtain ⟨-, fe, eq⟩ := Float64.fastTwoSum_exact ha hb s.1 o
      exact ⟨fe, real_of_val eq⟩
    · have e1 := (dadd_rounded ha hb).exact hb (by rw [z, zero_add])
      have e2 := (dsub_rounded s.1 ha).exact hb (by rw [e1.2, z]; ring)
      have e3 := (dsub_rounded hb e2.1).exact finite_zero (by rw [e2.2, e1.2, z, real64_zero]; ring)
      exact ⟨e3.1, by rw [e3.2, e2.2, e1.2]; ring⟩
  refine ⟨⟨s.1, key.1⟩, rfl, key.2, ?_⟩
  change |real64 (dsub b (dsub (dadd a b) a))| ≤ _
  rw [show real64 (dsub b (dsub (dadd a b) a)) = -(real64 (dadd a b) - (real64 a + real64 b)) by
    linarith [key.2], abs_neg]
  exact err

/-- **FastTwoSum in any order.** The error of the pair is at most `2^-52` of the second operand. -/
theorem fast_two_sum_any (ha : finite a) (hb : finite b) (ra : |real64 a| ≤ 2^1020)
    (rb : |real64 b| ≤ 2^1020) :
    let r := asif_m64_fast_two_sum a b
    finiteDD r ∧ r.hi = dadd a b ∧ |realDD r - (real64 a + real64 b)| ≤ |real64 b|/2^52 := by
  rcases le_or_gt |real64 b| |real64 a| with le | lt
  · obtain ⟨f, h, e, -⟩ := fast_two_sum ha hb ra rb (.inl le)
    refine ⟨f, h, ?_⟩
    rw [e, sub_self, abs_zero]
    positivity
  · have ra' : |real64 a| ≤ 2^1021 := ra.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have rb' : |real64 b| ≤ 2^1022 := rb.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have s := (dadd_rounded ha hb).below (e := 1021) (by norm_num) (add_abs ra rb)
    have z := (dsub_rounded s.1 ha).below (e := 1022) (by norm_num) (sub_abs s.2 ra')
    have up : (2:ℝ)^1022 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have d0 := (dadd_spec ha hb ((add_abs ra rb).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))).2
    have d1 := (dsub_spec s.1 ha ((sub_abs s.2 ra').trans up)).2
    have d2 := dsub_spec hb z.1 (sub_abs rb' z.2)
    refine ⟨⟨s.1, d2.1⟩, rfl, ?_⟩
    change |real64 (dadd a b) + real64 (dsub b (dsub (dadd a b) a)) - (real64 a + real64 b)| ≤ _
    have d2 := d2.2
    generalize real64 (dsub b (dsub (dadd a b) a)) = e at *
    generalize real64 (dsub (dadd a b) a) = t at *
    generalize real64 (dadd a b) = h at *
    generalize real64 a = x at *
    generalize real64 b = y at *
    clear ra rb ra' rb' s z up ha hb
    have b0 : |h - (x+y)| ≤ 2*|y|/2^53 := d0.trans (by
      have := abs_add_le x y
      gcongr; linarith)
    have b1 : |t - (h-x)| ≤ (1 + 2/2^53)*|y|/2^53 := d1.trans (by
      have := abs_add_le (h-(x+y)) y
      rw [show h - (x+y) + y = h - x by ring] at this
      gcongr; linarith)
    have b2 : |e - (y-t)| ≤ (4/2^53)*|y|/2^53 := d2.trans (by
      have := abs_add_le (-(t-(h-x))) (-(h-(x+y)))
      rw [show -(t-(h-x)) + -(h-(x+y)) = y - t by ring, abs_neg, abs_neg] at this
      have p := abs_nonneg y
      gcongr
      refine this.trans ((add_le_add b1 b0).trans ?_)
      rw [← sub_nonneg]
      have : 4/2^53*|y| - ((1+2/2^53)*|y|/2^53 + 2*|y|/2^53) = |y| * ((1-2/2^53)/2^53) := by ring
      rw [this]
      positivity)
    have := abs_add_le (e-(y-t)) (-(t-(h-x)))
    rw [show e-(y-t) + -(t-(h-x)) = h + e - (x+y) by ring, abs_neg] at this
    have p := abs_nonneg y
    refine this.trans ((add_le_add b2 b1).trans ?_)
    rw [← sub_nonneg]
    have : |y|/2^52 - (4/2^53*|y|/2^53 + (1+2/2^53)*|y|/2^53) = |y| * ((1-6/2^53)/2^53) := by ring
    rw [this]
    positivity

/-- **TwoProd.** The pair is within `2^-1075` of the product, for every product in range. -/
theorem two_prod (ha : finite a) (hb : finite b) (r : |real64 a * real64 b| ≤ 2^1023) :
    let p := asif_m64_two_prod a b
    finiteDD p ∧ p.hi = dmul a b ∧ |realDD p - real64 a * real64 b| ≤ tiny ∧
      |real64 p.lo| ≤ |real64 a * real64 b|/2^53 + 2*tiny := by
  have h := dmul_rounded ha hb
  have fin := h.finite r
  have q := Float64.product_result ha hb fin
  have near : |realDD (asif_m64_two_prod a b) - real64 a * real64 b| ≤ tiny := by
    change |real64 (Float64.mul a b) + real64 (Float64.prodError a b) - _| ≤ _
    have c := q.closest
    unfold EFT.Product.Closest at c
    generalize Float64.mul a b = p at *
    generalize Float64.prodError a b = e at *
    have u := two_pow_pos F.q
    have eq : real64 p + real64 e - real64 a * real64 b =
        -((Float64.val a * Float64.val b - (EFT.Product.scale F : ℤ)*(Float64.val p + Float64.val e) : ℤ)
          : ℝ)/(2^F.q*2^F.q) := by
      rw [real64_unit, real64_unit, real64_unit, real64_unit, Int.cast_sub, Int.cast_mul, Int.cast_mul,
        Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_add]
      generalize (2:ℝ)^F.q = u at *
      field_simp
      ring
    have c : 2*|((Float64.val a * Float64.val b -
        (EFT.Product.scale F : ℤ)*(Float64.val p + Float64.val e) : ℤ) : ℝ)| ≤ 2^F.q := by
      rw [← Int.cast_abs, ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_pow, ← Int.cast_natCast (R := ℝ),
        ← Int.cast_natCast (R := ℝ), ← Int.cast_mul, Int.cast_le, Int.abs_eq_natAbs]
      unfold EFT.Product.scale at c ⊢
      omega
    rw [eq, abs_div, abs_neg, abs_of_pos (mul_pos u u), tiny, show 1075 = F.q + 1 from rfl, pow_succ,
      div_le_div_iff₀ (mul_pos u u) (by positivity), one_mul]
    generalize (2:ℝ)^F.q = u at *
    nlinarith
  refine ⟨⟨fin, q.low⟩, rfl, near, ?_⟩
  have err := h.error fin
  change |real64 (dmul a b) + real64 (asif_m64_two_prod a b).lo - _| ≤ _ at near
  have := abs_add_le (real64 (dmul a b) + real64 (asif_m64_two_prod a b).lo - real64 a * real64 b)
    (-(real64 (dmul a b) - real64 a * real64 b))
  rw [abs_neg, show real64 (dmul a b) + real64 (asif_m64_two_prod a b).lo - real64 a * real64 b +
    -(real64 (dmul a b) - real64 a * real64 b) = real64 (asif_m64_two_prod a b).lo by ring] at this
  linarith

/-- **TwoProd without error**, when the product is zero or at least `2^-969`. -/
theorem two_prod_exact (ha : finite a) (hb : finite b) (r : |real64 a * real64 b| ≤ 2^1023)
    (n : (2:ℝ)^(-969:ℤ) ≤ |real64 a * real64 b| ∨ real64 a * real64 b = 0) :
    let p := asif_m64_two_prod a b
    finiteDD p ∧ p.hi = dmul a b ∧ realDD p = real64 a * real64 b ∧
      |real64 p.lo| ≤ |real64 a * real64 b|/2^53 := by
  have h := dmul_rounded ha hb
  have fin := h.finite r
  have q := Float64.product_result ha hb fin
  have two : (2:ℝ) ≠ 0 := by norm_num
  have u := two_pow_pos F.q
  have dvd : (EFT.Product.scale F : ℤ) ∣ Float64.val a * Float64.val b := by
    rcases n with n | n
    · obtain ⟨m, e, ea, hm, he, -, -⟩ := mantissa ha
      obtain ⟨n', e', eb, hn, he', -, -⟩ := mantissa hb
      have s : -1074 ≤ e + e' := by
        by_contra c
        have m1 : |(m:ℝ)| < 2^(53:ℤ) := by rw [← Int.cast_abs]; exact_mod_cast hm
        have m2 : |(n':ℝ)| < 2^(53:ℤ) := by rw [← Int.cast_abs]; exact_mod_cast hn
        have p : (0:ℝ) < 2^(e+e') := by positivity
        have small : |(m:ℝ)| * |(n':ℝ)| < 2^(53:ℤ)*2^(53:ℤ) :=
          mul_lt_mul'' m1 m2 (abs_nonneg _) (abs_nonneg _)
        have step : (2:ℝ)^(e+e') ≤ 2^(-1075:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : |real64 a * real64 b| = |(m:ℝ)| * |(n':ℝ)| * 2^(e+e') := by
          rw [ea, eb, show (m:ℝ)*2^e*(n'*2^e') = m*n'*2^(e+e') by rw [zpow_add₀ two]; ring, abs_mul,
            abs_mul, abs_of_pos p]
        have : |real64 a * real64 b| < 2^(-969:ℤ) := by
          rw [this]
          calc _ < 2^(53:ℤ)*2^(53:ℤ)*(2:ℝ)^(e+e') := mul_lt_mul_of_pos_right small p
            _ ≤ 2^(53:ℤ)*2^(53:ℤ)*2^(-1075:ℤ) := mul_le_mul_of_nonneg_left step (by positivity)
            _ = 2^(-969:ℤ) := by rw [← zpow_add₀ two, ← zpow_add₀ two]; norm_num
        linarith
      obtain ⟨k, hk⟩ : ∃ k : ℕ, e + e' = k - 1074 := ⟨(e+e'+1074).toNat, by omega⟩
      refine ⟨m*n'*2^k, ?_⟩
      have real : ((Float64.val a * Float64.val b : ℤ) : ℝ) = ((2^F.q : ℕ) : ℤ) * (m*n'*2^k : ℤ) := by
        have : real64 a * real64 b = m*n'*(2^k/2^F.q) := by
          have z : (2:ℝ)^(e+e') = 2^k/2^F.q := by
            rw [hk, zpow_sub₀ two, zpow_natCast]; rfl
          rw [ea, eb, ← z, zpow_add₀ two]; ring
        rw [real64_unit, real64_unit, div_mul_div_comm, div_eq_iff (mul_pos u u).ne'] at this
        push_cast
        rw [this]
        generalize (2:ℝ)^F.q = u at *
        field_simp
      exact_mod_cast real
    · have : Float64.val a * Float64.val b = 0 := by
        rw [real64_unit, real64_unit, div_mul_div_comm, div_eq_zero_iff] at n
        rcases n with n | n
        · exact_mod_cast n
        · exact absurd n (mul_pos u u).ne'
      rw [this]; exact dvd_zero _
  have eq := q.exact.mpr dvd
  have sum : realDD (asif_m64_two_prod a b) = real64 a * real64 b := by
    change real64 (Float64.mul a b) + real64 (Float64.prodError a b) = _
    generalize Float64.mul a b = p at *
    generalize Float64.prodError a b = e at *
    rw [real64_unit, real64_unit, real64_unit, real64_unit, div_mul_div_comm, ← Int.cast_mul, eq,
      Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_left _ _ u.ne',
      Int.cast_add, add_div]
  refine ⟨⟨fin, q.low⟩, rfl, sum, ?_⟩
  have lo : real64 (asif_m64_two_prod a b).lo = -(real64 (dmul a b) - real64 a * real64 b) := by
    have : real64 (dmul a b) + real64 (asif_m64_two_prod a b).lo = real64 a * real64 b := sum
    linarith
  rw [lo, abs_neg]
  rcases n with n | n
  · refine h.error_normal fin (le_trans ?_ n)
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [n] at h ⊢
    rw [(h.exact finite_zero real64_zero.symm).2]
    simp

end AsIfReal.Math64
