import AsIfReal.Math64.Atan2Slow
import AsIfReal.Math64.Normal

/-!
**`atan2f` is correctly rounded** for all pairs of words, over the C code
`kernels/math64/atan2f.h`.

* `atan2f_correct`: for finite `x` and `y` with `y ≠ 0` the result is the rounded angle
  `Complex.arg (x + y i)`, for every fuel from some number on. No smaller fuel gives another result.
* `atan2f_nan`, `atan2f_axis`, `atan2f_vertical` and `atan2f_diagonal`: the result for the other
  pairs, as in Annex F of the C standard. `atan2f_pairs` shows that no pair is missing.
* `rounded_pi` and the three theorems after it: the constants in these results are the rounded
  multiples of `π/4`. `atan2f_zero_arg` is the angle for `y = 0`.
-/

namespace AsIfReal.Math64.Atan2
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real TrigSide

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! Signs. -/

/-- The sign bit. -/
def neg (x : W) : Bool := decide (2^31 ≤ x.toNat)

/-- The word `r`, below `2^31`, with the sign of `y`. -/
def withSign (y r : W) : W := r ||| (y &&& 0x80000000#32)

theorem mag32 (x : W) : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := and_low x (k := 31) rfl

theorem shift31 (x : W) : x >>> 31 = bit (neg x) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, neg]
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, show (bit true).toNat = 1 from rfl]; omega
  · rw [decide_eq_false h, show (bit false).toNat = 0 from rfl]; omega

theorem withSign_toNat {y r : W} (h : r.toNat < 2^31) :
    (withSign y r).toNat = r.toNat + cond (neg y) (2^31) 0 := by
  have := y.isLt
  have s : (y &&& 0x80000000#32).toNat = y.toNat/2^31 % 2*2^31 := by
    rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2^31 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_mul_two_pow]
    rcases Nat.lt_trichotomy i 31 with h | rfl | h
    · simp [show ¬ 31 ≤ i by omega, show 31 ≠ i by omega]
    · simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt
        (Nat.pow_le_pow_right (by decide) (show 32 ≤ i by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide))
        (Nat.pow_le_pow_right (by decide) (show 1 ≤ i - 31 by omega)))]
      simp
  unfold withSign neg
  by_cases c : 2^31 ≤ y.toNat
  · rw [decide_eq_true c, Bool.cond_true]
    exact or_high (by rw [s]; omega) h
  · rw [decide_eq_false c, Bool.cond_false, BitVec.toNat_or, s,
      show y.toNat/2^31 % 2*2^31 = 0 by omega, Nat.or_zero, Nat.add_zero]

/-- A rounded magnitude with a sign. -/
theorem rounds_signed {v : ℝ} {r : W} (y : W) (v0 : 0 < v) (h : Nearest32 v r) :
    Rounds32 (cond (neg y) (-v) v) (withSign y r) := by
  have lt : r.toNat < 2^31 := lt_of_le_of_lt h.1 (by decide)
  have e := withSign_toNat (y := y) lt
  unfold Rounds32 Rounds
  rw [e]
  cases neg y
  · exact .inl ⟨v0, h⟩
  · refine .inr ⟨neg_neg_of_pos v0, Nat.le_add_left _ _, ?_⟩
    rw [Bool.cond_true, Bool.cond_true, neg_neg, show Format.binary32.sign = 2^31 from rfl,
      Nat.add_sub_cancel]
    exact h

theorem real_sign (x : W) :
    real x = cond (neg x) (-real (x &&& 0x7fffffff#32)) (real (x &&& 0x7fffffff#32)) := by
  have m := mag32 x
  have lt : x.toNat % 2^31 < 2^31 := Nat.mod_lt _ (by norm_num)
  unfold real neg EFT.Lane.val EFT.signedVal
  rw [m, show EFT.Lane.F.sign = 2^31 from rfl, Nat.mod_mod, ite_eq_right (not_le.mpr lt)]
  by_cases h : 2^31 ≤ x.toNat
  · rw [ite_eq_left h, decide_eq_true h, Bool.cond_true]; push_cast; ring
  · rw [ite_eq_right h, decide_eq_false h, Bool.cond_false]

theorem real_zero {b : W} (h : b.toNat = 0) : real b = 0 := by
  rw [real_code (by omega), h]
  simp [value]

theorem real_positive {b : W} (h0 : 0 < b.toNat) (h1 : b.toNat < 0x7f800000) : 0 < real b := by
  obtain ⟨e, N, E, h⟩ := f2d_bits h0 h1
  rw [← e]
  exact h.bits.pos

/-! The C function in two parts. -/

theorem special32 (u : W) : BitVec.ule 0x7f7fffff#32 (u - 1#32) =
    decide (u.toNat = 0 ∨ 0x7f800000 ≤ u.toNat) := by
  have := u.isLt
  rw [BitVec.ule, BitVec.toNat_sub, decide_eq_decide]
  change 0x7f7fffff ≤ (2^32 - 1 + u.toNat) % 2^32 ↔ _
  omega

/-- The part of the C function for finite magnitudes `b` and `a` that are not zero. -/
def body (fuel : ℕ) (b a left sign : W) : Option W :=
  cond (d2f (dmul (asif_m64_atan2_fast (f2d b) (f2d a) left) 0x3feffffffffffff0#64) ==
      d2f (dmul (asif_m64_atan2_fast (f2d b) (f2d a) left) 0x3ff0000000000008#64))
    (some (d2f (dmul (asif_m64_atan2_fast (f2d b) (f2d a) left) 0x3feffffffffffff0#64) ||| sign)) <|
  cond (dlt (asif_m64_atan2_fast (f2d b) (f2d a) left) 0x3e60000000000000#64)
    (some (d2f (ddiv (f2d b) (f2d a) - 1#64) ||| sign)) <|
  (asif_m64_atan2_slow fuel (f2d b) (f2d a) left
    (d2f (dmul (asif_m64_atan2_fast (f2d b) (f2d a) left) 0x3feffffffffffff0#64))).map (· ||| sign)

-- Lean must not evaluate the guess to see whether the exact step starts.
attribute [local irreducible] asif_m64_atan2_slow in
theorem function_eq (fuel : ℕ) (y x : W) : as_if_atan2f_cr fuel y x =
    cond (decide (y.toNat % 2^31 = 0 ∨ 0x7f800000 ≤ y.toNat % 2^31) ||
        decide (x.toNat % 2^31 = 0 ∨ 0x7f800000 ≤ x.toNat % 2^31))
      (cond (decide (0x7f800000 < y.toNat % 2^31) || decide (0x7f800000 < x.toNat % 2^31))
        (some 0x7fc00000#32)
        (some (withSign y (asif_m64_atan2_edge (y &&& 0x7fffffff#32) (x &&& 0x7fffffff#32)
          (bit (neg x))))))
      (body fuel (y &&& 0x7fffffff#32) (x &&& 0x7fffffff#32) (bit (neg x))
        (y &&& 0x80000000#32)) := by
  rw [← mag32 y, ← mag32 x, ← special32, ← special32, ← shift31]
  unfold as_if_atan2f_cr body withSign
  dsimp only [BitVec.ult]
  rw [show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  congr 3
  cases asif_m64_atan2_slow fuel (f2d (y &&& 0x7fffffff#32)) (f2d (x &&& 0x7fffffff#32)) (x >>> 31)
    (d2f (dmul (asif_m64_atan2_fast (f2d (y &&& 0x7fffffff#32)) (f2d (x &&& 0x7fffffff#32))
      (x >>> 31)) 0x3feffffffffffff0#64)) <;> rfl

/-! Finite magnitudes. -/

theorem angle_ge {b a : W64} {N M : ℤ} {e f : ℤ} (hb : Bits24 b N e) (ha : Bits24 a M f)
    (l : Bool) : 1/2^301 ≤ angleOf l (real64 b) (real64 a) := by
  have q := arctan_strictMono.monotone (quotient_ge hb ha)
  have s := arctan_ge (x := 1/2^300) (by positivity)
    (by rw [show (300:ℕ) = 3 + 297 from rfl, pow_add, ← div_div]
        exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans (by norm_num))
  have h : (1:ℝ)/2^301 = 1/2^300/2 := by rw [pow_succ, div_div]
  have p : (0:ℝ) < 1/2^300 := by positivity
  have t := arctan_lt_pi_div_two (real64 b/real64 a)
  have low : 1/2^301 ≤ arctan (real64 b/real64 a) := by linarith
  unfold angleOf
  cases l
  · exact low
  · rw [Bool.cond_true]; linarith

theorem threshold : real64 0x3e60000000000000#64 = 1/2^25 := by
  have := constant (c := 0x3e60000000000000#64) (m := 1) (k := 1049) (n := 25)
    (by decide +kernel) rfl
  rwa [Int.cast_one] at this

theorem factor_low : real64 0x3feffffffffffff0#64 = 1 - 1/2^49 := by
  have := constant (c := 0x3feffffffffffff0#64) (m := 2^49 - 1) (k := 1025) (n := 49)
    (by decide +kernel) rfl
  rw [this]; norm_num

theorem factor_high : real64 0x3ff0000000000008#64 = 1 + 1/2^49 := by
  have := constant (c := 0x3ff0000000000008#64) (m := 2^49 + 1) (k := 1025) (n := 49)
    (by decide +kernel) rfl
  rw [this]; norm_num

/-- **The angle of two magnitudes is rounded correctly**, on all three paths. -/
theorem body_spec {b a : W} (b0 : 0 < b.toNat) (b1 : b.toNat < 0x7f800000) (a0 : 0 < a.toNat)
    (a1 : a.toNat < 0x7f800000) (l : Bool) (sign : W) :
    ∃ r : W, Nearest32 (angleOf l (real b) (real a)) r ∧
      (∀ fuel s, body fuel b a (bit l) sign = some s → s = r ||| sign) ∧
      ∃ enough, ∀ fuel, enough ≤ fuel → body fuel b a (bit l) sign = some (r ||| sign) := by
  obtain ⟨eb, N, E, hb⟩ := f2d_bits b0 b1
  obtain ⟨ea, M, F, ha⟩ := f2d_bits a0 a1
  rw [← eb, ← ea]
  unfold body
  generalize f2d b = v at *
  generalize f2d a = u at *
  obtain ⟨fd, err⟩ := fast_spec hb.bits ha.bits l
  obtain ⟨t0, t1⟩ := angleOf_mem hb.bits.pos ha.bits.pos l
  have low := angle_ge hb.bits ha.bits l
  generalize asif_m64_atan2_fast v u (bit l) = d at *
  have err : |real64 d - angleOf l (real64 v) (real64 u)| ≤
      11/2^53*angleOf l (real64 v) (real64 u) := by
    have : (1:ℝ)/2^895 ≤ 1/2^53*(1/2^301) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h : 1/2^53*(1/2^301) ≤ 1/2^53*angleOf l (real64 v) (real64 u) := by gcongr
    calc _ ≤ _ := err
      _ ≤ 10/2^53*angleOf l (real64 v) (real64 u) + 1/2^53*angleOf l (real64 v) (real64 u) := by
        gcongr; exact this.trans h
      _ = _ := by ring
  have near := abs_le.mp err
  have d0 : 0 < real64 d := by
    norm_num at near
    linarith [near.1]
  have R := round32_cases (k := 49) (a := 0x3feffffffffffff0#64) (b := 0x3ff0000000000008#64)
    fd d0 t0 err (by norm_num) (by norm_num) (fin (by decide)) (fin (by decide)) factor_low
    factor_high
  dsimp only at R
  by_cases same : d2f (dmul d 0x3feffffffffffff0#64) = d2f (dmul d 0x3ff0000000000008#64)
  · have t := beq_iff_eq.mpr same
    refine ⟨_, R.1 (congrArg _ same), fun fuel s h => ?_, 0, fun fuel _ => ?_⟩
    · rw [t, Bool.cond_true] at h
      exact (Option.some.inj h).symm
    · rw [t, Bool.cond_true]
  obtain ⟨-, lt, c0, c1⟩ := R.2 fun h => same (BitVec.eq_of_toNat_eq h)
  rw [beq_eq_false_iff_ne.mpr same]
  simp only [Bool.cond_false]
  generalize d2f (dmul d 0x3feffffffffffff0#64) = c at *
  have small := dlt_iff fd (b := 0x3e60000000000000#64) (fin (by decide))
  rw [threshold] at small
  cases tiny : dlt d 0x3e60000000000000#64
  · -- The slow path.
    rw [tiny] at small
    have big : 1/2^25 ≤ real64 d := not_lt.mp fun g => absurd (small.mpr g) (by decide)
    have big : 1/2^26 ≤ angleOf l (real64 v) (real64 u) := by
      norm_num at near big ⊢
      linarith [near.2]
    have c2 : 2^23 ≤ c.toNat := by
      by_contra n
      have h := c1.le.trans (point_le (f := .binary32) (show c.toNat + 1 ≤ 2^23 by omega))
      have v := value_normal (n := Format.binary32.n) (e := 1) (m := 0) Format.binary32.nt
        (by norm_num) (by decide)
      rw [Nat.one_mul, Nat.add_zero] at v
      unfold point at h
      rw [show (2:ℕ)^23 = Format.binary32.n from rfl, v, show Format.binary32.n = 2^23 from rfl,
        show Format.binary32.q = 149 from rfl] at h
      norm_num at h big
      linarith
    have c3 : c.toNat ≤ 0x40490fda := by
      by_contra n
      have h := point_le (f := .binary32) (show 0x40490fdb ≤ c.toNat by omega)
      linarith [cut_pi.2]
    obtain ⟨r, n, only, enough, ends⟩ := slow_spec hb ha l c2 c3 c0.le c1.le
    refine ⟨r, n, fun fuel s h => ?_, enough, fun fuel h => ?_⟩
    · rw [Bool.cond_false, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      rw [only fuel t ht]
    · rw [Bool.cond_false, ends fuel h]
      rfl
  · -- A tiny angle.
    have d1 := small.mp tiny
    have t2 : angleOf l (real64 v) (real64 u) ≤ 1.001/2^25 := by
      norm_num at near d1 ⊢
      linarith [near.1]
    cases l
    · refine ⟨_, tiny_spec hb.bits ha.bits t2, fun fuel s h => ?_, 0, fun fuel _ => rfl⟩
      exact (Option.some.inj h).symm
    · exfalso
      have h1 := arctan_lt_pi_div_two (real64 v/real64 u)
      have h2 := pi_gt_three
      unfold angleOf at t2
      rw [Bool.cond_true] at t2
      norm_num at t2
      linarith

/-! The argument of a complex number. -/

theorem polar {ρ φ s t : ℝ} (hρ : 0 < ρ) (h0 : -π < φ) (h1 : φ ≤ π) (hs : s = ρ*cos φ)
    (ht : t = ρ*sin φ) : Complex.arg ⟨s, t⟩ = φ := by
  have : (⟨s, t⟩ : ℂ) = ρ*(Complex.cos φ + Complex.sin φ*Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hs, ht]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [this]
  exact Complex.arg_mul_cos_add_sin_mul_I hρ ⟨h0, h1⟩

theorem arg_angle {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (l s : Bool) :
    Complex.arg ⟨cond l (-a) a, cond s (-b) b⟩ = cond s (-angleOf l b a) (angleOf l b a) := by
  obtain ⟨t0, t1⟩ := angleOf_mem hb ha l
  have p : 0 < √(1 + (b/a)^2) := by positivity
  have c : a * √(1 + (b/a)^2) * cos (arctan (b/a)) = a := by
    rw [cos_arctan]; field_simp
  have d : a * √(1 + (b/a)^2) * sin (arctan (b/a)) = b := by
    rw [sin_arctan]; field_simp
  have C : cond l (-a) a = a * √(1 + (b/a)^2) * cos (angleOf l b a) := by
    cases l
    · exact c.symm
    · rw [angleOf, Bool.cond_true, Bool.cond_true, cos_pi_sub, mul_neg, c]
  have D : b = a * √(1 + (b/a)^2) * sin (angleOf l b a) := by
    cases l
    · exact d.symm
    · rw [angleOf, Bool.cond_true, sin_pi_sub, d]
  have R : 0 < a * √(1 + (b/a)^2) := by positivity
  cases s
  · exact polar R (by rw [Bool.cond_false]; linarith) t1.le C D
  · exact polar R (by rw [Bool.cond_true]; linarith)
      (by rw [Bool.cond_true]; linarith) (by rw [Bool.cond_true, cos_neg]; exact C)
      (by rw [Bool.cond_true, Bool.cond_true, sin_neg, mul_neg, ← D])

theorem arg_vertical {b : ℝ} (hb : 0 < b) (s : Bool) :
    Complex.arg ⟨0, cond s (-b) b⟩ = cond s (-(π/2)) (π/2) := by
  have := pi_pos
  cases s
  · exact polar hb (by rw [Bool.cond_false]; linarith) (by rw [Bool.cond_false]; linarith)
      (by rw [Bool.cond_false, cos_pi_div_two, mul_zero])
      (by rw [Bool.cond_false, Bool.cond_false, sin_pi_div_two, mul_one])
  · exact polar hb (by rw [Bool.cond_true]; linarith) (by rw [Bool.cond_true]; linarith)
      (by rw [Bool.cond_true, cos_neg, cos_pi_div_two, mul_zero])
      (by rw [Bool.cond_true, Bool.cond_true, sin_neg, sin_pi_div_two, mul_neg, mul_one])

/-! The constants. -/

theorem near_cuts {v : ℝ} {E m : ℕ} (h0 : 1 ≤ E) (h1 : E ≤ 151) (m0 : 0 < m) (hm : m < 2^23)
    (lo : ((2*(m - 1 + 2^23) + 1 : ℕ) : ℝ)/2^(151 - E) < v)
    (hi : v < ((2*(m + 2^23) + 1 : ℕ) : ℝ)/2^(151 - E)) :
    Nearest .binary32 v (E*2^23 + m) := by
  refine nearest_strict (by omega) (?_ : E*2^23 + m ≤ 255*2^23) ?_ ?_
  · omega
  · rw [show E*2^23 + m - 1 = E*2^23 + (m - 1) by omega, cut_normal h0 h1 (by omega)]
    exact lo
  · rw [cut_normal h0 h1 hm]
    exact hi

theorem _root_.AsIfReal.Math64.rounded_pi : Nearest32 π 0x40490fdb#32 := by
  have := pi_gt_d20
  have := pi_lt_d20
  refine near_cuts (E := 128) (m := 0x490fdb) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

theorem _root_.AsIfReal.Math64.rounded_half_pi : Nearest32 (π/2) 0x3fc90fdb#32 := by
  have := pi_gt_d20
  have := pi_lt_d20
  refine near_cuts (E := 127) (m := 0x490fdb) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

theorem _root_.AsIfReal.Math64.rounded_quarter_pi : Nearest32 (π/4) 0x3f490fdb#32 := by
  have := pi_gt_d20
  have := pi_lt_d20
  refine near_cuts (E := 126) (m := 0x490fdb) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

theorem _root_.AsIfReal.Math64.rounded_three_quarters_pi : Nearest32 (3*π/4) 0x4016cbe4#32 := by
  have := pi_gt_d20
  have := pi_lt_d20
  refine near_cuts (E := 128) (m := 0x16cbe4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ <;> norm_num at * <;> linarith

/-! The theorems. -/

theorem edge_eq (b a : W) (l : Bool) : asif_m64_atan2_edge b a (bit l) =
    if b.toNat = 0x7f800000 ∧ a.toNat = 0x7f800000 then cond l 0x4016cbe4#32 0x3f490fdb#32
    else if b.toNat = 0 ∨ a.toNat = 0x7f800000 then cond l 0x40490fdb#32 0#32
    else 0x3fc90fdb#32 := by
  have e (w : W) (n : ℕ) (h : n < 2^32) : (w == BitVec.ofNat 32 n) = decide (w.toNat = n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h]
  unfold asif_m64_atan2_edge
  rw [bit_word, e _ _ (by norm_num), e _ _ (by norm_num), e _ _ (by norm_num), ← Bool.decide_and,
    ← Bool.decide_or]
  simp only [Bool.cond_decide]

theorem special_eq (fuel : ℕ) {y x : W} (hy : y.toNat % 2^31 ≤ 0x7f800000)
    (hx : x.toNat % 2^31 ≤ 0x7f800000) (h : y.toNat % 2^31 = 0 ∨ y.toNat % 2^31 = 0x7f800000 ∨
      x.toNat % 2^31 = 0 ∨ x.toNat % 2^31 = 0x7f800000) :
    as_if_atan2f_cr fuel y x = some (withSign y
      (if y.toNat % 2^31 = 0x7f800000 ∧ x.toNat % 2^31 = 0x7f800000 then
        cond (neg x) 0x4016cbe4#32 0x3f490fdb#32
      else if y.toNat % 2^31 = 0 ∨ x.toNat % 2^31 = 0x7f800000 then cond (neg x) 0x40490fdb#32 0#32
      else 0x3fc90fdb#32)) := by
  rw [function_eq, edge_eq, mag32, mag32, ← Bool.decide_or, ← Bool.decide_or,
    decide_eq_true (by omega), decide_eq_false (by omega), Bool.cond_true, Bool.cond_false]

/-- **A NaN** as one argument gives the quiet NaN `0x7fc00000`. -/
theorem _root_.AsIfReal.Math64.atan2f_nan (fuel : ℕ) {y x : W}
    (h : 0x7f800000 < y.toNat % 2^31 ∨ 0x7f800000 < x.toNat % 2^31) :
    as_if_atan2f_cr fuel y x = some 0x7fc00000#32 := by
  rw [function_eq, ← Bool.decide_or, ← Bool.decide_or, decide_eq_true (by omega),
    decide_eq_true (by omega), Bool.cond_true, Bool.cond_true]

/-- **`y` is a zero, or `x` is infinite and `y` is finite.** The result is a zero for a positive `x`
or `+0`, and the rounded `π` otherwise, with the sign of `y`. -/
theorem _root_.AsIfReal.Math64.atan2f_axis (fuel : ℕ) {y x : W}
    (h : y.toNat % 2^31 = 0 ∧ x.toNat % 2^31 ≤ 0x7f800000 ∨
      y.toNat % 2^31 < 0x7f800000 ∧ x.toNat % 2^31 = 0x7f800000) :
    as_if_atan2f_cr fuel y x = some (withSign y (cond (neg x) 0x40490fdb#32 0#32)) := by
  rw [special_eq fuel (by omega) (by omega) (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

/-- **`x` is a zero and `y` is not, or `y` is infinite and `x` is finite.** The result is the
rounded `π/2` with the sign of `y`. -/
theorem _root_.AsIfReal.Math64.atan2f_vertical (fuel : ℕ) {y x : W}
    (h : 0 < y.toNat % 2^31 ∧ y.toNat % 2^31 ≤ 0x7f800000 ∧ x.toNat % 2^31 = 0 ∨
      y.toNat % 2^31 = 0x7f800000 ∧ x.toNat % 2^31 < 0x7f800000) :
    as_if_atan2f_cr fuel y x = some (withSign y 0x3fc90fdb#32) := by
  rw [special_eq fuel (by omega) (by omega) (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- **Two infinities** give the rounded `π/4` for `x > 0` and `3π/4` for `x < 0`, with the sign of
`y`. -/
theorem _root_.AsIfReal.Math64.atan2f_diagonal (fuel : ℕ) {y x : W}
    (hy : y.toNat % 2^31 = 0x7f800000) (hx : x.toNat % 2^31 = 0x7f800000) :
    as_if_atan2f_cr fuel y x = some (withSign y (cond (neg x) 0x4016cbe4#32 0x3f490fdb#32)) := by
  rw [special_eq fuel (by omega) (by omega) (by omega), ite_eq_left ⟨hy, hx⟩]

/-- **`atan2f` is correctly rounded** for all finite `x` and `y` with `y ≠ 0`, also when the result
is subnormal or underflows. There is one word `r`, the rounded angle of the point `(x, y)`: the
function gives `r` for every fuel from some number on, and nothing else for less. -/
theorem _root_.AsIfReal.Math64.atan2f_correct {y x : W} (hy : EFT.Lane.finite y)
    (hx : EFT.Lane.finite x) (ne : real y ≠ 0) :
    ∃ r : W, Rounds32 (Complex.arg ⟨real x, real y⟩) r ∧
      (∀ fuel s, as_if_atan2f_cr fuel y x = some s → s = r) ∧
      ∃ enough, ∀ fuel, enough ≤ fuel → as_if_atan2f_cr fuel y x = some r := by
  have hy : y.toNat % 2^31 < 0x7f800000 := hy
  have hx : x.toNat % 2^31 < 0x7f800000 := hx
  have y0 : 0 < y.toNat % 2^31 := by
    refine Nat.pos_of_ne_zero fun h => ne ?_
    rw [real_sign, real_zero ((mag32 y).trans h), neg_zero, Bool.cond_self]
  have yp := real_positive (by rwa [mag32]) (by rwa [mag32]) (b := y &&& 0x7fffffff#32)
  rw [real_sign y]
  rcases Nat.eq_zero_or_pos (x.toNat % 2^31) with x0 | x0
  · have e (fuel) := atan2f_vertical fuel (y := y) (x := x) (.inl ⟨y0, hy.le, x0⟩)
    refine ⟨_, ?_, fun fuel s h => ?_, 0, fun fuel _ => e fuel⟩
    · rw [real_sign x, real_zero ((mag32 x).trans x0), neg_zero, Bool.cond_self, arg_vertical yp]
      exact rounds_signed y (by positivity) rounded_half_pi
    · rw [e] at h
      exact (Option.some.inj h).symm
  · have xp := real_positive (by rwa [mag32]) (by rwa [mag32]) (b := x &&& 0x7fffffff#32)
    have e (fuel) : as_if_atan2f_cr fuel y x = body fuel (y &&& 0x7fffffff#32)
        (x &&& 0x7fffffff#32) (bit (neg x)) (y &&& 0x80000000#32) := by
      rw [function_eq, ← Bool.decide_or, decide_eq_false (by omega), Bool.cond_false]
    obtain ⟨r, n, only, ends⟩ := body_spec (b := y &&& 0x7fffffff#32) (a := x &&& 0x7fffffff#32)
      (by rwa [mag32]) (by rwa [mag32]) (by rwa [mag32]) (by rwa [mag32]) (neg x)
      (y &&& 0x80000000#32)
    simp only [e]
    refine ⟨withSign y r, ?_, only, ends⟩
    rw [real_sign x, arg_angle yp xp]
    exact rounds_signed y (angleOf_mem yp xp _).1 n

/-- The angle for `y = 0` and `x ≠ 0`, whose rounding `atan2f_axis` gives for `y = +0`. For
`y = -0` and `x < 0` the result is the rounded `-π`, the limit from below. -/
theorem _root_.AsIfReal.Math64.atan2f_zero_arg {y x : W} (h : y.toNat % 2^31 = 0)
    (hx : x.toNat % 2^31 < 0x7f800000) (x0 : 0 < x.toNat % 2^31) :
    Complex.arg ⟨real x, real y⟩ = cond (neg x) π 0 := by
  have xp := real_positive (by rwa [mag32]) (by rwa [mag32]) (b := x &&& 0x7fffffff#32)
  have p := pi_pos
  rw [real_sign y, real_zero ((mag32 y).trans h), neg_zero, Bool.cond_self, real_sign x]
  cases neg x
  · exact polar xp (by rw [Bool.cond_false]; linarith) p.le
      (by rw [Bool.cond_false, Bool.cond_false, cos_zero, mul_one])
      (by rw [Bool.cond_false, sin_zero, mul_zero])
  · exact polar xp (by rw [Bool.cond_true]; linarith) le_rfl
      (by rw [Bool.cond_true, Bool.cond_true, cos_pi, mul_neg, mul_one])
      (by rw [Bool.cond_true, sin_pi, mul_zero])

/-- **The five theorems cover every pair of words.** -/
theorem _root_.AsIfReal.Math64.atan2f_pairs (y x : W) :
    (0x7f800000 < y.toNat % 2^31 ∨ 0x7f800000 < x.toNat % 2^31) ∨
    (y.toNat % 2^31 = 0 ∧ x.toNat % 2^31 ≤ 0x7f800000 ∨
      y.toNat % 2^31 < 0x7f800000 ∧ x.toNat % 2^31 = 0x7f800000) ∨
    (0 < y.toNat % 2^31 ∧ y.toNat % 2^31 ≤ 0x7f800000 ∧ x.toNat % 2^31 = 0 ∨
      y.toNat % 2^31 = 0x7f800000 ∧ x.toNat % 2^31 < 0x7f800000) ∨
    (y.toNat % 2^31 = 0x7f800000 ∧ x.toNat % 2^31 = 0x7f800000) ∨
    (EFT.Lane.finite y ∧ EFT.Lane.finite x ∧ real y ≠ 0) := by
  by_cases h : 0 < y.toNat % 2^31 ∧ y.toNat % 2^31 < 0x7f800000 ∧ x.toNat % 2^31 < 0x7f800000
  · refine .inr (.inr (.inr (.inr ⟨h.2.1, h.2.2, ?_⟩)))
    have yp := real_positive (by rw [mag32]; exact h.1) (by rw [mag32]; exact h.2.1)
      (b := y &&& 0x7fffffff#32)
    rw [real_sign]
    cases neg y
    · exact yp.ne'
    · exact (neg_neg_of_pos yp).ne
  · omega

end AsIfReal.Math64.Atan2
