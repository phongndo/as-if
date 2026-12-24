import AsIf.Math64.Source.Acosh
import AsIfReal.Math64.ArcCore
import AsIfReal.Math64.LogDd

/-!
**`as_if_acosh_cr` rounds correctly** for every binary64 word: `acosh_correct` for the finite
numbers above 1, and `acosh_special` for all others.
-/

namespace AsIfReal.Math64.Acosh
open AsIf AsIf.Math64 AsIf.Float64 Real LogCore SineSign DdRound ArcCore

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! ## Bounds of the function -/

/-- The number whose logarithm is `arcosh`. -/
theorem sum_bounds {X : ℝ} (X0 : 1 < X) :
    X ≤ X + √(X^2 - 1) ∧ X + √(X^2 - 1) ≤ 2*X ∧ 2*X - 1/X ≤ X + √(X^2 - 1) := by
  have a := sqrt_nonneg (X^2 - 1)
  have b : √(X^2 - 1) ≤ X := by
    rw [sqrt_le_left (by linarith)]; linarith
  have c : X - 1/X ≤ √(X^2 - 1) := by
    have p : 0 < X := by linarith
    refine le_sqrt_of_sq_le ?_
    have : (X - 1/X)^2 = X^2 - 2 + (1/X)^2 := by field_simp; ring
    have i : 1/X ≤ 1 := by rw [div_le_one p]; exact X0.le
    have : (1/X)^2 ≤ 1 := pow_le_one₀ (by positivity) i
    linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem low_bound {X z : ℝ} (z0 : 0 ≤ z) (h : 1 + z ≤ X + √(X^2 - 1)) :
    z/(1+z) ≤ arcosh X := by
  have p : 0 < 1 + z := by linarith
  have a := one_sub_inv_le_log_of_pos p
  rw [show 1 - (1+z)⁻¹ = z/(1+z) by field_simp; ring] at a
  exact a.trans (log_le_log p h)

/-- For large numbers the root is close to the number. -/
theorem large_bounds {X : ℝ} (X1 : 2^40 ≤ X) :
    0 ≤ log (2*X) - arcosh X ∧ log (2*X) - arcosh X ≤ 1/2^80 := by
  have X0 : 1 < X := lt_of_lt_of_le (by norm_num) X1
  obtain ⟨a, b, c⟩ := sum_bounds X0
  have p : 0 < 2*X := by linarith
  have S : 0 < X + √(X^2 - 1) := by linarith
  refine ⟨sub_nonneg.mpr (log_le_log S b), ?_⟩
  unfold arcosh
  rw [← log_div p.ne' S.ne']
  refine (log_le_sub_one_of_pos (div_pos p S)).trans ?_
  rw [div_sub_one S.ne', div_le_iff₀ S]
  have d : 1/X ≤ 1/2^40 := one_div_le_one_div_of_le (by norm_num) X1
  norm_num at *
  linarith

/-! ## The approximation -/

variable {u : W64}

/-- `x - 1` is a word for `1 < x < 2^40`. -/
theorem difference (fu : finite u) (lo : 1 < real64 u) (hi : real64 u ≤ 2^40) :
    finite (dsub u 0x3ff0000000000000#64) ∧
      real64 (dsub u 0x3ff0000000000000#64) = real64 u - 1 := by
  have fone : finite 0x3ff0000000000000#64 := by unfold finite; decide +kernel
  have r := dsub_rounded fu fone
  rw [LogRound.real64_one] at r
  obtain ⟨m, e, h, m1, e1, -, m2⟩ := mantissa fu
  have two : (2:ℝ) ≠ 0 := by norm_num
  have p : (0:ℝ) < 2^e := by positivity
  have e0 : e ≤ 0 := by
    rcases m2 with m2 | m2
    · omega
    · by_contra n
      have a : (2:ℝ)^52 ≤ |(m:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast m2
      have b : (1:ℝ) ≤ 2^e := one_le_zpow₀ (by norm_num) (by omega)
      have := mul_le_mul a b (by norm_num) (abs_nonneg _)
      rw [← abs_of_pos p, ← abs_mul, ← h, abs_of_pos (by linarith)] at this
      norm_num at this hi
      linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e = -(k:ℤ) := ⟨(-e).toNat, by omega⟩
  have unit : (2:ℝ)^k * 2^e = 1 := by
    rw [hk, ← zpow_natCast, ← zpow_add₀ two, add_neg_cancel, zpow_zero]
  have low : (2:ℤ)^k < m := by
    have : (2:ℝ)^k * 2^e < m * 2^e := by rw [unit, ← h]; exact lo
    exact_mod_cast lt_of_mul_lt_mul_right this p.le
  have k0 : (0:ℤ) < 2^k := by positivity
  have m0 := abs_lt.mp m1
  refine r.exact_of (m := m - 2^k) (e := e) ?_ (abs_le.mpr ⟨by omega, by omega⟩) e1 ?_
  · push_cast
    rw [sub_mul, unit, ← h]
  · rw [abs_of_pos (by linarith)]
    exact le_trans (by linarith : _ ≤ (2:ℝ)^40) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `asif_m64_acosh_core` for `1 < x < 2^40`. -/
theorem core_spec (fu : finite u) (lo : 1 + 1/2^53 ≤ real64 u) (hi : real64 u ≤ 2^40) :
    Approx (1/2^53) (17/16/2^65) (asif_m64_acosh_core u) (arcosh (real64 u)) ∧
      |realDD (asif_m64_acosh_core u) - arcosh (real64 u)| ≤ 17/16/2^72 := by
  obtain ⟨X, hX⟩ : ∃ X, X = real64 u := ⟨_, rfl⟩
  have wide (n : ℕ) (hn : 100 ≤ n) : (2:ℝ)^100 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  have narrow (n : ℕ) (hn : 100 ≤ n) : (1:ℝ)/2^n ≤ 1/2^100 :=
    one_div_le_one_div_of_le (by positivity) (wide n hn)
  have fone : finite 0x3ff0000000000000#64 := by unfold finite; decide +kernel
  have one := LogRound.real64_one
  rw [← hX] at lo hi ⊢
  have X1 : 1 < X := lt_of_lt_of_le (by norm_num) lo
  have X0 : 0 < X := by linarith
  obtain ⟨fd, ed⟩ := difference fu (by rw [← hX]; exact X1) (by rw [← hX]; exact hi)
  rw [← hX] at ed
  have in100 {v : ℝ} (v0 : 0 ≤ v) (h : v ≤ 2^100) {n : ℕ} (hn : 100 ≤ n) : |v| ≤ 2^n := by
    rw [abs_of_nonneg v0]; exact h.trans (wide _ hn)
  have mid {v : ℝ} (h1 : 1/2^100 ≤ v) (h : v ≤ 2^100) : Mid v := by
    unfold Mid
    rw [abs_of_pos (lt_of_lt_of_le (by positivity) h1)]
    exact ⟨(narrow _ (by norm_num)).trans h1, h.trans (wide _ (by norm_num))⟩
  have ru : |real64 u| ≤ 2^1020 := by
    rw [← hX]; exact in100 X0.le (hi.trans (by norm_num)) (by norm_num)
  have r1 : |real64 0x3ff0000000000000#64| ≤ 2^1020 := by
    rw [one]; exact in100 (by norm_num) (by norm_num) (by norm_num)
  have sum : Approx (1/2^53) 0 (asif_m64_two_sum u 0x3ff0000000000000#64) (X + 1) := by
    have s := Approx.of_low (two_sum_low fu fone ru r1)
    rwa [(two_sum fu fone ru r1).2.2.1, one, ← hX] at s
  have p := sum.mul_d fd (μ := 1/2^51) (E := 3/2^106)
    (mid (by norm_num; linarith) (by norm_num at hi ⊢; linarith))
    (by rw [ed]; exact mid (by norm_num at lo ⊢; linarith) (by norm_num at hi ⊢; linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [ed, show (X + 1)*(X - 1) = X^2 - 1 by ring] at p
  have q1 : 1/2^52 ≤ X^2 - 1 := by
    have : 0 ≤ (X-1)^2 := sq_nonneg _
    norm_num at lo ⊢
    linarith
  have q2 : X^2 - 1 ≤ 2^80 := by
    have : X^2 ≤ (2^40)^2 := by gcongr
    norm_num at this ⊢
    linarith
  have r := p.sqrt (μ := 1/2^51) (E := 22/2^106) (lt_of_lt_of_le (by norm_num) q1)
    (mid (le_trans (by norm_num) q1) (q2.trans (by norm_num))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have word : Approx (1/2^51) (22/2^106) ⟨u, 0x0000000000000000#64⟩ X := by
    rw [hX]; exact (Approx.word fu).mono (by norm_num) (by norm_num)
  obtain ⟨S1, S2, -⟩ := sum_bounds X1
  have R0 := sqrt_nonneg (X^2 - 1)
  have R1 : 1/2^26 ≤ √(X^2 - 1) := le_sqrt_of_sq_le (le_trans (by norm_num) q1)
  have s := word.add r (C := 1) (μ := 1/2^50) (E := 1/2^101)
    (in100 X0.le (hi.trans (by norm_num)) (by norm_num))
    (in100 R0 (by norm_num at hi ⊢; linarith) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (far_same_sign (mul_nonneg X0.le R0)) (by norm_num) (by norm_num)
  have far : 1/2^28 ≤ arcosh X :=
    le_trans (by norm_num) (low_bound (z := 1/2^26) (by norm_num) (by linarith))
  exact log_dd_spec s le_rfl (by norm_num)
    ((narrow _ (by norm_num)).trans (le_trans (by norm_num) (X1.le.trans S1)))
    (le_trans (by norm_num at hi ⊢; linarith : X + √(X^2 - 1) ≤ 2^100) (wide _ (by norm_num)))
    (by
      change _ ≤ |arcosh X|
      rw [abs_of_pos (lt_of_lt_of_le (by norm_num) far)]; exact far)

/-- The number after 1. -/
theorem above_one (u1 : u.toNat < 0x7ff0000000000000) (h : 1 < real64 u) :
    1 + 1/2^53 ≤ real64 u := by
  have one := LogRound.real64_one
  rw [real64_pos (by decide)] at one
  rw [real64_pos (by omega)] at h ⊢
  rw [← one] at h
  have l := point_le (f := .binary64) (Nat.succ_le_of_lt (by
    by_contra n
    exact absurd (point_le (f := .binary64) (not_lt.mp n)) (not_le.mpr h) :
      (0x3ff0000000000000#64).toNat < u.toNat))
  have g := half_gap (f := .binary64) (2*(0x3ff0000000000000#64).toNat)
  rw [half_even, half_odd, show 4*Format.binary64.n = 2^54 from rfl, Nat.cast_pow,
    Nat.cast_ofNat, cut_eq, one] at g
  rw [Nat.succ_eq_add_one] at l
  generalize point .binary64 ((0x3ff0000000000000#64).toNat + 1) = P at *
  norm_num at g ⊢
  linarith

theorem nine_eighths : real64 0x3ff2000000000000#64 = 9/8 := by
  have c := Near.const (w := 0x3ff2000000000000#64) (9/8) 0 (by decide +kernel) rfl rfl
  have := abs_nonpos_iff.mp (c.2.trans (le_of_eq (by norm_num)))
  rw [sub_eq_zero.mp this]; norm_num

/-- The approximation of the program, and the size of the result. -/
theorem approx (u1 : u.toNat < 0x7ff0000000000000) (lo : 1 < real64 u) :
    Right (arcosh (real64 u)) (asif_m64_dd_near
      (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_acosh_core u) (asif_m64_ln_twice u))
      (cond (BitVec.ult u 0x3ff2000000000000#64) 64#32 70#32)) ∧ arcosh (real64 u) ≤ 1000 := by
  have X0 : 0 < real64 u := by linarith
  have fu : finite u := by show u.toNat % 2^63 < 0x7ff0000000000000; omega
  have next := above_one u1 lo
  obtain ⟨S1, S2, -⟩ := sum_bounds lo
  have t1 := test_power (w := 0x4270000000000000#64) (b := 1063) rfl (by norm_num) (by norm_num)
    (v := u) (by omega)
  have t2 := test_word (w := 0x3ff2000000000000#64) (v := u) (by omega) (by decide)
  rw [show (2:ℝ)^(((1063:ℕ):ℤ) - 1023) = 2^40 by norm_num] at t1
  rw [nine_eighths] at t2
  have V1 : 1/2^27 ≤ arcosh (real64 u) := by
    refine le_trans (by norm_num) (low_bound (z := 1/2^26) (by norm_num) ?_)
    have : 1/2^26 ≤ √(real64 u^2 - 1) := by
      refine le_sqrt_of_sq_le ?_
      have : 0 ≤ (real64 u-1)^2 := sq_nonneg _
      norm_num at next ⊢
      linarith
    linarith
  have V0 : 0 < arcosh (real64 u) := lt_of_lt_of_le (by norm_num) V1
  have V2 : BitVec.ult u 0x3ff2000000000000#64 = false → 1/3 ≤ arcosh (real64 u) := by
    intro h
    rw [h] at t2
    have := not_lt.mp (mt t2.mpr (by decide))
    refine le_trans (by norm_num) (low_bound (z := 1/2) (by norm_num) ?_)
    have : 1/2 ≤ √(real64 u^2 - 1) := by
      refine le_sqrt_of_sq_le ?_
      have : (9/8:ℝ)^2 ≤ real64 u^2 := by gcongr
      norm_num at this ⊢
      linarith
    linarith
  have tiny : (1:ℝ)/2^899 ≤ 1/2^27 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨l1, l2⟩ := log_two_bounds
  have pow (n : ℕ) : log (2^n) = n * log 2 := Real.log_pow 2 n
  have V3 : arcosh (real64 u) ≤ 1000 := by
    have a := log_le_log (by linarith) S2
    have := log_le_log X0 (finite_top u1)
    rw [log_mul (by norm_num) X0.ne'] at a
    rw [pow] at this
    push_cast at this
    unfold arcosh
    linarith
  cases c : BitVec.ult u 0x4270000000000000#64
  · rw [c] at t1
    have big := not_lt.mp (mt t1.mpr (by decide))
    obtain ⟨a1, a2⟩ := large_bounds big
    have s := ln_twice_spec u1 big
    have L2 : 1 ≤ log (2*real64 u) := by
      have := log_le_log (by norm_num) big
      rw [log_mul (by norm_num) X0.ne']
      rw [pow] at this
      push_cast at this
      linarith
    have near := s.near
    rw [abs_of_pos (by linarith : 0 < log (2*real64 u))] at near
    have total : |realDD (asif_m64_ln_twice u) - arcosh (real64 u)| ≤
        9/10/2^70 * arcosh (real64 u) := by
      rw [abs_le] at near ⊢
      norm_num at near a2 ⊢
      constructor <;> linarith
    exact ⟨guess (s.low.mono (by norm_num)) (total.trans (by gcongr <;> norm_num)) (fun _ => total)
      (tiny.trans V1) V3, V3⟩
  · rw [c] at t1
    obtain ⟨s, a⟩ := core_spec fu next (t1.mp rfl).le
    have near := s.near
    rw [abs_of_pos V0] at near
    refine ⟨guess (s.low.mono (by norm_num)) (near.trans (by gcongr ?_ * _; norm_num))
      (fun h => a.trans ?_) (tiny.trans V1) V3, V3⟩
    have := V2 h
    norm_num
    linarith

/-! ## The program -/

theorem kind_three (lo : 1 < real64 u) {t : ℝ} (ht : 0 < t) :
    real64 u < hyper 3#32 t ↔ arcosh (real64 u) < t := by
  rw [hyper_cosh, ← arcosh_lt_arcosh (by linarith) (cosh_pos t), arcosh_cosh ht.le]

variable {x : W64}

theorem test_large (x : W64) :
    BitVec.ule 0x3fffffffffffffff#64 (x - 0x3ff0000000000001#64) = false ↔
      0x3ff0000000000000 < x.toNat ∧ x.toNat < 0x7ff0000000000000 := by
  have l := x.isLt
  rw [Bool.eq_false_iff, Ne, BitVec.ule_iff_toNat_le, BitVec.toNat_sub,
    show (0x3fffffffffffffff#64).toNat = 0x3fffffffffffffff from rfl,
    show (0x3ff0000000000001#64).toNat = 0x3ff0000000000001 from rfl]
  omega

/-- The numbers of the program are the finite ones above 1. -/
theorem large_iff (x : W64) : (finite x ∧ 1 < real64 x) ↔
    0x3ff0000000000000 < x.toNat ∧ x.toNat < 0x7ff0000000000000 := by
  constructor
  · rintro ⟨fx, h⟩
    obtain ⟨-, hi⟩ := LogRound.positive fx (by linarith)
    refine ⟨?_, hi⟩
    by_contra n
    have := point_le (f := .binary64) (not_lt.mp n)
    rw [← real64_pos (by omega)] at this
    have one := LogRound.real64_one
    rw [real64_pos (by decide), show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
      at one
    linarith
  · rintro ⟨lo, hi⟩
    refine ⟨by show x.toNat % 2^63 < 0x7ff0000000000000; omega, ?_⟩
    rw [← LogRound.real64_one, real64_pos (by decide), real64_pos (by omega)]
    exact point_lt lo

theorem program_large (fuel : ℕ) (h : finite x ∧ 1 < real64 x) {r : Sguess}
    (hr : asif_m64_dd_near (cond (BitVec.ult x 0x4270000000000000#64) (asif_m64_acosh_core x)
      (asif_m64_ln_twice x)) (cond (BitVec.ult x 0x3ff2000000000000#64) 64#32 70#32) = r) :
    as_if_acosh_cr fuel x = cond (r.sure != 0#32) (some r.c)
      (match asif_m64_arc_near fuel 3#32 x r.c with
        | none => none
        | some c => some c) := by
  unfold as_if_acosh_cr
  dsimp only
  rw [(test_large x).mpr ((large_iff x).mp h), Bool.cond_false, hr]
  rfl

/-- **`as_if_acosh_cr` returns the rounding of `arcosh x`** for every finite `x` above 1, for every
large enough number of steps. -/
theorem _root_.AsIfReal.Math64.acosh_correct (fx : finite x) (lo : 1 < real64 x) :
    ∃ n y, Rounds64 (arcosh (real64 x)) y ∧ ∀ fuel ≥ n, as_if_acosh_cr fuel x = some y := by
  obtain ⟨x0, hi⟩ := (large_iff x).mp ⟨fx, lo⟩
  obtain ⟨right, V1⟩ := approx hi lo
  obtain ⟨n, y, near, run⟩ := finish (kind := 3#32) (fun c => c) (by omega) hi right V1
    (by rw [hyper_cosh, cosh_arcosh lo.le]) (fun t ht => kind_three lo ht)
  exact ⟨n, y, .inl ⟨arcosh_pos lo, near⟩,
    fun fuel hf => (program_large fuel ⟨fx, lo⟩ rfl).trans (run fuel hf)⟩

/-- 1 gives `+0` and `+∞` gives itself. All others, the numbers below 1, `-∞` and the NaNs, give the
NaN of the model. -/
theorem _root_.AsIfReal.Math64.acosh_special (fuel : ℕ) (h : ¬ (finite x ∧ 1 < real64 x)) :
    as_if_acosh_cr fuel x = some (if x = 0x3ff0000000000000#64 then 0x0000000000000000#64
      else if x = 0x7ff0000000000000#64 then 0x7ff0000000000000#64
      else 0x7ff8000000000000#64) := by
  have t : BitVec.ule 0x3fffffffffffffff#64 (x - 0x3ff0000000000001#64) = true := by
    cases c : BitVec.ule 0x3fffffffffffffff#64 (x - 0x3ff0000000000001#64)
    · exact absurd ((large_iff x).mpr ((test_large x).mp c)) h
    · rfl
  unfold as_if_acosh_cr asif_m64_acosh_special
  dsimp only
  rw [t, Bool.cond_true]
  congr 1
  split_ifs with a b
  · rw [a]; rfl
  · rw [b]; rfl
  · rw [beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b]; rfl

end AsIfReal.Math64.Acosh
