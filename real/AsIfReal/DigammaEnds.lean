import AsIfReal.DigammaWord

/-! The poles, the zeros, the infinities, NaN, and the inputs so close to 0 that the result is infinite. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Digamma Real AsIfReal.Softsign AsIfReal.Stirling

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : W} {v : ℝ}

/-- From `2^128 - 1` on a value rounds to infinity. -/
theorem nearest_infinity {y : W} (hy : y.toNat = 0x7f800000) (h : 2^128 - 1 ≤ v) : Nearest v y := by
  refine ⟨hy.le, fun i hi => ⟨fun _ => .inl ?_, fun _ => by omega⟩⟩
  have m : mid i ≤ mid 0x7f7fffff := mid_mono (by omega)
  rw [show mid 0x7f7fffff = 2^278 - 2^253 by decide +kernel] at m
  have m : (mid i : ℝ) ≤ 2^278 - 2^253 := by
    have := (Nat.cast_le (α := ℝ)).mpr m
    rwa [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by decide)), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  unfold cut
  rw [div_lt_iff₀ (by positivity)]
  have : (2^128 - 1)*(2:ℝ)^150 ≤ v*2^150 := mul_le_mul_of_nonneg_right h (by positivity)
  exact (m.trans_lt (by norm_num)).trans_le this

theorem tiny_bound (h : x.toNat % 2^31 ≤ 0x200000) : |real x| ≤ 1/2^128 := by
  unfold real
  rw [abs_div, abs_int, (val_code x).1, value_low (by omega), abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((x.toNat % 2^31 : ℕ):ℝ) ≤ 0x200000 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)

/-- **Up to `2^-128` in magnitude the result is infinite.** -/
theorem infinite_right (x0 : real x ≠ 0) (h : x.toNat % 2^31 ≤ 0x200000) : Rounds (digamma (real x)) (as_if_digammaf_cr x) := by
  have b := tiny_bound h
  have p : 0 < |real x| := abs_pos.mpr x0
  obtain ⟨g0, g1⟩ := near_gamma (b.trans (by norm_num))
  have np : ∀ n : ℕ, real x ≠ -n := by
    intro n e
    rcases Nat.eq_zero_or_pos n with rfl | c
    · exact x0 (by rw [e]; simp)
    · have : (1:ℝ) ≤ n := by exact_mod_cast c
      rw [e, abs_neg, abs_of_nonneg (by linarith)] at b; norm_num at b; linarith
  rw [add_comm, digamma_add_one np] at g0 g1
  have big : 2^128 ≤ 1/|real x| := by rw [le_div_iff₀ p]; rw [le_div_iff₀ (by positivity)] at b; linarith
  have sg := (val_code x).2
  have T : (0:ℝ) < 2^149 := by positivity
  rw [of_tiny h]
  by_cases s : 2^31 ≤ x.toNat
  · have : real x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast sg.2 s) T.le
    rw [abs_of_nonpos this, one_div_neg_eq_neg_one_div] at big
    rw [decide_eq_true s, Bool.cond_true]
    have k : 2^128 - 1 ≤ digamma (real x) := by linarith
    exact .inl ⟨lt_of_lt_of_le (by norm_num) k, nearest_infinity rfl k⟩
  · have : 0 ≤ real x := div_nonneg (by exact_mod_cast sg.1 (by omega)) T.le
    rw [abs_of_nonneg this] at big
    rw [decide_eq_false s, Bool.cond_false]
    have k : 2^128 - 1 ≤ -digamma (real x) := by linarith
    exact .inr ⟨by have : (0:ℝ) < 2^128 - 1 := by norm_num
                   linarith, by decide, nearest_infinity (by decide) k⟩

/-- The definition gives 0 at a pole. -/
theorem digamma_pole (n : ℕ) : digamma (-n) = 0 := by
  unfold digamma logDeriv; rw [Pi.div_apply, Real.Gamma_neg_nat_eq_zero, div_zero]

/-- **A negative integer is a pole**: the result is NaN. -/
theorem pole_right {n : ℕ} (fx : finite x) (n0 : 0 < n) (h : real x = -n) : as_if_digammaf_cr x = 0x7fc00000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  have v : val x = -(n*2^149) := by
    unfold real at h
    rw [div_eq_iff T.ne'] at h
    refine Int.cast_injective (α := ℝ) ?_
    rw [h, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, neg_mul]
  have sg : 2^31 ≤ x.toNat := by
    by_contra c
    have := (val_code x).2.1 (by omega)
    omega
  have fx' := fx
  unfold finite at fx'
  rw [F_sign, F_inf] at fx'
  have low : 127*2^23 ≤ x.toNat % 2^31 := by
    by_contra c
    have a : value F.n (x.toNat % 2^31) ≤ value F.n (127*2^23-1) := value_le.mpr (by omega)
    rw [← (val_code x).1, v, show value F.n (127*2^23-1) = (2^24-1)*2^125 by decide +kernel] at a
    omega
  by_cases big : 0x4b000000 ≤ x.toNat % 2^31
  · exact of_left sg big (by omega)
  have soft : x ∉ hardWords := fun m => by
    have := hard_right m
    rw [h, digamma_pole] at this
    rcases this with ⟨a, -⟩ | ⟨a, -⟩ <;> exact lt_irrefl _ a
  rw [next_eq ⟨by omega, by omega, fun _ => by omega⟩ soft]
  have small : (val x).natAbs ≤ 2^173 := by
    rw [(val_code x).1]
    exact (value_le.mpr (by omega : x.toNat % 2^31 ≤ 0x4b000000)).trans (by decide +kernel)
  obtain ⟨m, f, e, -, b1, b2⟩ := AsIf.Sincos.rint_large fx small
  have e : val (rintf x) = val x := by omega
  obtain ⟨g, d⟩ := fsub_exact fx f (by rw [e, Int.sub_self]; exact ⟨0, by decide, by decide +kernel⟩)
  unfold next AsIf.Digamma.mag
  rw [BitVec.ult, mag_eq, decide_eq_false (by simp; omega), Bool.cond_false, sign_test, decide_eq_true sg, Bool.not_true, Bool.cond_false,
    LogTools.feq_zero g, d, e, Int.sub_self, decide_eq_true rfl, Bool.cond_true]

end AsIfReal.Digamma

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane Stirling

/-- **The other inputs.** NaN gives NaN. The zeros and the infinities give the limits, and `-infinity` and the poles give NaN. -/
theorem digammaf_special {x : W} :
    (0x7f800000 < x.toNat % 2^31 → as_if_digammaf_cr x = 0x7fc00000#32) ∧
    (x = 0#32 → as_if_digammaf_cr x = 0xff800000#32) ∧ (x = 0x80000000#32 → as_if_digammaf_cr x = 0x7f800000#32) ∧
    (x = 0x7f800000#32 → as_if_digammaf_cr x = 0x7f800000#32) ∧ (x = 0xff800000#32 → as_if_digammaf_cr x = 0x7fc00000#32) ∧
    (finite x → ∀ n : ℕ, 0 < n → real x = -n → as_if_digammaf_cr x = 0x7fc00000#32) := by
  refine ⟨fun h => ?_, ?_, ?_, ?_, ?_, fun f n n0 h => Digamma.pole_right f n0 h⟩
  · have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    rw [AsIf.Digamma.of_nan h]
    change EFT.Lane.add x x = _
    unfold EFT.Lane.add
    rw [nan]
    rfl
  · rintro rfl; exact AsIf.Digamma.of_tiny (by decide)
  · rintro rfl; exact AsIf.Digamma.of_tiny (by decide)
  · rintro rfl; exact AsIf.Digamma.of_infinity.1
  · rintro rfl; exact AsIf.Digamma.of_infinity.2

end AsIfReal
