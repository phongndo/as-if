import AsIf.Machine.Glue
import AsIf.Machine.Convert

/-!
The conversion of AArch64 rounds toward zero first and then converts, so a goal has `dtrunc x` below
`Un.d2iA w`. The conversion truncates itself, and `d2iA_dtrunc` drops the first step, for every word
`x`, also for an infinity or a NaN.
-/

namespace AsIf.Machine

open AsIf.Math64 Grid Range

set_option exponentiation.threshold 4000

variable {x : W64}

namespace Range

/-- A number from `2^53` on is an integer. -/
theorem mag_whole {i : Nat} (h : 0x4340000000000000 ≤ i) : ∃ q, mag i = q * 2^1074 := by
  have n : Nat.beq (i / 2^52) 0 = false := Bool.eq_false_iff.mpr fun h' => by
    have := Nat.eq_of_beq_eq_true h'
    omega
  refine ⟨(2^52 + i % 2^52) * 2^(i / 2^52 - 1 - 1074), ?_⟩
  unfold mag
  rw [n, Bool.cond_false, Nat.mul_assoc, ← Nat.pow_add]
  congr 2
  omega

/-- The truncated value of a finite number is a number. -/
theorem trunc_code (h : Float64.finite x) : ∃ k : Int, -top < k ∧ k < top ∧
    num k = (Float64.val x).tdiv (2^1074) * 2^1074 := by
  obtain ⟨k0, k1⟩ := finite_iff.mp h
  have P : (0 : Int) < 2^1074 := two1074
  have pc : ((2^1074 : Nat) : Int) = 2^1074 := by rw [Int.natCast_pow]; rfl
  by_cases c : (key x).natAbs < 0x4340000000000000
  · apply whole_code
    have n0 := dtrunc_mono (Range.num (-0x4340000000000000)) (Float64.val x)
      (by rw [val_key, num_le]; omega)
    have n1 := dtrunc_mono (Float64.val x) (Range.num 0x4340000000000000)
      (by rw [val_key, num_le]; omega)
    rw [show (Range.num (-0x4340000000000000)).tdiv (2^1074) = -2^53 by decide +kernel] at n0
    rw [show (Range.num 0x4340000000000000).tdiv (2^1074) = 2^53 by decide +kernel] at n1
    omega
  · refine ⟨key x, k0, k1, ?_⟩
    obtain ⟨q, hq⟩ := mag_whole (i := (key x).natAbs) (by omega)
    have : ∃ z : Int, num (key x) = z * 2^1074 := by
      rw [num_eq]
      split
      · exact ⟨-q, by rw [hq, Int.natCast_mul, pc, Int.neg_mul]⟩
      · exact ⟨q, by rw [hq, Int.natCast_mul, pc]⟩
    obtain ⟨z, hz⟩ := this
    rw [val_key, hz, Int.mul_tdiv_cancel _ (Int.ne_of_gt P)]

theorem dtrunc_whole (h : Float64.finite x) :
    Float64.finite (dtrunc x) ∧ truncD (dtrunc x) = truncD x := by
  obtain ⟨k, h0, h1, e⟩ := trunc_code h
  have r : Rounds ((Float64.val x).tdiv (2^1074) * 2^1074) 1 (dtrunc x) := dintegral_rounds h
  have g := r.exact h0 h1 e
  refine ⟨finite_iff.mpr (by omega), ?_⟩
  unfold truncD
  rw [val_key (dtrunc x), g, e, Int.mul_tdiv_cancel _ (Int.ne_of_gt two1074)]

end Range

theorem d2iA_nan (w : Nat) (h : isNaN64 x = true) : (Un.d2iA w).eval x = 0#64 := by
  change toA w (isNaN64 x) _ _ _ = _
  rw [h]; rfl

/-- Rounding toward zero before the conversion changes nothing, for every word. -/
theorem d2iA_dtrunc (w : Nat) (x : W64) : (Un.d2iA w).eval (dtrunc x) = (Un.d2iA w).eval x := by
  by_cases f : Float64.finite x
  · obtain ⟨g, e⟩ := Range.dtrunc_whole f
    have nan {y : W64} (h : Float64.finite y) : isNaN64 y = false := by
      have := finite_iff.mp h
      exact nan_iff.mpr (by omega)
    have fin {y : W64} (h : Float64.finite y) : finiteD y = true := decide_eq_true h
    unfold Un.eval toA
    simp only [nan f, nan g, fin f, fin g, e, Bool.cond_true, Bool.cond_false]
  · have f' : ¬ x.toNat % Format.binary64.sign < Format.binary64.inf := f
    unfold dtrunc dintegral
    rw [ite_eq_right f']
    split
    · rfl
    · have n : isNaN64 x = true := by
        apply decide_eq_true
        change ¬ x.toNat % 2^63 < 0x7ff0000000000000 at f'
        rename_i h
        change ¬ x.toNat % 2^63 = 0x7ff0000000000000 at h
        omega
      rw [d2iA_nan w n, d2iA_nan w (by decide +kernel)]

attribute [machine_simp] d2iA_dtrunc

/-! An integer to a double. These are no rules of `machine_simp`. -/

theorem i2d64_eq (a : W64) : (Un.i2d 64).eval a = i64d a := by
  change dofInteger (a.setWidth 64).toInt false = _
  rw [BitVec.setWidth_eq]; rfl

/-- x86-64 converts an unsigned number of 32 bits as one of 64 bits with a sign. -/
theorem i2d64_up (y : W) : (Un.i2d 64).eval (up y) = u32d y := by
  rw [i2d64_eq]
  unfold i64d u32d
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [toNat_up]; have := y.isLt; omega), toNat_up]

end AsIf.Machine
