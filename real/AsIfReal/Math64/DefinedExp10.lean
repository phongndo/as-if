import AsIf.Math64.DefinedPowerRound
import AsIf.Math64.Defined.Exp10
import AsIfReal.Math64.DefinedConvert
import AsIfReal.Math64.ExpCore

/-!
C defines every operation that `exp10` of `kernels/math64` executes, for every argument. The only
fact about real numbers is that the multiple of `log 2 / 128` fits in an `int32_t`.
-/

namespace AsIfReal.Math64.Defined
open AsIf AsIf.Math64 AsIf.Float64
open ExpCore (const)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The bounds of the program and its factor. -/
theorem words10 :
    (finite (dneg 0x4074400000000000#64) ∧ real64 (dneg 0x4074400000000000#64) = -324) ∧
    (finite 0x40734413509f79fe#64 ∧ real64 0x40734413509f79fe#64 ≤ 309) ∧
    (finite 0x407a934f0979a371#64 ∧ |real64 0x407a934f0979a371#64| ≤ 2^14) := by
  refine ⟨⟨by unfold finite; decide, ?_⟩, ⟨by unfold finite; decide, ?_⟩,
    ⟨by unfold finite; decide, ?_⟩⟩
  · rw [real64_dneg, const (m := 324) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 0x134413509f79fe) (k := 1030) (n := 44) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 0x1a934f0979a371) (k := 1030) (n := 44) (by decide +kernel) (by norm_num)]
    norm_num [abs_le]

end AsIfReal.Math64.Defined

namespace AsIf.Math64
open Defined Float64 AsIfReal.Math64 AsIfReal.Math64.Defined

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **`as_if_exp10_cr` executes no undefined operation**, for every word. -/
theorem as_if_exp10_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_exp10_cr_defined fuel x = true := by
  unfold as_if_exp10_cr_defined
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  rw [Bool.not_eq_false', Bool.and_eq_true] at h
  obtain ⟨hi, lo⟩ := h
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, fc, vc⟩ := words10
  have fx := finite_between fa fb lo (.inr hi)
  have lo := (dlt_iff fa fx).mp lo
  have hi := (dle_iff fx fb).mp hi
  rw [va] at lo
  have s : |real64 x| ≤ 2^14 := abs_le.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  simp only [fits_rint_mul fx fc s vc, exp_core_defined _ _ (exp_index _), Bool.true_and]
  have k := exp_shift (d2i32 (drint (dmul x 0x407a934f0979a371#64)))
  exact power_round_defined fuel _ x _ (by omega) (by omega) (.inr (by unfold Mantissa; decide))

end AsIf.Math64
