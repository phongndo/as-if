import AsIf.Math64.DefinedPowerRound
import AsIf.Math64.Defined.Exp
import AsIf.Math64.Defined.Exp2
import AsIfReal.Math64.DefinedConvert
import AsIfReal.Math64.ExpCore

/-!
C defines every operation that `exp` and `exp2` of `kernels/math64` execute, for every argument.
The only fact about real numbers is that the multiple of `log 2 / 128` fits in an `int32_t`.
-/

namespace AsIfReal.Math64.Defined
open AsIf AsIf.Math64 AsIf.Math64.Defined AsIf.Float64
open ExpCore (const)

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The factors of the two programs. -/
theorem factors : (finite 0x40671547652b82fe#64 ∧ |real64 0x40671547652b82fe#64| ≤ 2^14) ∧
    (finite 0x4060000000000000#64 ∧ |real64 0x4060000000000000#64| ≤ 2^14) := by
  refine ⟨⟨by unfold finite; decide, ?_⟩, ⟨by unfold finite; decide, ?_⟩⟩
  · rw [const (m := 0x171547652b82fe) (k := 1029) (n := 45) (by decide +kernel) (by norm_num)]
    norm_num [abs_le]
  · rw [const (m := 128) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
    norm_num [abs_le]

/-- The bounds of the two programs. -/
theorem bounds :
    (finite (dneg 0x4087500000000000#64) ∧ real64 (dneg 0x4087500000000000#64) = -746) ∧
    (finite 0x40862e42fefa39ef#64 ∧ real64 0x40862e42fefa39ef#64 ≤ 710) ∧
    (finite (dneg 0x4090cc0000000000#64) ∧ real64 (dneg 0x4090cc0000000000#64) = -1075) ∧
    (finite 0x4090000000000000#64 ∧ real64 0x4090000000000000#64 = 1024) := by
  refine ⟨⟨by unfold finite; decide, ?_⟩, ⟨by unfold finite; decide, ?_⟩,
    ⟨by unfold finite; decide, ?_⟩, ⟨by unfold finite; decide, ?_⟩⟩
  · rw [real64_dneg, const (m := 746) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 0x162e42fefa39ef) (k := 1031) (n := 43) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [real64_dneg, const (m := 1075) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
    norm_num
  · rw [const (m := 1024) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
    norm_num

end AsIfReal.Math64.Defined

namespace AsIf.Math64
open Defined Float64 AsIfReal.Math64 AsIfReal.Math64.Defined

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- **`as_if_exp_cr` executes no undefined operation**, for every word. -/
theorem as_if_exp_cr_is_defined (fuel : Nat) (x : W64) : as_if_exp_cr_defined fuel x = true := by
  unfold as_if_exp_cr_defined
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  rw [Bool.not_eq_false', Bool.and_eq_true] at h
  obtain ⟨lo, hi⟩ := h
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, -⟩ := bounds
  have fx := finite_between fa fb lo (.inr hi)
  have lo := (dlt_iff fa fx).mp lo
  have hi := (dle_iff fx fb).mp hi
  rw [va] at lo
  have s : |real64 x| ≤ 2^14 := abs_le.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  obtain ⟨⟨fc, vc⟩, -⟩ := factors
  simp only [fits_rint_mul fx fc s vc, exp_core_defined _ _ (exp_index _), Bool.true_and]
  have k := exp_shift (d2i32 (drint (dmul x 0x40671547652b82fe#64)))
  exact power_round_defined fuel _ x _ (by omega) (by omega) (.inl rfl)

/-- **`as_if_exp2_cr` executes no undefined operation**, for every word. -/
theorem as_if_exp2_cr_is_defined (fuel : Nat) (x : W64) : as_if_exp2_cr_defined fuel x = true := by
  unfold as_if_exp2_cr_defined
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun h => ?_⟩
  rw [Bool.not_eq_false', Bool.and_eq_true] at h
  obtain ⟨lo, hi⟩ := h
  obtain ⟨-, -, ⟨fa, va⟩, ⟨fb, vb⟩⟩ := bounds
  have fx := finite_between fa fb lo (.inl hi)
  have lo := (dlt_iff fa fx).mp lo
  have hi := (dlt_iff fx fb).mp hi
  rw [va] at lo
  rw [vb] at hi
  have s : |real64 x| ≤ 2^14 := abs_le.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  obtain ⟨-, ⟨fc, vc⟩⟩ := factors
  simp only [fits_rint_mul fx fc s vc, exp_core_defined _ _ (exp_index _), Bool.true_and]
  have k := exp_shift (d2i32 (drint (dmul x 0x4060000000000000#64)))
  exact power_round_defined fuel _ x _ (by omega) (by omega) (.inr (by unfold Mantissa; decide))

end AsIf.Math64
