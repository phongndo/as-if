import AsIf.Math64.DefinedTrigSide
import AsIf.Math64.Defined.Atan2f

/-! C defines every operation of `kernels/math64/atan2f.h`, for all pairs of words. -/

namespace AsIf.Math64

namespace Defined

theorem bit_le (b : Bool) : (bit b).toNat ≤ 1 := by cases b <;> decide

/-- The angle is one of 20: `left` is 0 or 1, and there are 5 for each pair of `steep` and `left`. -/
theorem atan2_fast_defined (b a : W64) {left : W} (h : left.toNat ≤ 1) :
    asif_m64_atan2_fast_defined b a left = true := by
  unfold asif_m64_atan2_fast_defined
  dsimp only
  have s := bit_le (dlt a b)
  generalize bit (dlt a b) = steep at *
  generalize dmul 0x4020000000000000#64 _ = m
  generalize cond (steep != 0#32) b a = d
  have i1 := bit_le (dlt d m)
  have i2 := bit_le (dlt (dmul 0x4008000000000000#64 d) m)
  have i3 := bit_le (dlt (dmul 0x4014000000000000#64 d) m)
  have i4 := bit_le (dlt (dmul 0x401c000000000000#64 d) m)
  generalize bit (dlt d m) = n1 at *
  generalize bit (dlt (dmul 0x4008000000000000#64 d) m) = n2 at *
  generalize bit (dlt (dmul 0x4014000000000000#64 d) m) = n3 at *
  generalize bit (dlt (dmul 0x401c000000000000#64 d) m) = n4 at *
  have k1 : (n1 + n2).toNat = n1.toNat + n2.toNat := BitVec.toNat_add_of_lt (by omega)
  have k2 : (n1 + n2 + n3).toNat = (n1 + n2).toNat + n3.toNat := BitVec.toNat_add_of_lt (by omega)
  have k3 : (n1 + n2 + n3 + n4).toNat = (n1 + n2 + n3).toNat + n4.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have j1 : (2#32 * steep).toNat = 2 * steep.toNat := BitVec.toNat_mul_of_lt (by
    change 2 * steep.toNat < 2^32
    omega)
  have j2 : (2#32 * steep + left).toNat = (2#32 * steep).toNat + left.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  have j3 : (5#32 * (2#32 * steep + left)).toNat = 5 * (2#32 * steep + left).toNat :=
    BitVec.toNat_mul_of_lt (by
      change 5 * (2#32 * steep + left).toNat < 2^32
      omega)
  refine blt ?_
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

/-- For all words, also for a wrong guess `c`. -/
theorem atan2_slow_defined (fuel : Nat) (b a : W64) (left c : W) :
    asif_m64_atan2_slow_defined fuel b a left c = true := by
  unfold asif_m64_atan2_slow_defined
  dsimp only
  rw [cond_iff]
  exact ⟨fun _ => rfl, fun _ => atan2_above_defined ..⟩

end Defined
open Defined

/-- **`as_if_atan2f_cr` executes no undefined operation**, for all words and every number of steps,
under Annex F. -/
theorem as_if_atan2f_cr_is_defined (fuel : Nat) (y x : W) :
    as_if_atan2f_cr_defined fuel y x = true := by
  unfold as_if_atan2f_cr_defined
  have left : (x >>> 31).toNat ≤ 1 := by
    have := x.isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [atan2_fast_defined _ _ left, atan2_slow_defined, cond_iff, implies_true, and_true,
    Bool.true_and]

end AsIf.Math64
