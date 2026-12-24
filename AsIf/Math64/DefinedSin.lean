import AsIf.Math64.DefinedTrigCore
import AsIf.Math64.Defined.Sin
import AsIf.Math64.Defined.Cos

/-!
C defines every operation of `kernels/math64/trig_reduce.h`, `sin.h` and `cos.h`. The reduction reads
the table of `2/π` for numbers from `2^-27` up. The public functions take all words.
-/

namespace AsIf.Math64

namespace Defined

theorem turn_bits_defined {i s : W} (hi : i.toNat < 20) (hs : s.toNat < 64) :
    asif_m64_turn_bits_defined i s = true := by
  unfold asif_m64_turn_bits_defined
  have next : (i + 1#32).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]
    omega
  have rest : (63#32 - s).toNat = 63 - s.toNat := by
    rw [BitVec.toNat_sub, show (63#32).toNat = 63 from rfl]
    omega
  simp only [next, rest, blt (by omega : i.toNat < 21), blt hs, blt (by omega : i.toNat + 1 < 21),
    blt (by omega : 63 - s.toNat < 64), Bool.and_true]

/-- For the code of a finite number from `2^-27` up. -/
theorem quarter_turns_defined (cosine : W) {u : W64} (lo : 0x3e40000000000000 ≤ u.toNat)
    (hi : u.toNat < 0x7ff0000000000000) : asif_m64_quarter_turns_defined cosine u = true := by
  unfold asif_m64_quarter_turns_defined
  dsimp only
  have pv : (BitVec.setWidth 32 (u >>> 52) - 949#32).toNat = u.toNat / 2^52 - 949 := by
    rw [BitVec.toNat_sub, exponent, show (949#32).toNat = 949 from rfl]
    omega
  generalize BitVec.setWidth 32 (u >>> 52) - 949#32 = p at *
  have iv : (udiv p 64#32).toNat = p.toNat / 64 := by rw [udiv, BitVec.toNat_udiv]; rfl
  have sv : (urem p 64#32).toNat = p.toNat % 64 := by rw [urem, BitVec.toNat_umod]; rfl
  generalize udiv p 64#32 = i at *
  generalize urem p 64#32 = s at *
  have s64 : s.toNat < 64 := by omega
  have i2 : (i + 2#32).toNat = i.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#32).toNat = 2 from rfl]
    omega
  have i1 : (i + 1#32).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl]
    omega
  simp only [turn_bits_defined (by omega : i.toNat < 20) s64,
    turn_bits_defined (by omega : (i + 1#32).toNat < 20) s64,
    turn_bits_defined (by omega : (i + 2#32).toNat < 20) s64, Bool.and_true]

/-- For all words, also for a wrong guess `c`. -/
theorem trig_near_defined (fuel : Nat) (cosine : W) (u c : W64) :
    asif_m64_trig_near_defined fuel cosine u c = true := by
  unfold asif_m64_trig_near_defined
  simp only [mid_defined, mid_bits, trig_above_defined, Bool.and_true]

end Defined
open Defined

/-- **`as_if_sin_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_sin_cr_is_defined (fuel : Nat) (x : W64) : as_if_sin_cr_defined fuel x = true := by
  unfold as_if_sin_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun small => ?_⟩
  have top : ¬ 0x7ff0000000000000 ≤ u.toNat := of_decide_eq_false top
  have small : ¬ u.toNat < 0x3e50000000000000 := of_decide_eq_false small
  simp only [quarter_turns_defined 0#32 (by omega : 0x3e40000000000000 ≤ u.toNat) (by omega),
    sine_core_defined, sine_round_defined, trig_near_defined, cond_iff, implies_true, and_true,
    Bool.true_and]

/-- **`as_if_cos_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_cos_cr_is_defined (fuel : Nat) (x : W64) : as_if_cos_cr_defined fuel x = true := by
  unfold as_if_cos_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun small => ?_⟩
  have top : ¬ 0x7ff0000000000000 ≤ u.toNat := of_decide_eq_false top
  have small : ¬ u.toNat < 0x3e40000000000000 := of_decide_eq_false small
  simp only [quarter_turns_defined 1#32 (by omega : 0x3e40000000000000 ≤ u.toNat) (by omega),
    sine_core_defined, sine_round_defined, trig_near_defined, cond_iff, implies_true, and_true,
    Bool.true_and]

end AsIf.Math64
