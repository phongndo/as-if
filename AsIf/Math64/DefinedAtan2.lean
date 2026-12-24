import AsIf.Math64.Atan2Integers
import AsIf.Math64.DefinedAtanCore
import AsIf.Math64.DefinedAtanNear
import AsIf.Math64.Definedness
import AsIf.Math64.DefinedRound
import AsIf.Math64.Defined.Atan2

/-!
C defines every operation of `kernels/math64/atan2.h`, for all pairs of words. The integer of a
tiny angle has at least 65 bits, as `asif_m64_nearest` needs.
-/

namespace AsIf.Math64.Defined

variable {m d : W64} {k : W}

theorem slt_int (a b : W) : BitVec.slt a b = decide (a.toInt < b.toInt) := rfl

theorem atan2_tiny_defined (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53) (d0 : 2^52 ≤ d.toNat)
    (d1 : d.toNat < 2^53) (k0 : -2^20 ≤ k.toInt) (k1 : k.toInt ≤ 2^20) :
    asif_m64_atan2_tiny_defined m d k = true := by
  obtain ⟨v, hv, v0, -⟩ := Atan2Integers.quotient_nat m0 m1 d0 d1
  have c66 : (66#32).toInt = 66 := rfl
  have e : (k - 66#32).toInt = k.toInt - 66 := by rw [toInt_sub (by omega), c66]
  have ne : (BitVec.setWidth 128 d != 0#128) = true := by
    rw [bne_iff_ne]
    intro h
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), show (0#128).toNat = 0 from rfl] at h
    omega
  unfold asif_m64_atan2_tiny_defined
  dsimp only
  rw [ne, sub_iff.mpr (by omega), nearest_defined (by omega) (by omega) (by omega)]
  rfl

theorem atan2_angle_defined (fuel : Nat) (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53)
    (d0 : 2^52 ≤ d.toNat) (d1 : d.toNat < 2^53) (k0 : -2^20 ≤ k.toInt)
    (k1 : k.toInt ≤ 2^20) (left : W) : asif_m64_atan2_angle_defined fuel m d k left = true := by
  have c1022 : (1022#32).toInt = 1022 := rfl
  unfold asif_m64_atan2_angle_defined
  dsimp only
  rw [atan_core_defined, dd_near_defined _ (by decide) (by decide),
    atan2_near_defined _ _ _ (by omega), atan2_tiny_defined m0 m1 d0 d1 k0 k1,
    add_iff.mpr (by omega)]
  simp only [Bool.cond_self, Bool.and_self]

/-- The range test leaves positive finite magnitudes. -/
theorem in_range {u : W64} (h : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64) = false) :
    0 < u.toNat ∧ u.toNat < 0x7ff0000000000000 := by
  have := mt (special_iff u).mpr (by rw [h]; decide)
  omega

/-- **`atan2` executes no undefined operation**, for all pairs of words. -/
theorem _root_.AsIf.Math64.as_if_atan2_cr_is_defined (fuel : Nat) (y x : W64) :
    as_if_atan2_cr_defined fuel y x = true := by
  unfold as_if_atan2_cr_defined
  dsimp only
  generalize y &&& 0x7fffffffffffffff#64 = b
  generalize x &&& 0x7fffffffffffffff#64 = a
  cases hb : BitVec.ule 0x7fefffffffffffff#64 (b - 1#64)
  · cases ha : BitVec.ule 0x7fefffffffffffff#64 (a - 1#64)
    · obtain ⟨b0, b1⟩ := in_range hb
      obtain ⟨a0, a1⟩ := in_range ha
      obtain ⟨m0, m1, i1, -⟩ := normalize_eq b0 b1
      obtain ⟨d0, d1, j1, -⟩ := normalize_eq a0 a1
      have small {e : W64} (h : e.toNat ≤ 2097) : (BitVec.setWidth 32 e).toInt = e.toNat := by
        have w : (BitVec.setWidth 32 e).toNat = e.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        rw [toInt_small (by omega), w]
      have i := small i1
      have j := small j1
      have k : (BitVec.setWidth 32 (asif_m64_normalize b).e -
          BitVec.setWidth 32 (asif_m64_normalize a).e).toInt =
          (asif_m64_normalize b).e.toNat - (asif_m64_normalize a).e.toNat := by
        rw [toInt_sub (by omega), i, j]
      rw [Definedness.normalize b0, Definedness.normalize a0, sub_iff.mpr (by omega),
        atan2_angle_defined fuel m0 m1 d0 d1 (by omega) (by omega)]
      rfl
    · rfl
  · rfl

end AsIf.Math64.Defined
