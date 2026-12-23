import AsIf.Math64.Wide
import AsIf.Math64.Defined.Cbrt
import AsIf.Math64.Defined.Rsqrt

/-!
C defines every operation that `as_if_cbrt_cr` and `as_if_rsqrt_cr` execute, for every argument.
`tests/oracle/lean_defined64.py` writes the conditions in `Defined`, from the same syntax tree as
the definitions in `Source`, and says which operations it knows. That its list is complete is not a
theorem. The program must round to nearest, as everywhere here.
-/

namespace AsIf.Math64

namespace Definedness

theorem blt_iff {a b : Nat} : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

/-- `asif_m64_normalize` needs a word other than 0, for `clzll` and for the shift. -/
theorem normalize {u : W64} (h0 : 0 < u.toNat) : asif_m64_normalize_defined u = true := by
  unfold asif_m64_normalize_defined
  dsimp only
  cases z : (u >>> 52 == 0#64)
  · rfl
  have small : u.toNat < 2^52 := by
    have e := congrArg BitVec.toNat (beq_iff_eq.mp z)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl] at e
    omega
  have l3 : u.toNat.log2 < 52 := (Nat.log2_lt (Nat.ne_of_gt h0)).mpr small
  have c := clzll_eq u
  have i : (BitVec.signExtend 64 (clzll u)).toNat = 63 - u.toNat.log2 := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
      rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega), BitVec.toNat_setWidth, c]
    omega
  have s : (BitVec.signExtend 64 (clzll u) - 11#64).toNat < 64 := by
    rw [BitVec.toNat_sub, i]
    change (2^64 - 11 + (63 - u.toNat.log2)) % 2^64 < 64
    omega
  have n : (u != 0#64) = true := by
    rw [bne_iff_ne]
    intro e
    rw [e] at h0
    exact absurd h0 (by decide)
  rw [n, blt_iff.mpr s]
  rfl

/-- What passes the test for zeros, infinities and NaNs is not 0. -/
theorem positive {u : W64} (h : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64) = false) :
    0 < u.toNat := by
  have := mt (special_iff u).mpr (by rw [h]; decide)
  omega

end Definedness
open Definedness

/-- **`as_if_cbrt_cr` executes no undefined operation**, for every word. -/
theorem as_if_cbrt_cr_is_defined (x : W64) : as_if_cbrt_cr_defined x = true := by
  unfold as_if_cbrt_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  cases c : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64)
  · generalize asif_m64_normalize u = n
    have r : (urem n.e 3#64).toNat < 3 := by
      rw [show (urem n.e 3#64).toNat = n.e.toNat % 3 from BitVec.toNat_umod]
      exact Nat.mod_lt _ (by decide)
    have g : asif_m64_cbrt_guess_defined n.m (urem n.e 3#64) = true := blt_iff.mpr r
    rw [normalize (positive c), blt_iff.mpr (Nat.lt_trans r (by decide)), g]
    rfl
  · rfl

/-- **`as_if_rsqrt_cr` executes no undefined operation**, for every word. -/
theorem as_if_rsqrt_cr_is_defined (x : W64) : as_if_rsqrt_cr_defined x = true := by
  unfold as_if_rsqrt_cr_defined
  dsimp only
  cases c : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64)
  · generalize asif_m64_normalize x = n
    have r : (urem n.e 2#64).toNat < 2 := by
      rw [show (urem n.e 2#64).toNat = n.e.toNat % 2 from BitVec.toNat_umod]
      exact Nat.mod_lt _ (by decide)
    rw [normalize (positive c), blt_iff.mpr (Nat.lt_trans r (by decide))]
    rfl
  · rfl

end AsIf.Math64
