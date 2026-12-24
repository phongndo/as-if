import AsIf.Math64.Definedness
import AsIf.Math64.DefinedHyperSide
import AsIf.Math64.DefinedLogDd
import AsIf.Math64.Defined.ArcCore

/-!
C defines every operation of `kernels/math64/arc_core.h`, for the words of the positive finite
numbers and for all approximations.
-/

namespace AsIf.Math64.Defined

theorem ln_twice_defined {u : W64} (h0 : 0 < u.toNat) (h : u.toNat < 0x7ff0000000000000) :
    asif_m64_ln_twice_defined u = true := by
  obtain ⟨lo, hi, -⟩ := normalize_eq h0 h
  have i : (((asif_m64_normalize u).m - 0x10000000000000#64) >>> 45).toNat < 128 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub,
      show (0x10000000000000#64).toNat = 2^52 from rfl]
    omega
  unfold asif_m64_ln_twice_defined asif_m64_ln_defined asif_m64_ln_reduce_defined
  simp only [Definedness.normalize h0, blt i, Bool.and_true]

/-- **`asif_m64_arc_near` executes no undefined operation**, for every word but 0 and all `c`. -/
theorem arc_near_defined (fuel : Nat) (kind : W) {u : W64} (c : W64) (h0 : 0 < u.toNat) :
    asif_m64_arc_near_defined fuel kind u c = true := by
  obtain ⟨d, -, y1, y2⟩ := mid_facts c
  have o : (0#32).toInt = 0 := rfl
  have s := sub_iff (a := 0#32) (b := (asif_m64_mid c).e) |>.mpr (by omega)
  unfold asif_m64_arc_near_defined
  simp only [Definedness.normalize h0, d, s, hyper_above_defined, Bool.and_self]

/-- The number of bits that the three functions choose for the test. -/
theorem guess_defined (p : Sdd) (b : Bool) :
    asif_m64_dd_near_defined p (cond b 64#32 70#32) = true := by
  cases b <;> exact dd_near_defined p (by decide) (by decide)

end AsIf.Math64.Defined
