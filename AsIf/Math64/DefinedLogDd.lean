import AsIf.Math64.DefinedRound
import AsIf.Math64.Defined.LogDd

/-!
C defines every operation of `kernels/math64/log_dd.h`, for every double-double. The integer that
selects a row of the table of `log_core.h` has 53 bits for all words.
-/

namespace AsIf.Math64.Defined

/-- **`asif_m64_log_dd` executes no undefined operation**, for all words. -/
theorem log_dd_defined (s : Sdd) : asif_m64_log_dd_defined s = true := by
  have f := fraction s.hi
  have i : ((((s.hi &&& 0xfffffffffffff#64) + 0x10000000000000#64) - 0x10000000000000#64) >>>
      45).toNat < 128 := by
    rw [BitVec.add_sub_cancel, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  unfold asif_m64_log_dd_defined asif_m64_ln_defined asif_m64_ln_reduce_defined
  simp only [blt i, Bool.and_true]

end AsIf.Math64.Defined
