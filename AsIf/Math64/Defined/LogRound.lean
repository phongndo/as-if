import AsIf.Math64.DefinedC
import AsIf.Math64.Source.LogRound
import AsIf.Math64.Defined.LnSide
import AsIf.Math64.Defined.LogCore
import AsIf.Math64.Defined.Round

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/log_round.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_log_special.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_log_exact_defined (fuel : Nat) (hi : W64) (lo : W64) (n : Sscaled) (mb : W64) (eb : W) : Bool :=
  let sign : W64 := (hi &&& 0x8000000000000000#64)
  (asif_m64_to_fix_defined (hi ^^^ sign) (lo ^^^ sign)) &&
  let a : Sfix := (asif_m64_to_fix (hi ^^^ sign) (lo ^^^ sign))
  let d : W128 := (a.v >>> 64)
  (asif_m64_nearest_defined (a.v - d) a.e) &&
  let c : W64 := (asif_m64_nearest (a.v - d) a.e)
  (asif_m64_nearest_defined (a.v + d) a.e) &&
  cond (c == (asif_m64_nearest (a.v + d) a.e))
      (true)
      ((asif_m64_mid_defined c) &&
      let y : Spoint := (asif_m64_mid c)
      let minus : W := (BitVec.setWidth 32 (sign >>> 63))
      (!(BitVec.ssubOverflow 0#32 y.e)) &&
      (asif_m64_ln_side_defined fuel minus y.m (0#32 - y.e) mb eb (n.m <<< 5) ((BitVec.setWidth 32 n.e) - 0x432#32)))

end AsIf.Math64
