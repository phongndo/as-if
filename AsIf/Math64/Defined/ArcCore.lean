import AsIf.Math64.DefinedC
import AsIf.Math64.Source.ArcCore
import AsIf.Math64.Defined.Dd
import AsIf.Math64.Defined.DdRound
import AsIf.Math64.Defined.HyperSide
import AsIf.Math64.Defined.LogDd

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/arc_core.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_ln_twice_defined (u : W64) : Bool :=
  (asif_m64_normalize_defined u) &&
  (asif_m64_ln_defined (asif_m64_normalize u))

def asif_m64_arc_near_defined (fuel : Nat) (kind : W) (u : W64) (c : W64) : Bool :=
  (asif_m64_normalize_defined u) &&
  let x : Sscaled := (asif_m64_normalize u)
  (asif_m64_mid_defined c) &&
  let y : Spoint := (asif_m64_mid c)
  (!(BitVec.ssubOverflow 0#32 y.e)) &&
  (asif_m64_hyper_above_defined fuel kind y.m ((0#32 - y.e) &&& 0x7ff#32) (x.m <<< 11) ((BitVec.setWidth 32 x.e) - 0x471#32))

end AsIf.Math64
