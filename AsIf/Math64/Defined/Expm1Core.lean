import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Expm1Core
import AsIf.Math64.Defined.Dd
import AsIf.Math64.Defined.ExpCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/expm1_core.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_expm1_ratio.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_exp_parts_defined (x : W64) : Bool :=
  let k : W64 := (drint (dmul x 0x40671547652b82fe#64))
  (fitsI32 k) &&
  let n : W := (d2i32 k)
  let r : Sdd := (asif_m64_fast_two_sum (dsub x (dmul k 0x3f762e42fefa0000#64)) (dmul k (dneg 0x3d0cf79abc9e3b3a#64)))
  (asif_m64_exp_core_defined r.hi r.lo (n &&& 127#32))

def asif_m64_exp_dd_defined (x : W64) : Bool :=
  (asif_m64_exp_parts_defined x) &&
  let y : Sscaled_dd := (asif_m64_exp_parts x)
  (!(BitVec.saddOverflow y.k 1023#32))

def asif_m64_expm1_core_defined (x : W64) : Bool :=
  cond (dlt (dabs x) 0x3fb0000000000000#64)
      (true)
      ((asif_m64_exp_parts_defined x) &&
      let y : Sscaled_dd := (asif_m64_exp_parts x)
      (!(BitVec.saddOverflow y.k 1023#32)))

end AsIf.Math64
