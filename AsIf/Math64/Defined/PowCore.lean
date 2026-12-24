import AsIf.Math64.DefinedC
import AsIf.Math64.Source.PowCore
import AsIf.Math64.Defined.Dd
import AsIf.Math64.Defined.DdRound
import AsIf.Math64.Defined.ExpCore
import AsIf.Math64.Defined.LogCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/pow_core.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_pow_tail.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_pow_ln_defined (n : Sscaled) : Bool :=
  (asif_m64_ln_reduce_defined n)

def asif_m64_pow_exp_defined (t : Sdd) : Bool :=
  let k : W64 := (drint (dmul t.hi 0x40671547652b82fe#64))
  (fitsI32 k) &&
  let n : W := (d2i32 k)
  let r : Sdd := (asif_m64_fast_two_sum (dsub t.hi (dmul k 0x3f762e42fefa0000#64)) (dfma k (dneg 0x3d0cf79abc9e3b3a#64) t.lo))
  (asif_m64_exp_core_defined r.hi r.lo (n &&& 127#32)) &&
  let p : Sdd := (asif_m64_exp_core r.hi r.lo (n &&& 127#32))
  let e : W := (n.sshiftRight 7)
  cond (BitVec.slt e (-1021#32))
      ((asif_m64_dd_code_defined p e 66#32))
      ((asif_m64_dd_near_defined p 66#32))

end AsIf.Math64
