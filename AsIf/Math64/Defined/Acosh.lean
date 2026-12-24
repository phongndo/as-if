import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Acosh
import AsIf.Math64.Defined.ArcCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/acosh.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_acosh_special.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_acosh_core_defined (x : W64) : Bool :=
  let p : Sdd := (asif_m64_dd_mul_d (asif_m64_two_sum x 0x3ff0000000000000#64) (dsub x 0x3ff0000000000000#64))
  (asif_m64_log_dd_defined (asif_m64_dd_add (Sdd.mk x 0x0000000000000000#64) (asif_m64_dd_sqrt p)))

def as_if_acosh_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let u : W64 := x
  cond (BitVec.ule 0x3fffffffffffffff#64 (u - 0x3ff0000000000001#64))
      (true)
      ((cond (BitVec.ult u 0x4270000000000000#64) ((asif_m64_acosh_core_defined x)) ((asif_m64_ln_twice_defined u))) &&
      let y : Sdd := (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_acosh_core x) (asif_m64_ln_twice u))
      (asif_m64_dd_near_defined y (cond (BitVec.ult u 0x3ff2000000000000#64) 64#32 70#32)) &&
      let r : Sguess := (asif_m64_dd_near y (cond (BitVec.ult u 0x3ff2000000000000#64) 64#32 70#32))
      cond (r.sure != 0#32)
          (true)
          ((asif_m64_arc_near_defined fuel 3#32 u r.c)))

end AsIf.Math64
