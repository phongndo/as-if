import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Sinh
import AsIf.Math64.Defined.HyperNear

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/sinh.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_sinh_dd_defined (a : W64) : Bool :=
  (asif_m64_expm1_core_defined a)

def as_if_sinh_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ult u 0x3e50000000000000#64)
      (true)
      (cond (BitVec.ult 0x408633ce8fb9f87d#64 u)
          (true)
          (let a : W64 := u
          (cond (dlt a 0x4044000000000000#64) ((asif_m64_sinh_dd_defined a) && (asif_m64_dd_near_defined (asif_m64_sinh_dd a) 65#32)) ((asif_m64_exp_far_defined a 1#32))) &&
          let r : Sguess := (cond (dlt a 0x4044000000000000#64) (asif_m64_dd_near (asif_m64_sinh_dd a) 65#32) (asif_m64_exp_far a 1#32))
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_hyper_near_defined fuel 2#32 u r.c))))

end AsIf.Math64
