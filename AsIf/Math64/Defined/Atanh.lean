import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Atanh
import AsIf.Math64.Defined.ArcCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/atanh.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atanh_core_defined (x : W64) : Bool :=
  let q : Sdd := (asif_m64_dd_div (asif_m64_fast_two_sum 0x3ff0000000000000#64 x) (asif_m64_fast_two_sum 0x3ff0000000000000#64 (dneg x)))
  (asif_m64_log_dd_defined q)

def as_if_atanh_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x3ff0000000000000#64 u)
      (true)
      (cond (BitVec.ult u 0x3e40000000000000#64)
          (true)
          ((asif_m64_atanh_core_defined u) &&
          (asif_m64_dd_near_defined (asif_m64_atanh_core u) (cond (BitVec.ult u 0x3fd0000000000000#64) 64#32 70#32)) &&
          let r : Sguess := (asif_m64_dd_near (asif_m64_atanh_core u) (cond (BitVec.ult u 0x3fd0000000000000#64) 64#32 70#32))
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_arc_near_defined fuel 4#32 u r.c))))

end AsIf.Math64
