import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Asinh
import AsIf.Math64.Defined.ArcCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/asinh.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_asinh_core_defined (x : W64) : Bool :=
  let p : Sdd := (asif_m64_dd_add (Sdd.mk 0x3ff0000000000000#64 0x0000000000000000#64) (asif_m64_two_prod x x))
  (asif_m64_log_dd_defined (asif_m64_dd_add (Sdd.mk x 0x0000000000000000#64) (asif_m64_dd_sqrt p)))

def as_if_asinh_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (true)
      (cond (BitVec.ult u 0x3e50000000000000#64)
          (true)
          ((cond (BitVec.ult u 0x4270000000000000#64) ((asif_m64_asinh_core_defined u)) ((asif_m64_ln_twice_defined u))) &&
          let y : Sdd := (cond (BitVec.ult u 0x4270000000000000#64) (asif_m64_asinh_core u) (asif_m64_ln_twice u))
          (asif_m64_dd_near_defined y (cond (BitVec.ult u 0x3fe0000000000000#64) 64#32 70#32)) &&
          let r : Sguess := (asif_m64_dd_near y (cond (BitVec.ult u 0x3fe0000000000000#64) 64#32 70#32))
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_arc_near_defined fuel 2#32 u r.c))))

end AsIf.Math64
