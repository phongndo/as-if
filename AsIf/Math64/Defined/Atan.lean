import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Atan
import AsIf.Math64.Defined.AtanCore
import AsIf.Math64.Defined.AtanNear

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/atan.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_atan_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ule 0x4370000000000000#64 u)
      (true)
      (cond (BitVec.ult u 0x3e40000000000000#64)
          (true)
          ((asif_m64_atan_word_defined u) &&
          (asif_m64_dd_near_defined (asif_m64_atan_word u) 67#32) &&
          let r : Sguess := (asif_m64_dd_near (asif_m64_atan_word u) 67#32)
          cond (r.sure != 0#32)
              (true)
              ((!(BitVec.ssubOverflow (BitVec.setWidth 32 (u >>> 52)) 1023#32)) &&
              (asif_m64_atan2_near_defined fuel ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) 0x10000000000000#64 ((BitVec.setWidth 32 (u >>> 52)) - 1023#32) 0#32 r.c))))

end AsIf.Math64
