import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Asinpi
import AsIf.Math64.Defined.AtanCore
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/asinpi.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_asinpi_near_defined (fuel : Nat) (u : W64) (c : W64) : Bool :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let f : W64 := (u &&& 0xfffffffffffff#64)
  let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  (!(BitVec.ssubOverflow (-10#32) z.e)) &&
  (asif_m64_sinpi_above_defined fuel 0#32 (z.m >>> 10) (((-10#32) - z.e) &&& 0x7ff#32) m (cond (e == 0#32) 0x432#32 (0x433#32 - e)))

def as_if_asinpi_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ule 0x3ff0000000000000#64 u)
      (true)
      (cond (u == 0#64)
          (true)
          (let v : W64 := u
          (cond (BitVec.ult u 0x3db0000000000000#64) ((asif_m64_atanpi_tiny_defined u)) ((asif_m64_atan_core_defined (Sdd.mk v 0x0000000000000000#64) (asif_m64_atan_leg v) 0#32) && (asif_m64_dd_near_defined (asif_m64_atan_half_turns (asif_m64_atan_core (Sdd.mk v 0x0000000000000000#64) (asif_m64_atan_leg v) 0#32)) 67#32))) &&
          let r : Sguess := (cond (BitVec.ult u 0x3db0000000000000#64) (asif_m64_atanpi_tiny u) (asif_m64_dd_near (asif_m64_atan_half_turns (asif_m64_atan_core (Sdd.mk v 0x0000000000000000#64) (asif_m64_atan_leg v) 0#32)) 67#32))
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_asinpi_near_defined fuel u r.c))))

end AsIf.Math64
