import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Acospi
import AsIf.Math64.Defined.AtanCore
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/acospi.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_acospi_near_defined (fuel : Nat) (u : W64) (left : W) (c : W64) : Bool :=
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  let y : W64 := (cond (left != 0#32) (0x40000000000000#64 - (z.m >>> 10)) (z.m >>> 10))
  (!(BitVec.ssubOverflow (-10#32) z.e)) &&
  (asif_m64_sinpi_above_defined fuel 1#32 y (((-10#32) - z.e) &&& 0x7ff#32) m (0x433#32 - (BitVec.setWidth 32 (u >>> 52))))

def as_if_acospi_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let left : W := (BitVec.setWidth 32 (w >>> 63))
  cond (BitVec.ule 0x3ff0000000000000#64 u)
      (true)
      (cond (BitVec.ult u 0x3c80000000000000#64)
          (true)
          (let v : W64 := u
          (asif_m64_atan_core_defined (asif_m64_atan_leg v) (Sdd.mk v 0x0000000000000000#64) left) &&
          let p : Sdd := (asif_m64_atan_core (asif_m64_atan_leg v) (Sdd.mk v 0x0000000000000000#64) left)
          (asif_m64_dd_near_defined (asif_m64_atan_half_turns p) 67#32) &&
          let r : Sguess := (asif_m64_dd_near (asif_m64_atan_half_turns p) 67#32)
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_acospi_near_defined fuel u left r.c))))

end AsIf.Math64
