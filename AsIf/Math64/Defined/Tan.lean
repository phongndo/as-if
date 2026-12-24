import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Tan
import AsIf.Math64.Defined.TanCore
import AsIf.Math64.Defined.TrigReduce

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/tan.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_tan_near_defined (fuel : Nat) (u : W64) (c : W64) : Bool :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  (!(BitVec.ssubOverflow 0#32 z.e)) &&
  (asif_m64_tan_above_defined fuel m (cond (BitVec.ult 1022#32 e) (e - 1022#32) 0#32) (cond (BitVec.ult 1022#32 e) 0#32 (1022#32 - e)) (z.m >>> 10) ((0#32 - z.e) &&& 0x7ff#32))

def as_if_tan_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (true)
      (cond (BitVec.ult u 0x3e40000000000000#64)
          (true)
          ((asif_m64_quarter_turns_defined 0#32 u) &&
          let t : Sangle := (asif_m64_quarter_turns 0#32 u)
          let sign : W64 := ((w ^^^ ((BitVec.setWidth 64 t.q) <<< 63)) &&& 0x8000000000000000#64)
          (asif_m64_tan_guess_defined t.r.hi t.r.lo t.j) &&
          let r : Sguess := (asif_m64_tan_guess t.r.hi t.r.lo t.j)
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_tan_near_defined fuel u r.c))))

end AsIf.Math64
