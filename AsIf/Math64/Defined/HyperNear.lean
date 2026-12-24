import AsIf.Math64.DefinedC
import AsIf.Math64.Source.HyperNear
import AsIf.Math64.Defined.DdRound
import AsIf.Math64.Defined.Expm1Core
import AsIf.Math64.Defined.HyperSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/hyper_near.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_hyper_near_defined (fuel : Nat) (kind : W) (u : W64) (c : W64) : Bool :=
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  (!(BitVec.ssubOverflow 0x433#32 (BitVec.setWidth 32 (u >>> 52)))) &&
  (asif_m64_hyper_above_defined fuel kind ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) (0x433#32 - (BitVec.setWidth 32 (u >>> 52))) z.m z.e)

def asif_m64_exp_far_defined (x : W64) (d : W) : Bool :=
  (asif_m64_exp_parts_defined x) &&
  let y : Sscaled_dd := (asif_m64_exp_parts x)
  (!(BitVec.ssubOverflow y.k d)) &&
  let k : W := (y.k - d)
  let u : W64 := (dadd y.p.hi (dadd y.p.lo 0x3ba5000000000000#64))
  let v : W64 := (dadd y.p.hi (dsub y.p.lo 0x3ba5000000000000#64))
  cond ((deq u v) && (BitVec.sle k 1022#32))
      (true)
      ((asif_m64_dd_code_defined y.p k 69#32))

end AsIf.Math64
