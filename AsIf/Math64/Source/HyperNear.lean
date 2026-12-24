import AsIf.Math64.C
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.Expm1Core
import AsIf.Math64.Source.HyperSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/hyper_near.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_hyper_near (fuel : Nat) (kind : W) (u : W64) (c : W64) : Option (W64) :=
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_hyper_above fuel kind ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) (0x433#32 - (BitVec.setWidth 32 (u >>> 52))) z.m z.e) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

def asif_m64_exp_far (x : W64) (d : W) : Sguess :=
  let y : Sscaled_dd := (asif_m64_exp_parts x)
  let k : W := (y.k - d)
  let u : W64 := (dadd y.p.hi (dadd y.p.lo 0x3ba5000000000000#64))
  let v : W64 := (dadd y.p.hi (dsub y.p.lo 0x3ba5000000000000#64))
  cond ((deq u v) && (BitVec.sle k 1022#32))
      ((Sguess.mk (u + ((BitVec.signExtend 64 k) <<< 52)) 1#32))
    <|
  (asif_m64_dd_code y.p k 69#32)

end AsIf.Math64
