import AsIf.Math64.C
import AsIf.Math64.Source.HyperNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/cosh.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_cosh_dd (a : W64) : Sdd :=
  let m : Sdd := (asif_m64_exp_dd a)
  let p : Sdd := (asif_m64_dd_add m (asif_m64_dd_div (Sdd.mk 0x3ff0000000000000#64 0x0000000000000000#64) m))
  (Sdd.mk (dmul p.hi 0x3fe0000000000000#64) (dmul p.lo 0x3fe0000000000000#64))

def as_if_cosh_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let u : W64 := (x &&& 0x7fffffffffffffff#64)
  cond (BitVec.ult u 0x3e40000000000000#64)
      (some 0x3ff0000000000000#64)
    <|
  cond (BitVec.ult 0x408633ce8fb9f87d#64 u)
      (cond (BitVec.ult 0x7ff0000000000000#64 u)
          (some (dadd x x))
        <|
      some 0x7ff0000000000000#64)
    <|
  let a : W64 := u
  let r : Sguess := (cond (dlt a 0x4044000000000000#64) (asif_m64_dd_near (asif_m64_cosh_dd a) 69#32) (asif_m64_exp_far a 1#32))
  cond (r.sure != 0#32)
      (some r.c)
    <|
  match (asif_m64_hyper_near fuel 3#32 u r.c) with
  | none => none
  | some c =>
    some c

end AsIf.Math64
