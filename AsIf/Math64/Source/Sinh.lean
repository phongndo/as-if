import AsIf.Math64.C
import AsIf.Math64.Source.HyperNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/sinh.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_sinh_dd (a : W64) : Sdd :=
  let m : Sdd := (asif_m64_expm1_core a)
  let n : Sdd := (asif_m64_dd_add (Sdd.mk 0x3ff0000000000000#64 0x0000000000000000#64) m)
  let p : Sdd := (asif_m64_dd_add m (asif_m64_dd_div m n))
  (Sdd.mk (dmul p.hi 0x3fe0000000000000#64) (dmul p.lo 0x3fe0000000000000#64))

def as_if_sinh_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ult u 0x3e50000000000000#64)
      (some x)
    <|
  cond (BitVec.ult 0x408633ce8fb9f87d#64 u)
      (cond (BitVec.ult 0x7ff0000000000000#64 u)
          (some (dadd x x))
        <|
      some (sign ||| 0x7ff0000000000000#64))
    <|
  let a : W64 := u
  let r : Sguess := (cond (dlt a 0x4044000000000000#64) (asif_m64_dd_near (asif_m64_sinh_dd a) 65#32) (asif_m64_exp_far a 1#32))
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_hyper_near fuel 2#32 u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
