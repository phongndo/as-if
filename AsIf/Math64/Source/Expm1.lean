import AsIf.Math64.C
import AsIf.Math64.Source.HyperNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/expm1.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_expm1_guess (x : W64) : Sguess :=
  cond (dle 0x4050000000000000#64 x)
      ((asif_m64_exp_far x 0#32))
    <|
  let p : Sdd := (asif_m64_expm1_core x)
  (asif_m64_dd_near (Sdd.mk (cond (dlt x 0x0000000000000000#64) (dneg p.hi) p.hi) (cond (dlt x 0x0000000000000000#64) (dneg p.lo) p.lo)) 65#32)

def as_if_expm1_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ult u 0x3c90000000000000#64)
      (some x)
    <|
  cond (!((dle (dneg 0x4043800000000000#64) x) && (dle x 0x40862e42fefa39ef#64)))
      (cond (dlt 0x0000000000000000#64 x)
          (some 0x7ff0000000000000#64)
        <|
      cond (dlt x 0x0000000000000000#64)
          (some (dneg 0x3ff0000000000000#64))
        <|
      some (dadd x x))
    <|
  let r : Sguess := (asif_m64_expm1_guess x)
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_hyper_near fuel (cond (sign == 0#64) 0#32 1#32) u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
