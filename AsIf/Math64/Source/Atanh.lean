import AsIf.Math64.C
import AsIf.Math64.Source.ArcCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atanh.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atanh_core (x : W64) : Sdd :=
  let q : Sdd := (asif_m64_dd_div (asif_m64_fast_two_sum 0x3ff0000000000000#64 x) (asif_m64_fast_two_sum 0x3ff0000000000000#64 (dneg x)))
  let y : Sdd := (asif_m64_log_dd q)
  (Sdd.mk (dmul y.hi 0x3fe0000000000000#64) (dmul y.lo 0x3fe0000000000000#64))

def as_if_atanh_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x3ff0000000000000#64 u)
      (some (cond (u == 0x3ff0000000000000#64) (w ^^^ 0x4000000000000000#64) 0x7ff8000000000000#64))
    <|
  cond (BitVec.ult u 0x3e40000000000000#64)
      (some x)
    <|
  let r : Sguess := (asif_m64_dd_near (asif_m64_atanh_core u) (cond (BitVec.ult u 0x3fd0000000000000#64) 64#32 70#32))
  cond (r.sure != 0#32)
      (some ((w ^^^ u) ||| r.c))
    <|
  match (asif_m64_arc_near fuel 4#32 u r.c) with
  | none => none
  | some c =>
    some ((w ^^^ u) ||| c)

end AsIf.Math64
