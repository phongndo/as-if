import AsIf.Math64.C
import AsIf.Math64.Source.LnSide
import AsIf.Math64.Source.LogCore
import AsIf.Math64.Source.Round

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/log_round.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_log_special (u : W64) : W64 :=
  cond ((u <<< 1) == 0#64)
      (0xfff0000000000000#64)
    <|
  cond (u == 0x7ff0000000000000#64)
      (u)
    <|
  0x7ff8000000000000#64

def asif_m64_log_exact (fuel : Nat) (hi : W64) (lo : W64) (n : Sscaled) (mb : W64) (eb : W) : Option (W64) :=
  let sign : W64 := (hi &&& 0x8000000000000000#64)
  let a : Sfix := (asif_m64_to_fix (hi ^^^ sign) (lo ^^^ sign))
  let d : W128 := (a.v >>> 64)
  let c : W64 := (asif_m64_nearest (a.v - d) a.e)
  cond (c == (asif_m64_nearest (a.v + d) a.e))
      (some (sign + c))
    <|
  let y : Spoint := (asif_m64_mid c)
  let minus : W := (BitVec.setWidth 32 (sign >>> 63))
  match (asif_m64_ln_side fuel minus y.m (0#32 - y.e) mb eb (n.m <<< 5) ((BitVec.setWidth 32 n.e) - 0x432#32)) with
  | none => none
  | some above =>
    let c :=
      cond (above == minus)
        (let c := (c + 1#64)
        c)
        (c)
    some (sign + c)

end AsIf.Math64
