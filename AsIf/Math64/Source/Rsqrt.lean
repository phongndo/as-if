import AsIf.Math64.C
import AsIf.Math64.Source.Wide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/rsqrt.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_rsqrt_guess (m : W64) (r : W64) : W64 :=
  let a : W64 := ((m + 0x3fe0000000000000#64) + (r <<< 52))
  let y : W64 := (ddiv 0x3ff0000000000000#64 (dsqrt a))
  let h : W64 := (dmul y y)
  let e : W64 := (dfma (dneg a) (dfma y y (dneg h)) (dfma (dneg a) h 0x3ff0000000000000#64))
  ((dfma (dmul 0x3fe0000000000000#64 y) e y) - 0x3fd0000000000000#64)

def asif_m64_rsqrt_above (m : W64) (y : W64) : W :=
  let t : W64 := ((2#64 * y) - 1#64)
  (bit (((asif_m64_mul_high ((BitVec.setWidth 128 t) * (BitVec.setWidth 128 t)) m) >>> 96) == 0#128))

def asif_m64_rsqrt_search (m : W64) : W64 :=
  let y : W64 := 0#64
  let b : W64 := 0x20000000000000#64
  let (y, b) := loop (fun k (y, b) =>
      let i : Nat := k
      let y :=
        cond ((asif_m64_rsqrt_above m (y + b)) != 0)
          (let y := (y + b)
          y)
          (y)
      let b := (b >>> 1)
      (y, b)
    ) 54 (y, b)
  y

def as_if_rsqrt_cr (x : W64) : W64 :=
  let u : W64 := x
  cond (BitVec.ule 0x7fefffffffffffff#64 (u - 1#64))
      ((ddiv 0x3ff0000000000000#64 (dsqrt x)))
    <|
  let n : Sscaled := (asif_m64_normalize u)
  let r : W64 := (urem n.e 2#64)
  let m : W64 := (n.m <<< r.toNat)
  let y : W64 := (asif_m64_rsqrt_guess n.m r)
  let y :=
    cond (!(((BitVec.ult y 0x40000000000000#64) && ((asif_m64_rsqrt_above m y) != 0)) && (!((asif_m64_rsqrt_above m (y + 1#64)) != 0))))
      (let y := (asif_m64_rsqrt_search m)
      y)
      (y)
  (((0x616#64 - (udiv n.e 2#64)) <<< 52) + y)

end AsIf.Math64
