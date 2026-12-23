import AsIf.Math64.C
import AsIf.Math64.Source.Wide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/cbrt.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def ASIF_M64_CBRT_SCALE : List W64 := [0x3ff0000000000000#64, 0x3fe965fea53d6e3d#64,
  0x3fe428a2f98d728b#64]

def asif_m64_cbrt_guess (m : W64) (r : W64) : W64 :=
  let t : W64 := (m + 0x3fe0000000000000#64)
  let a : W64 := ((m + 0x3fe0000000000000#64) + (r <<< 52))
  let t2 : W64 := (dmul t t)
  let p : W64 := (dfma (dfma t (dneg 0x3fa99154744057f5#64) 0x3fd456220696234c#64) t2 (dfma t (dneg 0x3fe9eb31f3076e9a#64) 0x3ff8ab91ba763fe7#64))
  let d : W64 := (dfma (dneg (dmul t p)) (dmul p p) 0x3ff0000000000000#64)
  let v : W64 := (dfma (dmul p d) (dfma d 0x3fcc71c71c71c71c#64 0x3fd5555555555555#64) p)
  let y : W64 := (dmul v (get ASIF_M64_CBRT_SCALE r))
  let s : W64 := (dmul y y)
  let z : W64 := (dmul a s)
  let h : W64 := (dmul z z)
  let e : W64 := (dfma (dneg (dfma z z (dneg h))) z (dfma (dneg h) z a))
  ((dfma e (dmul s 0x3fd5555555555555#64) z) - 0x3fe0000000000000#64)

def asif_m64_cbrt_above (m : W64) (y : W64) : W :=
  let t : W64 := ((2#64 * y) - 1#64)
  (bit (BitVec.ult (asif_m64_mul_high ((BitVec.setWidth 128 t) * (BitVec.setWidth 128 t)) t) ((BitVec.setWidth 128 m) <<< 43)))

def asif_m64_cbrt_search (m : W64) : W64 :=
  let y : W64 := 0#64
  let b : W64 := 0x20000000000000#64
  let (y, b) := loop (fun k (y, b) =>
      let i : Nat := k
      let y :=
        cond ((asif_m64_cbrt_above m (y + b)) != 0)
          (let y := (y + b)
          y)
          (y)
      let b := (b >>> 1)
      (y, b)
    ) 54 (y, b)
  y

def as_if_cbrt_cr (x : W64) : W64 :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7fefffffffffffff#64 (u - 1#64))
      ((dadd x x))
    <|
  let n : Sscaled := (asif_m64_normalize u)
  let q : W64 := (udiv n.e 3#64)
  let r : W64 := (urem n.e 3#64)
  let m : W64 := (n.m <<< r.toNat)
  let y : W64 := (asif_m64_cbrt_guess n.m r)
  let y :=
    cond (!(((BitVec.ult y 0x40000000000000#64) && ((asif_m64_cbrt_above m y) != 0)) && (!((asif_m64_cbrt_above m (y + 1#64)) != 0))))
      (let y := (asif_m64_cbrt_search m)
      y)
      (y)
  (((w &&& 0x8000000000000000#64) + ((q + 664#64) <<< 52)) + y)

end AsIf.Math64
