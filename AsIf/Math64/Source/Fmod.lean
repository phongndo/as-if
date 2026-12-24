import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/fmod.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_wide_mod (m : W64) (s : W64) (n : W64) : W64 :=
  cond (BitVec.ult s 12#64)
      ((urem (m <<< s.toNat) n))
    <|
  (BitVec.setWidth 64 (urem ((BitVec.setWidth 128 m) <<< s.toNat) (BitVec.setWidth 128 n)))

def asif_m64_exact_code (m : W64) (j : W64) : W64 :=
  let z : W64 := ((BitVec.signExtend 64 (clzll m)) - 11#64)
  cond (BitVec.ult j z)
      ((m <<< j.toNat))
    <|
  (((j - z) <<< 52) + (m <<< z.toNat))

def as_if_fmod_cr (x : W64) (y : W64) : W64 :=
  let a : W64 := (x &&& 0x7fffffffffffffff#64)
  let b : W64 := (y &&& 0x7fffffffffffffff#64)
  cond ((BitVec.ult a b) && (BitVec.ule b 0x7ff0000000000000#64))
      (x)
    <|
  cond (((BitVec.ule 0x7ff0000000000000#64 a) || (BitVec.ult 0x7ff0000000000000#64 b)) || (b == 0#64))
      (let t : W64 := (dmul x y)
      (ddiv t t))
    <|
  let i : W64 := (a >>> 52)
  let j : W64 := (b >>> 52)
  let m : W64 := (a &&& 0xfffffffffffff#64)
  let n : W64 := (b &&& 0xfffffffffffff#64)
  let (m, i) :=
    cond (i != 0#64)
      (let m := (m + 0x10000000000000#64)
      let i := (i - 1#64)
      (m, i))
      ((m, i))
  let (n, j) :=
    cond (j != 0#64)
      (let n := (n + 0x10000000000000#64)
      let j := (j - 1#64)
      (n, j))
      ((n, j))
  let d : W64 := (i - j)
  let whole : W := (BitVec.setWidth 32 (udiv d 64#64))
  let m := loop (fun k m =>
      let s : W := BitVec.ofNat 32 k
      let m := (asif_m64_wide_mod m 64#64 n)
      m
    ) (steps 0#32 whole) m
  let m := (asif_m64_wide_mod m (urem d 64#64) n)
  let sign : W64 := (x &&& 0x8000000000000000#64)
  cond (m == 0#64)
      (sign)
    <|
  (sign + (asif_m64_exact_code m j))

end AsIf.Math64
