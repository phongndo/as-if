import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/fmodf.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_shift_mod (m : W64) (s : W) (n : W64) : W64 :=
  (urem (m <<< s.toNat) n)

def as_if_fmodf_cr (x : W) (y : W) : W :=
  let a : W := (x &&& 0x7fffffff#32)
  let b : W := (y &&& 0x7fffffff#32)
  cond ((BitVec.ult a b) && (BitVec.ule b 0x7f800000#32))
      (x)
    <|
  cond (((BitVec.ule 0x7f800000#32 a) || (BitVec.ult 0x7f800000#32 b)) || (b == 0#32))
      (let t : W := (fmul x y)
      (fdiv t t))
    <|
  let i : W := (a >>> 23)
  let j : W := (b >>> 23)
  let m : W64 := (BitVec.setWidth 64 (a &&& 0x7fffff#32))
  let n : W64 := (BitVec.setWidth 64 (b &&& 0x7fffff#32))
  let (m, i) :=
    cond (i != 0#32)
      (let m := (m + 0x800000#64)
      let i := (i - 1#32)
      (m, i))
      ((m, i))
  let (n, j) :=
    cond (j != 0#32)
      (let n := (n + 0x800000#64)
      let j := (j - 1#32)
      (n, j))
      ((n, j))
  let k : W := (i - j)
  let whole : W := (udiv k 40#32)
  let m := loop (fun k m =>
      let s : W := BitVec.ofNat 32 k
      let m := (asif_m64_shift_mod m 40#32 n)
      m
    ) (steps 0#32 whole) m
  let m := (asif_m64_shift_mod m (urem k 40#32) n)
  let r : W64 := (dmul (u64d m) ((BitVec.setWidth 64 (j + 874#32)) <<< 52))
  ((d2f r) ||| (x &&& 0x80000000#32))

end AsIf.Math64
