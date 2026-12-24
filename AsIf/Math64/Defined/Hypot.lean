import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Hypot
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/hypot.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_hypot_guess.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_hypot_sum_defined (m : W64) (n : W64) (d : W64) : Bool :=
  let low : W128 := ((BitVec.setWidth 128 (2#64 * n)) * (BitVec.setWidth 128 (2#64 * n)))
  (Nat.blt (2#64 * d).toNat 128) &&
  let p : W128 := (((BitVec.setWidth 128 (2#64 * m)) * (BitVec.setWidth 128 (2#64 * m))) + (low >>> (2#64 * d).toNat))
  (Nat.blt (2#64 * d).toNat 64)

def asif_m64_hypot_above_defined (t : Sradicand) (y : W64) : Bool :=
  (Nat.blt t.g.toNat 64)

def asif_m64_hypot_search_defined (t : Sradicand) : Bool :=
  let y : W64 := 0#64
  let b : W64 := 0x20000000000000#64
  loopD (fun k (y, b) =>
      let i : Nat := k
      let y :=
        cond ((asif_m64_hypot_above t (y + b)) != 0)
          (let y := (y + b)
          y)
          (y)
      let b := (b >>> 1)
      (y, b)
    ) (fun k (y, b) =>
      let i : Nat := k
      (asif_m64_hypot_above_defined t (y + b))
    ) 54 (y, b)

def as_if_hypot_cr_defined (x : W64) (y : W64) : Bool :=
  let u : W64 := (x &&& 0x7fffffffffffffff#64)
  let v : W64 := (y &&& 0x7fffffffffffffff#64)
  let a : W64 := (cond (BitVec.ult u v) v u)
  let b : W64 := (cond (BitVec.ult u v) u v)
  cond (BitVec.ule 0x7ff0000000000000#64 a)
      (true)
      (let i : W64 := (a >>> 52)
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
      cond ((BitVec.ult 26#64 d) || (b == 0#64))
          (true)
          ((asif_m64_hypot_sum_defined m n d) &&
          let t : Sradicand := (asif_m64_hypot_sum m n d)
          let r : W64 := (asif_m64_hypot_guess m n d t.g)
          (cond (BitVec.ult r 0x40000000000000#64) ((asif_m64_hypot_above_defined t r)) true) &&
          (cond ((BitVec.ult r 0x40000000000000#64) && ((asif_m64_hypot_above t r) != 0)) ((asif_m64_hypot_above_defined t (r + 1#64))) true) &&
          cond (!(((BitVec.ult r 0x40000000000000#64) && ((asif_m64_hypot_above t r) != 0)) && (!((asif_m64_hypot_above t (r + 1#64)) != 0))))
              ((asif_m64_hypot_search_defined t))
              (true)))

end AsIf.Math64
