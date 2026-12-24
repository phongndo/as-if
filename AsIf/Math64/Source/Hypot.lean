import AsIf.Math64.C
import AsIf.Math64.Source.Base

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/hypot.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_hypot_guess (m : W64) (n : W64) (d : W64) (g : W64) : W64 :=
  let a : W64 := (u64d m)
  let b : W64 := (dmul (u64d n) ((1023#64 - d) <<< 52))
  let h : W64 := (dmul a a)
  let l : W64 := (dmul b b)
  let s : W64 := (dadd h l)
  let e : W64 := (dadd (dadd (dsub h s) l) (dadd (dfma a a (dneg h)) (dfma b b (dneg l))))
  let r : W64 := (dsqrt s)
  let r := (dadd r (dmul (dadd (dfma (dneg r) r s) e) (ddiv 0x3fe0000000000000#64 r)))
  cond (dlt r 0x4330000000000000#64)
      (((dadd r 0x4330000000000000#64) - 0x4330000000000000#64))
    <|
  (r - ((0x432#64 + g) <<< 52))

structure Sradicand where
  p : W128
  rest : W64
  g : W64
  deriving DecidableEq, Repr, Inhabited

def asif_m64_hypot_sum (m : W64) (n : W64) (d : W64) : Sradicand :=
  let low : W128 := ((BitVec.setWidth 128 (2#64 * n)) * (BitVec.setWidth 128 (2#64 * n)))
  let p : W128 := (((BitVec.setWidth 128 (2#64 * m)) * (BitVec.setWidth 128 (2#64 * m))) + (low >>> (2#64 * d).toNat))
  let rest : W64 := ((BitVec.setWidth 64 low) &&& ((1#64 <<< (2#64 * d).toNat) - 1#64))
  (Sradicand.mk p rest (BitVec.setWidth 64 (p >>> 108)))

def asif_m64_hypot_above (t : Sradicand) (y : W64) : W :=
  let r : W64 := (((2#64 * y) - 1#64) <<< t.g.toNat)
  let s : W128 := ((BitVec.setWidth 128 r) * (BitVec.setWidth 128 r))
  (bit ((BitVec.ult s t.p) || ((s == t.p) && ((t.rest != 0#64) || ((y &&& 1#64) == 0#64)))))

def asif_m64_hypot_search (t : Sradicand) : W64 :=
  let y : W64 := 0#64
  let b : W64 := 0x20000000000000#64
  let (y, b) := loop (fun k (y, b) =>
      let i : Nat := k
      let y :=
        cond ((asif_m64_hypot_above t (y + b)) != 0)
          (let y := (y + b)
          y)
          (y)
      let b := (b >>> 1)
      (y, b)
    ) 54 (y, b)
  y

def as_if_hypot_cr (x : W64) (y : W64) : W64 :=
  let u : W64 := (x &&& 0x7fffffffffffffff#64)
  let v : W64 := (y &&& 0x7fffffffffffffff#64)
  let a : W64 := (cond (BitVec.ult u v) v u)
  let b : W64 := (cond (BitVec.ult u v) u v)
  cond (BitVec.ule 0x7ff0000000000000#64 a)
      (cond ((a == 0x7ff0000000000000#64) || (b == 0x7ff0000000000000#64))
          (0x7ff0000000000000#64)
        <|
      (dadd x y))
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
  cond ((BitVec.ult 26#64 d) || (b == 0#64))
      (a)
    <|
  let t : Sradicand := (asif_m64_hypot_sum m n d)
  let r : W64 := (asif_m64_hypot_guess m n d t.g)
  let r :=
    cond (!(((BitVec.ult r 0x40000000000000#64) && ((asif_m64_hypot_above t r) != 0)) && (!((asif_m64_hypot_above t (r + 1#64)) != 0))))
      (let r := (asif_m64_hypot_search t)
      r)
      (r)
  let c : W64 := (((i + t.g) <<< 52) + r)
  (cond (BitVec.ult c 0x7ff0000000000000#64) c 0x7ff0000000000000#64)

end AsIf.Math64
