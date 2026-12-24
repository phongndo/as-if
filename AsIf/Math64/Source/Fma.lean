import AsIf.Math64.C
import AsIf.Math64.Source.Wide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/fma.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

structure Sterm where
  m : W128
  e : W64
  s : W64
  deriving DecidableEq, Repr, Inhabited

def asif_m64_shift_odd (m : W128) (s : W64) : W128 :=
  cond (BitVec.ult 126#64 s)
      (1#128)
    <|
  let q : W128 := (m >>> s.toNat)
  (cond ((q <<< s.toNat) == m) q (q ||| 1#128))

def asif_m64_add_odd (a : Sterm) (b : Sterm) : Sterm :=
  let m : W128 := (asif_m64_shift_odd b.m (a.e - b.e))
  cond (a.s == b.s)
      ((Sterm.mk (a.m + m) a.e a.s))
    <|
  cond (BitVec.ule m a.m)
      ((Sterm.mk (a.m - m) a.e a.s))
    <|
  (Sterm.mk (m - a.m) a.e b.s)

def asif_m64_zeros (m : W128) : W64 :=
  let h : W64 := (BitVec.setWidth 64 (m >>> 64))
  cond (h != 0#64)
      ((BitVec.signExtend 64 (clzll h)))
    <|
  ((BitVec.signExtend 64 (clzll (BitVec.setWidth 64 m))) + 64#64)

def asif_m64_round_even (m : W128) (e : W64) : W64 :=
  let b : W64 := 0#64
  let s : W64 := 74#64
  let (s, b) :=
    cond (BitVec.ult e 0x498#64)
      (let s := (0x4e2#64 - e)
      (s, b))
      (let b := (e - 0x498#64)
      (s, b))
  cond (BitVec.ult 127#64 s)
      (0#64)
    <|
  let q : W64 := (BitVec.setWidth 64 (m >>> s.toNat))
  let r : W128 := (m - ((BitVec.setWidth 128 q) <<< s.toNat))
  let half : W128 := (1#128 <<< (s - 1#64).toNat)
  let c : W64 := ((b <<< 52) + q)
  let c :=
    cond ((BitVec.ult half r) || ((r == half) && ((q &&& 1#64) != 0#64)))
      (let c := (c + 1#64)
      c)
      (c)
  (cond (BitVec.ult c 0x7ff0000000000000#64) c 0x7ff0000000000000#64)

def as_if_fma_cr (x : W64) (y : W64) (z : W64) : W64 :=
  let a : W64 := x
  let b : W64 := y
  let c : W64 := z
  let i : W64 := (a &&& 0x7fffffffffffffff#64)
  let j : W64 := (b &&& 0x7fffffffffffffff#64)
  let l : W64 := (c &&& 0x7fffffffffffffff#64)
  cond ((BitVec.ule 0x7fefffffffffffff#64 (i - 1#64)) || (BitVec.ule 0x7fefffffffffffff#64 (j - 1#64)))
      ((dadd (dmul x y) z))
    <|
  cond (BitVec.ule 0x7ff0000000000000#64 l)
      ((dadd x z))
    <|
  cond (l == 0#64)
      ((dmul x y))
    <|
  let u : Sscaled := (asif_m64_normalize i)
  let v : Sscaled := (asif_m64_normalize j)
  let w : Sscaled := (asif_m64_normalize l)
  let p : Sterm := (Sterm.mk (((BitVec.setWidth 128 u.m) * (BitVec.setWidth 128 v.m)) <<< 20) ((u.e + v.e) + 52#64) ((a ^^^ b) &&& 0x8000000000000000#64))
  let q : Sterm := (Sterm.mk ((BitVec.setWidth 128 w.m) <<< 72) (w.e + 0x466#64) (c &&& 0x8000000000000000#64))
  let r : Sterm := (cond (BitVec.ult p.e q.e) (asif_m64_add_odd q p) (asif_m64_add_odd p q))
  cond (r.m == 0#128)
      (0x0000000000000000#64)
    <|
  let n : W64 := ((asif_m64_zeros r.m) - 1#64)
  (r.s + (asif_m64_round_even (r.m <<< n.toNat) (r.e - n)))

end AsIf.Math64
