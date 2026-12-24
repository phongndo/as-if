import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Fma
import AsIf.Math64.Defined.Wide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/fma.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_shift_odd_defined (m : W128) (s : W64) : Bool :=
  cond (BitVec.ult 126#64 s)
      (true)
      ((Nat.blt s.toNat 128) &&
      let q : W128 := (m >>> s.toNat)
      (Nat.blt s.toNat 128))

def asif_m64_add_odd_defined (a : Sterm) (b : Sterm) : Bool :=
  (asif_m64_shift_odd_defined b.m (a.e - b.e))

def asif_m64_zeros_defined (m : W128) : Bool :=
  let h : W64 := (BitVec.setWidth 64 (m >>> 64))
  cond (h != 0#64)
      ((h != 0#64))
      (((BitVec.setWidth 64 m) != 0#64))

def asif_m64_round_even_defined (m : W128) (e : W64) : Bool :=
  let b : W64 := 0#64
  let s : W64 := 74#64
  let (s, b) :=
    cond (BitVec.ult e 0x498#64)
      (let s := (0x4e2#64 - e)
      (s, b))
      (let b := (e - 0x498#64)
      (s, b))
  cond (BitVec.ult 127#64 s)
      (true)
      ((Nat.blt s.toNat 128) &&
      let q : W64 := (BitVec.setWidth 64 (m >>> s.toNat))
      (Nat.blt s.toNat 128) &&
      let r : W128 := (m - ((BitVec.setWidth 128 q) <<< s.toNat))
      (Nat.blt (s - 1#64).toNat 128))

def as_if_fma_cr_defined (x : W64) (y : W64) (z : W64) : Bool :=
  let a : W64 := x
  let b : W64 := y
  let c : W64 := z
  let i : W64 := (a &&& 0x7fffffffffffffff#64)
  let j : W64 := (b &&& 0x7fffffffffffffff#64)
  let l : W64 := (c &&& 0x7fffffffffffffff#64)
  cond ((BitVec.ule 0x7fefffffffffffff#64 (i - 1#64)) || (BitVec.ule 0x7fefffffffffffff#64 (j - 1#64)))
      (true)
      (cond (BitVec.ule 0x7ff0000000000000#64 l)
          (true)
          (cond (l == 0#64)
              (true)
              ((asif_m64_normalize_defined i) &&
              let u : Sscaled := (asif_m64_normalize i)
              (asif_m64_normalize_defined j) &&
              let v : Sscaled := (asif_m64_normalize j)
              (asif_m64_normalize_defined l) &&
              let w : Sscaled := (asif_m64_normalize l)
              let p : Sterm := (Sterm.mk (((BitVec.setWidth 128 u.m) * (BitVec.setWidth 128 v.m)) <<< 20) ((u.e + v.e) + 52#64) ((a ^^^ b) &&& 0x8000000000000000#64))
              let q : Sterm := (Sterm.mk ((BitVec.setWidth 128 w.m) <<< 72) (w.e + 0x466#64) (c &&& 0x8000000000000000#64))
              (cond (BitVec.ult p.e q.e) ((asif_m64_add_odd_defined q p)) ((asif_m64_add_odd_defined p q))) &&
              let r : Sterm := (cond (BitVec.ult p.e q.e) (asif_m64_add_odd q p) (asif_m64_add_odd p q))
              cond (r.m == 0#128)
                  (true)
                  ((asif_m64_zeros_defined r.m) &&
                  let n : W64 := ((asif_m64_zeros r.m) - 1#64)
                  (Nat.blt n.toNat 128) &&
                  (asif_m64_round_even_defined (r.m <<< n.toNat) (r.e - n))))))

end AsIf.Math64
