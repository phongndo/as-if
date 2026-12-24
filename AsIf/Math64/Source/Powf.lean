import AsIf.Math64.C
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Source.LogCore
import AsIf.Math64.Source.PowfNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/powf.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_parity32 (u : W) : W :=
  let e : W := (u >>> 23)
  cond (BitVec.ult e 127#32)
      (0#32)
    <|
  cond (BitVec.ult 150#32 e)
      (2#32)
    <|
  let m : W := ((u &&& 0x7fffff#32) ||| 0x800000#32)
  let s : W := (150#32 - e)
  cond ((m &&& ((1#32 <<< s.toNat) - 1#32)) != 0#32)
      (0#32)
    <|
  (2#32 - ((m >>> s.toNat) &&& 1#32))

def asif_m64_widen32 (u : W) : W64 :=
  let v : W64 := (BitVec.setWidth 64 u)
  cond (BitVec.ule 0x800000#64 v)
      (((v <<< 29) + 0x3800000000000000#64))
    <|
  let z : W64 := (BitVec.signExtend 64 (clzll v))
  (((936#64 - z) <<< 52) + (v <<< (z - 11#64).toNat))

def asif_m64_exp_near (t : W64) : W64 :=
  let k : W64 := (drint (dmul t 0x40671547652b82fe#64))
  let r : W64 := (dfma k (dneg 0x3f762e42fefa39ef#64) t)
  let n : W := (d2i32 k)
  let p : Sdd := (asif_m64_exp_core r 0x0000000000000000#64 (n &&& 127#32))
  (dmul (dadd p.hi p.lo) ((BitVec.signExtend 64 ((n.sshiftRight 7) + 1023#32)) <<< 52))

def as_if_powf_cr (fuel : Nat) (x : W) (y : W) : Option (W) :=
  let ux : W := x
  let uy : W := y
  let ax : W := (ux &&& 0x7fffffff#32)
  let ay : W := (uy &&& 0x7fffffff#32)
  cond ((ay == 0#32) || (ux == 0x3f800000#32))
      (some 0x3f800000#32)
    <|
  cond ((BitVec.ult 0x7f800000#32 ax) || (BitVec.ult 0x7f800000#32 ay))
      (some (fadd x y))
    <|
  let p : W := (asif_m64_parity32 ay)
  let sign : W := (cond (p == 1#32) (ux &&& 0x80000000#32) 0#32)
  cond ((ax == 0x3f800000#32) && (p != 0#32))
      (some (sign ||| 0x3f800000#32))
    <|
  cond (((ax == 0#32) || (ax == 0x7f800000#32)) || (ay == 0x7f800000#32))
      (let up : W := ((cond (BitVec.ult 0x3f800000#32 ax) 1#32 0#32) ^^^ (uy >>> 31))
      some (sign ||| (cond (up != 0#32) 0x7f800000#32 0#32)))
    <|
  cond ((ux != ax) && (p == 0#32))
      (some (fdiv (fsub x x) (fsub x x)))
    <|
  let l : Sdd := (asif_m64_ln (asif_m64_normalize (asif_m64_widen32 ax)))
  let t : W64 := (dmul (f2d y) l.hi)
  cond (dlt 0x4056400000000000#64 t)
      (some (sign ||| 0x7f800000#32))
    <|
  cond (dlt t (dneg 0x405a000000000000#64))
      (some sign)
    <|
  let d : W64 := (asif_m64_exp_near t)
  let c : W := (d2f (dmul d 0x3feffffffffff800#64))
  let h : W := (d2f (dmul d 0x3ff0000000000400#64))
  cond (c == h)
      (some (sign ||| c))
    <|
  match (asif_m64_powf_near fuel c ax uy) with
  | none => none
  | some w =>
    some (sign ||| w)

end AsIf.Math64
