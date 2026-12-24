import AsIf.Math64.C
import AsIf.Math64.Source.TrigSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atan2f.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def ASIF_M64_ATAN2_BASE : List W64 := [0x0000000000000000#64, 0x3fcf5b75f92c80dd#64,
  0x3fddac670561bb4f#64, 0x3fe4978fa3269ee1#64, 0x3fe921fb54442d18#64, 0x400921fb54442d18#64,
  0x40072c43f4b1650a#64, 0x40056c6e7397f5ae#64, 0x4003fc176b7a8560#64, 0x4002d97c7f3321d2#64,
  0x3ff921fb54442d18#64, 0x3ff5368c951e9cfd#64, 0x3ff1b6e192ebbe44#64, 0x3fedac670561bb4f#64,
  0x3fe921fb54442d18#64, 0x3ff921fb54442d18#64, 0x3ffd0d6a1369bd34#64, 0x4000468a8ace4df6#64,
  0x4001b6e192ebbe44#64, 0x4002d97c7f3321d2#64]

def asif_m64_atan_series (t : W64) : W64 :=
  let s : W64 := (dmul t t)
  let z : W64 := (dmul s s)
  let p : W64 := (dfma s 0x3fc999999999999a#64 (dneg 0x3fd5555555555555#64))
  let q : W64 := (dfma s 0x3fbc71c71c71c71c#64 (dneg 0x3fc2492492492492#64))
  let r : W64 := (dfma s 0x3fb3b13b13b13b14#64 (dneg 0x3fb745d1745d1746#64))
  let e : W64 := (dfma z (dfma z (dfma z (dneg 0x3fb1111111111111#64) r) q) p)
  (dfma (dmul t s) e t)

def asif_m64_atan2_fast (b : W64) (a : W64) (left : W) : W64 :=
  let steep : W := (bit (dlt a b))
  let n : W64 := (cond (steep != 0#32) a b)
  let d : W64 := (cond (steep != 0#32) b a)
  let m : W64 := (dmul 0x4020000000000000#64 n)
  let i : W := ((((bit (dlt d m)) + (bit (dlt (dmul 0x4008000000000000#64 d) m))) + (bit (dlt (dmul 0x4014000000000000#64 d) m))) + (bit (dlt (dmul 0x401c000000000000#64 d) m)))
  let c : W64 := (u32d i)
  let u : W64 := (dmul 0x4010000000000000#64 n)
  let v : W64 := (dmul c d)
  let t : W64 := (ddiv (cond (steep == left) (dsub u v) (dsub v u)) (dadd (dmul 0x4010000000000000#64 d) (dmul c n)))
  (dadd (get ASIF_M64_ATAN2_BASE ((5#32 * ((2#32 * steep) + left)) + i)) (asif_m64_atan_series t))

def asif_m64_atan2_slow (fuel : Nat) (b : W64) (a : W64) (left : W) (c : W) : Option (W) :=
  cond (BitVec.ule 0x40490fdb#32 c)
      (some c)
    <|
  let v : W64 := b
  let u : W64 := a
  let i : W := (BitVec.setWidth 32 (v >>> 52))
  let j : W := (BitVec.setWidth 32 (u >>> 52))
  let top : W := (cond (BitVec.ult i j) j i)
  let v := (((v &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29)
  let u := (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29)
  let m : W64 := ((2#64 * (BitVec.setWidth 64 ((c &&& 0x7fffff#32) ||| 0x800000#32))) + 1#64)
  match (asif_m64_atan2_above fuel v (top - i) u (top - j) left m (151#32 - (c >>> 23))) with
  | none => none
  | some above =>
    some (c + above)

def asif_m64_atan2_edge (b : W) (a : W) (left : W) : W :=
  cond ((b == 0x7f800000#32) && (a == 0x7f800000#32))
      ((cond (left != 0#32) 0x4016cbe4#32 0x3f490fdb#32))
    <|
  cond ((b == 0#32) || (a == 0x7f800000#32))
      ((cond (left != 0#32) 0x40490fdb#32 0#32))
    <|
  0x3fc90fdb#32

def as_if_atan2f_cr (fuel : Nat) (y : W) (x : W) : Option (W) :=
  let b : W := (y &&& 0x7fffffff#32)
  let a : W := (x &&& 0x7fffffff#32)
  let sign : W := (y &&& 0x80000000#32)
  let left : W := (x >>> 31)
  cond ((BitVec.ule 0x7f7fffff#32 (b - 1#32)) || (BitVec.ule 0x7f7fffff#32 (a - 1#32)))
      (cond ((BitVec.ult 0x7f800000#32 b) || (BitVec.ult 0x7f800000#32 a))
          (some 0x7fc00000#32)
        <|
      some ((asif_m64_atan2_edge b a left) ||| sign))
    <|
  let v : W64 := (f2d b)
  let u : W64 := (f2d a)
  let d : W64 := (asif_m64_atan2_fast v u left)
  let c : W := (d2f (dmul d 0x3feffffffffffff0#64))
  cond (c == (d2f (dmul d 0x3ff0000000000008#64)))
      (some (c ||| sign))
    <|
  cond (dlt d 0x3e60000000000000#64)
      (some ((d2f ((ddiv v u) - 1#64)) ||| sign))
    <|
  match (asif_m64_atan2_slow fuel v u left c) with
  | none => none
  | some r =>
    some (r ||| sign)

end AsIf.Math64
