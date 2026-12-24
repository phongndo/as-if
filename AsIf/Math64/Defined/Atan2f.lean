import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Atan2f
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/atan2f.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_atan_series, asif_m64_atan2_edge.

A `double` outside the range of `float` rounds as in Annex F of C11.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atan2_fast_defined (b : W64) (a : W64) (left : W) : Bool :=
  let steep : W := (bit (dlt a b))
  let n : W64 := (cond (steep != 0#32) a b)
  let d : W64 := (cond (steep != 0#32) b a)
  let m : W64 := (dmul 0x4020000000000000#64 n)
  let i : W := ((((bit (dlt d m)) + (bit (dlt (dmul 0x4008000000000000#64 d) m))) + (bit (dlt (dmul 0x4014000000000000#64 d) m))) + (bit (dlt (dmul 0x401c000000000000#64 d) m)))
  let c : W64 := (u32d i)
  let u : W64 := (dmul 0x4010000000000000#64 n)
  let v : W64 := (dmul c d)
  let t : W64 := (ddiv (cond (steep == left) (dsub u v) (dsub v u)) (dadd (dmul 0x4010000000000000#64 d) (dmul c n)))
  (Nat.blt ((5#32 * ((2#32 * steep) + left)) + i).toNat 20)

def asif_m64_atan2_slow_defined (fuel : Nat) (b : W64) (a : W64) (left : W) (c : W) : Bool :=
  cond (BitVec.ule 0x40490fdb#32 c)
      (true)
      (let v : W64 := b
      let u : W64 := a
      let i : W := (BitVec.setWidth 32 (v >>> 52))
      let j : W := (BitVec.setWidth 32 (u >>> 52))
      let top : W := (cond (BitVec.ult i j) j i)
      let v := (((v &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29)
      let u := (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29)
      let m : W64 := ((2#64 * (BitVec.setWidth 64 ((c &&& 0x7fffff#32) ||| 0x800000#32))) + 1#64)
      (asif_m64_atan2_above_defined fuel v (top - i) u (top - j) left m (151#32 - (c >>> 23))))

def as_if_atan2f_cr_defined (fuel : Nat) (y : W) (x : W) : Bool :=
  let b : W := (y &&& 0x7fffffff#32)
  let a : W := (x &&& 0x7fffffff#32)
  let sign : W := (y &&& 0x80000000#32)
  let left : W := (x >>> 31)
  cond ((BitVec.ule 0x7f7fffff#32 (b - 1#32)) || (BitVec.ule 0x7f7fffff#32 (a - 1#32)))
      (true)
      (let v : W64 := (f2d b)
      let u : W64 := (f2d a)
      (asif_m64_atan2_fast_defined v u left) &&
      let d : W64 := (asif_m64_atan2_fast v u left)
      let c : W := (d2f (dmul d 0x3feffffffffffff0#64))
      cond (c == (d2f (dmul d 0x3ff0000000000008#64)))
          (true)
          (cond (dlt d 0x3e60000000000000#64)
              (true)
              ((asif_m64_atan2_slow_defined fuel v u left c))))

end AsIf.Math64
