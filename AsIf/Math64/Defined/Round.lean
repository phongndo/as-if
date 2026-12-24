import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Round
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/round.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_to_fix_defined (hi : W64) (lo : W64) : Bool :=
  let u : W64 := hi
  let b : W64 := (u >>> 52)
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let s : W64 := (dmul lo ((0x86f#64 - b) <<< 52))
  (cond (dlt (dabs s) 0x43e0000000000000#64) ((fitsI64 s)) true) &&
  let t : W64 := (cond (dlt (dabs s) 0x43e0000000000000#64) (d2i64 s) 0#64)
  let v : W128 := (((BitVec.setWidth 128 m) <<< 61) + (BitVec.signExtend 128 t))
  (!(BitVec.ssubOverflow (BitVec.setWidth 32 b) 0x470#32))

def asif_m64_halves_defined (v : W128) (e : W) : Bool :=
  ((BitVec.setWidth 64 (v >>> 64)) != 0#64) &&
  (!(BitVec.ssubOverflow 128#32 (clzll (BitVec.setWidth 64 (v >>> 64))))) &&
  let n : W := (128#32 - (clzll (BitVec.setWidth 64 (v >>> 64))))
  (!(BitVec.saddOverflow e n)) &&
  (!(BitVec.saddOverflow (e + n) 1021#32)) &&
  let b : W := ((e + n) + 1021#32)
  (!(BitVec.ssubOverflow n 54#32)) &&
  let s : W := (n - 54#32)
  (cond (BitVec.slt b 0#32)
      ((!(BitVec.ssubOverflow s b)))
      (true)) &&
  let (s, b) :=
    cond (BitVec.slt b 0#32)
      (let s := (s - b)
      let b := 0#32
      (s, b))
      ((s, b))
  (cond (BitVec.slt 127#32 s) true ((Nat.blt s.toNat 128)))

def asif_m64_nearest_defined (v : W128) (e : W) : Bool :=
  (asif_m64_halves_defined v e)

def asif_m64_mid_defined (c : W64) : Bool :=
  let b : W := (BitVec.setWidth 32 (c >>> 52))
  let f : W64 := (c &&& 0xfffffffffffff#64)
  let m : W64 := ((2#64 * (cond (b == 0#32) f (f ||| 0x10000000000000#64))) + 1#64)
  (m != 0#64) &&
  let z : W := (clzll m)
  (Nat.blt z.toNat 64) &&
  (!(BitVec.ssubOverflow (cond (b == 0#32) 1#32 b) 0x434#32)) &&
  (!(BitVec.ssubOverflow ((cond (b == 0#32) 1#32 b) - 0x434#32) z))

end AsIf.Math64
