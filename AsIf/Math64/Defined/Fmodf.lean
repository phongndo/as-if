import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Fmodf
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/fmodf.h`. Do not edit.

A `double` outside the range of `float` rounds as in Annex F of C11.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_shift_mod_defined (m : W64) (s : W) (n : W64) : Bool :=
  (Nat.blt s.toNat 64) &&
  (n != 0#64)

def as_if_fmodf_cr_defined (x : W) (y : W) : Bool :=
  let a : W := (x &&& 0x7fffffff#32)
  let b : W := (y &&& 0x7fffffff#32)
  cond ((BitVec.ult a b) && (BitVec.ule b 0x7f800000#32))
      (true)
      (cond (((BitVec.ule 0x7f800000#32 a) || (BitVec.ult 0x7f800000#32 b)) || (b == 0#32))
          (true)
          (let i : W := (a >>> 23)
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
          loopD (fun k m =>
              let s : W := BitVec.ofNat 32 k
              let m := (asif_m64_shift_mod m 40#32 n)
              m
            ) (fun k m =>
              let s : W := BitVec.ofNat 32 k
              (asif_m64_shift_mod_defined m 40#32 n)
            ) (steps 0#32 whole) m &&
          let m := loop (fun k m =>
              let s : W := BitVec.ofNat 32 k
              let m := (asif_m64_shift_mod m 40#32 n)
              m
            ) (steps 0#32 whole) m
          (asif_m64_shift_mod_defined m (urem k 40#32) n)))

end AsIf.Math64
