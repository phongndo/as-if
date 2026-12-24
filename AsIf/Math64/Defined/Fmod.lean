import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Fmod
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/fmod.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_wide_mod_defined (m : W64) (s : W64) (n : W64) : Bool :=
  cond (BitVec.ult s 12#64)
      ((Nat.blt s.toNat 64) &&
      (n != 0#64))
      ((Nat.blt s.toNat 128) &&
      ((BitVec.setWidth 128 n) != 0#128))

def asif_m64_exact_code_defined (m : W64) (j : W64) : Bool :=
  (m != 0#64) &&
  let z : W64 := ((BitVec.signExtend 64 (clzll m)) - 11#64)
  cond (BitVec.ult j z)
      ((Nat.blt j.toNat 64))
      ((Nat.blt z.toNat 64))

def as_if_fmod_cr_defined (x : W64) (y : W64) : Bool :=
  let a : W64 := (x &&& 0x7fffffffffffffff#64)
  let b : W64 := (y &&& 0x7fffffffffffffff#64)
  cond ((BitVec.ult a b) && (BitVec.ule b 0x7ff0000000000000#64))
      (true)
      (cond (((BitVec.ule 0x7ff0000000000000#64 a) || (BitVec.ult 0x7ff0000000000000#64 b)) || (b == 0#64))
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
          let whole : W := (BitVec.setWidth 32 (udiv d 64#64))
          loopD (fun k m =>
              let s : W := BitVec.ofNat 32 k
              let m := (asif_m64_wide_mod m 64#64 n)
              m
            ) (fun k m =>
              let s : W := BitVec.ofNat 32 k
              (asif_m64_wide_mod_defined m 64#64 n)
            ) (steps 0#32 whole) m &&
          let m := loop (fun k m =>
              let s : W := BitVec.ofNat 32 k
              let m := (asif_m64_wide_mod m 64#64 n)
              m
            ) (steps 0#32 whole) m
          (asif_m64_wide_mod_defined m (urem d 64#64) n) &&
          let m := (asif_m64_wide_mod m (urem d 64#64) n)
          let sign : W64 := (x &&& 0x8000000000000000#64)
          cond (m == 0#64)
              (true)
              ((asif_m64_exact_code_defined m j))))

end AsIf.Math64
