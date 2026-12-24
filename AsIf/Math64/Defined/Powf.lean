import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Powf
import AsIf.Math64.Defined.ExpCore
import AsIf.Math64.Defined.LogCore
import AsIf.Math64.Defined.PowfNear

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/powf.h`. Do not edit.

A `double` outside the range of `float` rounds as in Annex F of C11.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_parity32_defined (u : W) : Bool :=
  let e : W := (u >>> 23)
  cond (BitVec.ult e 127#32)
      (true)
      (cond (BitVec.ult 150#32 e)
          (true)
          (let m : W := ((u &&& 0x7fffff#32) ||| 0x800000#32)
          let s : W := (150#32 - e)
          (Nat.blt s.toNat 32) &&
          cond ((m &&& ((1#32 <<< s.toNat) - 1#32)) != 0#32)
              (true)
              ((Nat.blt s.toNat 32))))

def asif_m64_widen32_defined (u : W) : Bool :=
  let v : W64 := (BitVec.setWidth 64 u)
  cond (BitVec.ule 0x800000#64 v)
      (true)
      ((v != 0#64) &&
      let z : W64 := (BitVec.signExtend 64 (clzll v))
      (Nat.blt (z - 11#64).toNat 64))

def asif_m64_exp_near_defined (t : W64) : Bool :=
  let k : W64 := (drint (dmul t 0x40671547652b82fe#64))
  let r : W64 := (dfma k (dneg 0x3f762e42fefa39ef#64) t)
  (fitsI32 k) &&
  let n : W := (d2i32 k)
  (asif_m64_exp_core_defined r 0x0000000000000000#64 (n &&& 127#32)) &&
  let p : Sdd := (asif_m64_exp_core r 0x0000000000000000#64 (n &&& 127#32))
  (!(BitVec.saddOverflow (n.sshiftRight 7) 1023#32))

def as_if_powf_cr_defined (fuel : Nat) (x : W) (y : W) : Bool :=
  let ux : W := x
  let uy : W := y
  let ax : W := (ux &&& 0x7fffffff#32)
  let ay : W := (uy &&& 0x7fffffff#32)
  cond ((ay == 0#32) || (ux == 0x3f800000#32))
      (true)
      (cond ((BitVec.ult 0x7f800000#32 ax) || (BitVec.ult 0x7f800000#32 ay))
          (true)
          ((asif_m64_parity32_defined ay) &&
          let p : W := (asif_m64_parity32 ay)
          let sign : W := (cond (p == 1#32) (ux &&& 0x80000000#32) 0#32)
          cond ((ax == 0x3f800000#32) && (p != 0#32))
              (true)
              (cond (((ax == 0#32) || (ax == 0x7f800000#32)) || (ay == 0x7f800000#32))
                  (true)
                  (cond ((ux != ax) && (p == 0#32))
                      (true)
                      ((asif_m64_widen32_defined ax) &&
                      (asif_m64_normalize_defined (asif_m64_widen32 ax)) &&
                      (asif_m64_ln_defined (asif_m64_normalize (asif_m64_widen32 ax))) &&
                      let l : Sdd := (asif_m64_ln (asif_m64_normalize (asif_m64_widen32 ax)))
                      let t : W64 := (dmul (f2d y) l.hi)
                      cond (dlt 0x4056400000000000#64 t)
                          (true)
                          (cond (dlt t (dneg 0x405a000000000000#64))
                              (true)
                              ((asif_m64_exp_near_defined t) &&
                              let d : W64 := (asif_m64_exp_near t)
                              let c : W := (d2f (dmul d 0x3feffffffffff800#64))
                              let h : W := (d2f (dmul d 0x3ff0000000000400#64))
                              cond (c == h)
                                  (true)
                                  ((asif_m64_powf_near_defined fuel c ax uy)))))))))

end AsIf.Math64
