import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Pow
import AsIf.Math64.Defined.PowCore
import AsIf.Math64.Defined.PowNear

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/pow.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_parity64_defined (u : W64) : Bool :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  cond (BitVec.ult e 1023#32)
      (true)
      (cond (BitVec.ult 0x433#32 e)
          (true)
          (let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
          let s : W := (0x433#32 - e)
          (Nat.blt s.toNat 64) &&
          cond ((m &&& ((1#64 <<< s.toNat) - 1#64)) != 0#64)
              (true)
              ((Nat.blt s.toNat 64))))

def as_if_pow_cr_defined (fuel : Nat) (x : W64) (y : W64) : Bool :=
  let ux : W64 := x
  let uy : W64 := y
  let ax : W64 := (ux &&& 0x7fffffffffffffff#64)
  let ay : W64 := (uy &&& 0x7fffffffffffffff#64)
  cond ((ay == 0#64) || (ux == 0x3ff0000000000000#64))
      (true)
      (cond ((BitVec.ult 0x7ff0000000000000#64 ax) || (BitVec.ult 0x7ff0000000000000#64 ay))
          (true)
          ((asif_m64_parity64_defined ay) &&
          let p : W := (asif_m64_parity64 ay)
          let sign : W64 := (cond (p == 1#32) (ux &&& 0x8000000000000000#64) 0#64)
          cond ((ax == 0x3ff0000000000000#64) && (p != 0#32))
              (true)
              (cond (((ax == 0#64) || (ax == 0x7ff0000000000000#64)) || (BitVec.ule 0x43f0000000000000#64 ay))
                  (true)
                  (cond ((ux != ax) && (p == 0#32))
                      (true)
                      (cond (BitVec.ult ay 0x3bf0000000000000#64)
                          (true)
                          ((asif_m64_normalize_defined ax) &&
                          (asif_m64_pow_ln_defined (asif_m64_normalize ax)) &&
                          let t : Sdd := (asif_m64_dd_mul_d (asif_m64_pow_ln (asif_m64_normalize ax)) y)
                          cond (dlt 0x40862e6666666666#64 t.hi)
                              (true)
                              (cond (dlt t.hi (dneg 0x408749999999999a#64))
                                  (true)
                                  ((asif_m64_pow_exp_defined t) &&
                                  let g : Sguess := (asif_m64_pow_exp t)
                                  cond (g.sure != 0#32)
                                      (true)
                                      ((asif_m64_pow_near_defined fuel g.c ax uy))))))))))

end AsIf.Math64
