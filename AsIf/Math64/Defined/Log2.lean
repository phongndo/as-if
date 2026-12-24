import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Log2
import AsIf.Math64.Defined.LogRound

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/log2.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_log2_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let u : W64 := x
  cond (BitVec.ule 0x7fefffffffffffff#64 (u - 1#64))
      (true)
      ((asif_m64_normalize_defined u) &&
      let n : Sscaled := (asif_m64_normalize u)
      cond (n.m == 0x10000000000000#64)
          (true)
          ((asif_m64_ln_defined n) &&
          let y : Sdd := (asif_m64_ln n)
          let z : Sdd := (asif_m64_two_prod y.hi 0x3ff71547652b82fe#64)
          let lo : W64 := (dfma y.hi 0x3c7777d0ffda0d24#64 (dfma y.lo 0x3ff71547652b82fe#64 z.lo))
          let d : W64 := (dmul (dabs z.hi) 0x3bf0000000000000#64)
          let d :=
            cond (dlt 0x3b90000000000000#64 d)
              (let d := 0x3b90000000000000#64
              d)
              (d)
          let r : W64 := (dadd z.hi (dsub lo d))
          cond (deq r (dadd z.hi (dadd lo d)))
              (true)
              ((asif_m64_log_exact_defined fuel z.hi lo n 0x200000000000000#64 1#32))))

end AsIf.Math64
