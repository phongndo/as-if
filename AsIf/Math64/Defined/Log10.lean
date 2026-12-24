import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Log10
import AsIf.Math64.Defined.LogRound

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/log10.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_log10_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let u : W64 := x
  cond (BitVec.ule 0x7fefffffffffffff#64 (u - 1#64))
      (true)
      (cond (u == 0x3ff0000000000000#64)
          (true)
          ((asif_m64_normalize_defined u) &&
          let n : Sscaled := (asif_m64_normalize u)
          (asif_m64_ln_defined n) &&
          let y : Sdd := (asif_m64_ln n)
          let z : Sdd := (asif_m64_two_prod y.hi 0x3fdbcb7b1526e50e#64)
          let lo : W64 := (dfma y.hi 0x3c695355baaafad3#64 (dfma y.lo 0x3fdbcb7b1526e50e#64 z.lo))
          let d : W64 := (dmul (dabs z.hi) 0x3bf0000000000000#64)
          let d :=
            cond (dlt 0x3b80000000000000#64 d)
              (let d := 0x3b80000000000000#64
              d)
              (d)
          let r : W64 := (dadd z.hi (dsub lo d))
          cond (deq r (dadd z.hi (dadd lo d)))
              (true)
              ((asif_m64_log_exact_defined fuel z.hi lo n 0x280000000000000#64 3#32))))

end AsIf.Math64
