import AsIf.Math64.C
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Source.PowerRound

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/exp10.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_exp10_cr (fuel : Nat) (x : W64) : Option (W64) :=
  cond (!((dle x 0x40734413509f79fe#64) && (dlt (dneg 0x4074400000000000#64) x)))
      (cond (dlt 0x0000000000000000#64 x)
          (some 0x7ff0000000000000#64)
        <|
      cond (dlt x 0x0000000000000000#64)
          (some 0x0000000000000000#64)
        <|
      some (dadd x x))
    <|
  cond (deq x 0x4037000000000000#64)
      (some 0x44b52d02c7e14af6#64)
    <|
  let k : W64 := (drint (dmul x 0x407a934f0979a371#64))
  let n : W := (d2i32 k)
  let d : W64 := (dsub x (dmul k 0x3f63441350a00000#64))
  let a : Sdd := (asif_m64_two_prod d 0x40026bb1bbb55516#64)
  let low : W64 := (dfma k 0x3d2348e4c44056f6#64 (dfma d (dneg 0x3caf48ad494ea3e9#64) a.lo))
  let r : Sdd := (asif_m64_fast_two_sum a.hi low)
  let p : Sdd := (asif_m64_exp_core r.hi r.lo (n &&& 127#32))
  (asif_m64_power_round fuel p (n.sshiftRight 7) x 0x280000000000000#64 3#32)

end AsIf.Math64
