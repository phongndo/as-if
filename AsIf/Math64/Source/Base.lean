import AsIf.Math64.C

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/base.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

structure Sdd where
  hi : W64
  lo : W64
  deriving DecidableEq, Repr, Inhabited

def asif_m64_two_sum (a : W64) (b : W64) : Sdd :=
  let s : W64 := (dadd a b)
  let v : W64 := (dsub s a)
  let e : W64 := (dadd (dsub a (dsub s v)) (dsub b v))
  (Sdd.mk s e)

def asif_m64_fast_two_sum (a : W64) (b : W64) : Sdd :=
  let s : W64 := (dadd a b)
  let e : W64 := (dsub b (dsub s a))
  (Sdd.mk s e)

def asif_m64_two_prod (a : W64) (b : W64) : Sdd :=
  let p : W64 := (dmul a b)
  let e : W64 := (dfma a b (dneg p))
  (Sdd.mk p e)

end AsIf.Math64
