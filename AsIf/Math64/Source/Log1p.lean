import AsIf.Math64.C
import AsIf.Math64.Source.Dd
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.HyperSide
import AsIf.Math64.Source.LogDd

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/log1p.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_log1p_ratio (x : W64) : Sdd :=
  let s : W64 := (dmul x x)
  let u : Sdd := (asif_m64_fast_two_sum 0x3ff0000000000000#64 (dneg (dmul x 0x3fe0000000000000#64)))
  (Sdd.mk u.hi (dfma s (asif_m64_ln_tail x s) u.lo))

def asif_m64_log1p_dd (x : W64) : Sdd :=
  cond (dlt (dabs x) 0x3f80000000000000#64)
      ((asif_m64_dd_norm (asif_m64_dd_mul_d (asif_m64_log1p_ratio x) x)))
    <|
  cond (dle 0x71f0000000000000#64 x)
      ((asif_m64_ln (asif_m64_normalize x)))
    <|
  (asif_m64_log_dd (asif_m64_two_sum 0x3ff0000000000000#64 x))

def asif_m64_log1p_guess (x : W64) : Sguess :=
  let p : Sdd := (asif_m64_log1p_dd x)
  let q : Sdd := (Sdd.mk (cond (dlt x 0x0000000000000000#64) (dneg p.hi) p.hi) (cond (dlt x 0x0000000000000000#64) (dneg p.lo) p.lo))
  (asif_m64_dd_near q (cond (dlt q.hi 0x3fd0000000000000#64) 64#32 69#32))

def asif_m64_log1p_near (fuel : Nat) (minus : W) (u : W64) (c : W64) : Option (W64) :=
  let y : Spoint := (asif_m64_mid c)
  let m : W64 := (((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< 11)
  match (asif_m64_hyper_above fuel (cond (minus == 0#32) 0#32 1#32) y.m (0#32 - y.e) m ((BitVec.setWidth 32 (u >>> 52)) - 0x43e#32)) with
  | none => none
  | some above =>
    some (cond (above == 0#32) (c + 1#64) c)

def as_if_log1p_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ult u 0x3c90000000000000#64)
      (some x)
    <|
  cond ((BitVec.ule 0x7ff0000000000000#64 u) || (BitVec.ule 0xbff0000000000000#64 w))
      (cond (w == 0x7ff0000000000000#64)
          (some x)
        <|
      cond (w == 0xbff0000000000000#64)
          (some 0xfff0000000000000#64)
        <|
      some 0x7ff8000000000000#64)
    <|
  let r : Sguess := (asif_m64_log1p_guess x)
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_log1p_near fuel (cond (sign == 0#64) 0#32 1#32) u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
