import AsIf.Math64.C
import AsIf.Math64.Source.LnSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/powf_near.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

structure Sbinary where
  m : W64
  e : W
  deriving DecidableEq, Repr, Inhabited

def asif_m64_split32 (u : W) : Sbinary :=
  let b : W := (u >>> 23)
  let f : W := (u &&& 0x7fffff#32)
  cond (b == 0#32)
      ((Sbinary.mk (BitVec.setWidth 64 f) (-149#32)))
    <|
  (Sbinary.mk (BitVec.setWidth 64 (f ||| 0x800000#32)) (b - 150#32))

def asif_m64_lead (v : Sbinary) : Sbinary :=
  let z : W := (clzll v.m)
  (Sbinary.mk (v.m <<< (z - 6#32).toNat) ((v.e + 63#32) - z))

def asif_m64_powf_tie (x : Sbinary) (minus : W) (y : Sbinary) (z : Sbinary) : W :=
  let tx : W := (ctzll x.m)
  let ty : W := (ctzll y.m)
  let a : W64 := (x.m >>> tx.toNat)
  let odd : W64 := (y.m >>> ty.toNat)
  let b : W := (x.e + tx)
  let ey : W := (y.e + ty)
  cond ((BitVec.slt 8#32 ey) || (BitVec.slt ey (-7#32)))
      (0#32)
    <|
  let n : W64 := (cond (BitVec.slt 0#32 ey) (odd <<< ey.toNat) odd)
  let r : W := (cond (BitVec.slt 0#32 ey) 0#32 (-ey))
  let left : W64 := ((BitVec.signExtend 64 b) * n)
  let right : W64 := ((BitVec.signExtend 64 z.e) * (1#64 <<< r.toNat))
  cond ((cond (minus != 0#32) (-left) left) != right)
      (0#32)
    <|
  cond (a == 1#64)
      ((bit (z.m == 1#64)))
    <|
  cond (((minus != 0#32) || (BitVec.ult 16#64 n)) || (BitVec.slt 3#32 r))
      (0#32)
    <|
  let u : List W64 := (limbs 8)
  let w : List W64 := (limbs 8)
  let u := set u 0#32 1#64
  let w := set w 0#32 1#64
  let u := loop (fun k u =>
      let i : Nat := k
      let (_, u) := (asif_m64_mul_limb u 8 a)
      u
    ) n.toNat u
  let w := loop (fun k w =>
      let i : Nat := k
      let (_, w) := (asif_m64_mul_limb w 8 z.m)
      w
    ) (1#64 <<< r.toNat).toNat w
  let rest : W64 := 0#64
  let rest := loop (fun k rest =>
      let i : Nat := k
      let rest := (rest ||| ((nth u i) ^^^ (nth w i)))
      rest
    ) 8 rest
  (bit (rest == 0#64))

def asif_m64_powf_near (fuel : Nat) (c : W) (ux : W) (uy : W) : Option (W) :=
  let x : Sbinary := (asif_m64_split32 ux)
  let y : Sbinary := (asif_m64_split32 (uy &&& 0x7fffffff#32))
  cond (BitVec.slt 40#32 y.e)
      (some c)
    <|
  let p : Sbinary := (asif_m64_split32 c)
  let z : Sbinary := (Sbinary.mk ((2#64 * p.m) + 1#64) (p.e - 1#32))
  let minus : W := (uy >>> 31)
  cond ((asif_m64_powf_tie x minus y z) != 0#32)
      (some (c + (c &&& 1#32)))
    <|
  let xl : Sbinary := (asif_m64_lead x)
  let zl : Sbinary := (asif_m64_lead z)
  let m : W64 := (cond (BitVec.slt 0#32 y.e) (y.m <<< y.e.toNat) y.m)
  let s : W := (cond (BitVec.slt 0#32 y.e) 0#32 (-y.e))
  match (asif_m64_ln_side fuel minus m s xl.m xl.e zl.m zl.e) with
  | none => none
  | some above =>
    some (c + above)

end AsIf.Math64
