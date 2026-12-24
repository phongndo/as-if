import AsIf.Math64.C
import AsIf.Math64.Source.PowfNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/pow_near.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_split64 (u : W64) : Sbinary :=
  let b : W64 := (u >>> 52)
  let f : W64 := (u &&& 0xfffffffffffff#64)
  cond (b == 0#64)
      ((Sbinary.mk f (-0x432#32)))
    <|
  (Sbinary.mk (f ||| 0x10000000000000#64) ((BitVec.setWidth 32 b) - 0x433#32))

def asif_m64_pow_tie (x : Sbinary) (minus : W) (y : Sbinary) (z : Sbinary) : W :=
  let tx : W := (ctzll x.m)
  let ty : W := (ctzll y.m)
  let a : W64 := (x.m >>> tx.toNat)
  let odd : W64 := (y.m >>> ty.toNat)
  let b : W := (x.e + tx)
  let ey : W := (y.e + ty)
  cond ((BitVec.slt 10#32 ey) || (BitVec.slt ey (-10#32)))
      (0#32)
    <|
  let n : W64 := (cond (BitVec.slt 0#32 ey) (odd <<< ey.toNat) odd)
  let r : W := (cond (BitVec.slt 0#32 ey) 0#32 (-ey))
  cond (BitVec.ult 0x433#64 n)
      (0#32)
    <|
  let left : W64 := ((BitVec.signExtend 64 b) * n)
  let right : W64 := ((BitVec.signExtend 64 z.e) * (1#64 <<< r.toNat))
  cond ((cond (minus != 0#32) (-left) left) != right)
      (0#32)
    <|
  cond (a == 1#64)
      ((bit (z.m == 1#64)))
    <|
  cond (((minus != 0#32) || (BitVec.ult 34#64 n)) || (BitVec.slt 5#32 r))
      (0#32)
    <|
  let u : List W64 := (limbs 32)
  let w : List W64 := (limbs 32)
  let u := set u 0#32 1#64
  let w := set w 0#32 1#64
  let u := loop (fun k u =>
      let i : Nat := k
      let (_, u) := (asif_m64_mul_limb u 32 a)
      u
    ) n.toNat u
  let w := loop (fun k w =>
      let i : Nat := k
      let (_, w) := (asif_m64_mul_limb w 32 z.m)
      w
    ) (1#64 <<< r.toNat).toNat w
  let rest : W64 := 0#64
  let rest := loop (fun k rest =>
      let i : Nat := k
      let rest := (rest ||| ((nth u i) ^^^ (nth w i)))
      rest
    ) 32 rest
  (bit (rest == 0#64))

def asif_m64_pow_near (fuel : Nat) (c : W64) (ux : W64) (uy : W64) : Option (W64) :=
  let x : Sbinary := (asif_m64_split64 ux)
  let y : Sbinary := (asif_m64_split64 (uy &&& 0x7fffffffffffffff#64))
  let p : Sbinary := (asif_m64_split64 c)
  let z : Sbinary := (Sbinary.mk ((2#64 * p.m) + 1#64) (p.e - 1#32))
  let minus : W := (BitVec.setWidth 32 (uy >>> 63))
  cond ((asif_m64_pow_tie x minus y z) != 0#32)
      (some (c + (c &&& 1#64)))
    <|
  let xl : Sbinary := (asif_m64_lead x)
  let zl : Sbinary := (asif_m64_lead z)
  let m : W64 := (cond (BitVec.slt 0#32 y.e) (y.m <<< y.e.toNat) y.m)
  let s : W := (cond (BitVec.slt 0#32 y.e) 0#32 (-y.e))
  match (asif_m64_ln_side fuel minus m s xl.m xl.e zl.m zl.e) with
  | none => none
  | some above =>
    some (c + (BitVec.setWidth 64 above))

end AsIf.Math64
