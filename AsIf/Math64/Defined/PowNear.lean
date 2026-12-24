import AsIf.Math64.DefinedC
import AsIf.Math64.Source.PowNear
import AsIf.Math64.Defined.PowfNear

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/pow_near.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_split64_defined (u : W64) : Bool :=
  let b : W64 := (u >>> 52)
  let f : W64 := (u &&& 0xfffffffffffff#64)
  cond (b == 0#64)
      (true)
      ((!(BitVec.ssubOverflow (BitVec.setWidth 32 b) 0x433#32)))

def asif_m64_pow_tie_defined (x : Sbinary) (minus : W) (y : Sbinary) (z : Sbinary) : Bool :=
  (x.m != 0#64) &&
  let tx : W := (ctzll x.m)
  (y.m != 0#64) &&
  let ty : W := (ctzll y.m)
  (Nat.blt tx.toNat 64) &&
  let a : W64 := (x.m >>> tx.toNat)
  (Nat.blt ty.toNat 64) &&
  let odd : W64 := (y.m >>> ty.toNat)
  (!(BitVec.saddOverflow x.e tx)) &&
  let b : W := (x.e + tx)
  (!(BitVec.saddOverflow y.e ty)) &&
  let ey : W := (y.e + ty)
  cond ((BitVec.slt 10#32 ey) || (BitVec.slt ey (-10#32)))
      (true)
      ((cond (BitVec.slt 0#32 ey) ((Nat.blt ey.toNat 64)) true) &&
      let n : W64 := (cond (BitVec.slt 0#32 ey) (odd <<< ey.toNat) odd)
      (cond (BitVec.slt 0#32 ey) true ((!(BitVec.negOverflow ey)))) &&
      let r : W := (cond (BitVec.slt 0#32 ey) 0#32 (-ey))
      cond (BitVec.ult 0x433#64 n)
          (true)
          ((!(BitVec.smulOverflow (BitVec.signExtend 64 b) n)) &&
          let left : W64 := ((BitVec.signExtend 64 b) * n)
          (Nat.blt r.toNat 64) &&
          (Nat.blt (1 <<< r.toNat) (2^63)) &&
          (!(BitVec.smulOverflow (BitVec.signExtend 64 z.e) (1#64 <<< r.toNat))) &&
          let right : W64 := ((BitVec.signExtend 64 z.e) * (1#64 <<< r.toNat))
          (cond (minus != 0#32) ((!(BitVec.negOverflow left))) true) &&
          cond ((cond (minus != 0#32) (-left) left) != right)
              (true)
              (cond (a == 1#64)
                  (true)
                  (cond (((minus != 0#32) || (BitVec.ult 34#64 n)) || (BitVec.slt 5#32 r))
                      (true)
                      (let u : List W64 := (limbs 32)
                      let w : List W64 := (limbs 32)
                      (Nat.blt 0 u.length) &&
                      let u := set u 0#32 1#64
                      (Nat.blt 0 w.length) &&
                      let w := set w 0#32 1#64
                      loopD (fun k u =>
                          let i : Nat := k
                          let (_, u) := (asif_m64_mul_limb u 32 a)
                          u
                        ) (fun k u =>
                          let i : Nat := k
                          (asif_m64_mul_limb_defined u 32 a)
                        ) n.toNat u &&
                      let u := loop (fun k u =>
                          let i : Nat := k
                          let (_, u) := (asif_m64_mul_limb u 32 a)
                          u
                        ) n.toNat u
                      (Nat.blt r.toNat 64) &&
                      loopD (fun k w =>
                          let i : Nat := k
                          let (_, w) := (asif_m64_mul_limb w 32 z.m)
                          w
                        ) (fun k w =>
                          let i : Nat := k
                          (asif_m64_mul_limb_defined w 32 z.m)
                        ) (1#64 <<< r.toNat).toNat w &&
                      let w := loop (fun k w =>
                          let i : Nat := k
                          let (_, w) := (asif_m64_mul_limb w 32 z.m)
                          w
                        ) (1#64 <<< r.toNat).toNat w
                      let rest : W64 := 0#64
                      loopD (fun k rest =>
                          let i : Nat := k
                          let rest := (rest ||| ((nth u i) ^^^ (nth w i)))
                          rest
                        ) (fun k rest =>
                          let i : Nat := k
                          (Nat.blt i u.length) &&
                          (Nat.blt i w.length)
                        ) 32 rest)))))

def asif_m64_pow_near_defined (fuel : Nat) (c : W64) (ux : W64) (uy : W64) : Bool :=
  (asif_m64_split64_defined ux) &&
  let x : Sbinary := (asif_m64_split64 ux)
  (asif_m64_split64_defined (uy &&& 0x7fffffffffffffff#64)) &&
  let y : Sbinary := (asif_m64_split64 (uy &&& 0x7fffffffffffffff#64))
  (asif_m64_split64_defined c) &&
  let p : Sbinary := (asif_m64_split64 c)
  (!(BitVec.ssubOverflow p.e 1#32)) &&
  let z : Sbinary := (Sbinary.mk ((2#64 * p.m) + 1#64) (p.e - 1#32))
  let minus : W := (BitVec.setWidth 32 (uy >>> 63))
  (asif_m64_pow_tie_defined x minus y z) &&
  cond ((asif_m64_pow_tie x minus y z) != 0#32)
      (true)
      ((asif_m64_lead_defined x) &&
      let xl : Sbinary := (asif_m64_lead x)
      (asif_m64_lead_defined z) &&
      let zl : Sbinary := (asif_m64_lead z)
      (cond (BitVec.slt 0#32 y.e) ((Nat.blt y.e.toNat 64)) true) &&
      let m : W64 := (cond (BitVec.slt 0#32 y.e) (y.m <<< y.e.toNat) y.m)
      (cond (BitVec.slt 0#32 y.e) true ((!(BitVec.negOverflow y.e)))) &&
      let s : W := (cond (BitVec.slt 0#32 y.e) 0#32 (-y.e))
      (asif_m64_ln_side_defined fuel minus m s xl.m xl.e zl.m zl.e))

end AsIf.Math64
