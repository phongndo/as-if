import AsIf.MathCore.J0Main

/-!
`j0f` at the one input from 8 on, `0x4ba332e9` (`x = 21390802`), where the pair of the code before the last scaling is near `2^-37`, below the
`2^-35` that `sameR` needs (`90 ≤ n`). The value is `2.2899447...e-15`, a quarter of an ulp from the result `0x27250206`. `sameT` is `sameR`
with `64 ≤ n`; the error of the exact value, `2^34*2^49` in units of `2^-149`, is still far below the cell `2^n`.
-/

namespace AsIf.J0
open MathCore EFT.Lane Alg Erf BesselI BesselJ BesselJ.Run
open Sweep (forceNat)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- `sameR` with the lower bound `64 ≤ n` in place of `90 ≤ n`. -/
noncomputable def sameT (z a : Int) : Bool :=
  forceNat z.natAbs fun v => forceNat a.natAbs fun b => and (decide (0 ≤ z*a))
  (forceNat (Nat.sub (length v) 24) fun n => forceNat (Nat.div (Nat.add (Nat.div v (Nat.pow 2 n)) 1) 2) fun q =>
  and (and (Nat.ble 64 n) (Nat.ble n 150))
  (forceNat (Nat.mul (Nat.sub (Nat.mul 2 q) 1) (Nat.pow 2 n)) fun lo => forceNat (Nat.mul (Nat.add (Nat.mul 2 q) 1) (Nat.pow 2 n)) fun hi =>
  forceNat (Nat.mul (Nat.sub b (2^34)) (2^49)) fun b0 => forceNat (Nat.mul (Nat.add b (2^34)) (2^49)) fun b1 =>
  and (and (and (Nat.blt lo v) (Nat.blt v hi)) (and (Nat.blt lo b0) (Nat.blt b1 hi)))
    (and (and (Nat.ble (Nat.pow 2 (Nat.add n 24)) v) (Nat.ble (Nat.pow 2 (Nat.add n 24)) b0))
      (and (Nat.ble v (Nat.pow 2 (Nat.add n 25))) (Nat.ble b1 (Nat.pow 2 (Nat.add n 25)))))))

/-- `hardR` with `sameT`. -/
noncomputable def hardT (second shift : Bool) (X : Exact) (e m : Nat) (w : W) : Bool :=
  forceNat (halfExpo (BitVec.ofNat 32 ((e+129)*2^23 + m))).toNat fun k => and (decide (finite w))
    (forceInt (val w*((2^k : Nat) : Int)) fun t =>
      exactF (second == shift) X e m fun a => sameT t (cond (second && shift) (-a) a))

/-- The input is `m*2^(e-20)` with `e = 21`, `m = 10695401`. -/
theorem tiny_word : BitVec.ofNat 32 ((21+129)*2^23 + 10695401) = 0x4ba332e9#32 := by decide

/-- The code returns `0x27250206` there. -/
theorem tiny_code : farN false 0 0x4ba332e9#32 = 0x27250206#32 := by decide +kernel

/-- The exact value rounds to it. -/
theorem tiny_exact : hardT false false exact0 21 10695401 0x27250206#32 = true := by decide +kernel

/-- `sameR` does not clear it. -/
theorem tiny_not_hardR : hardR false false exact0 21 10695401 0x27250206#32 = false := by decide +kernel

end AsIf.J0
