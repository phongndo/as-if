import AsIf.MathCore.E1Const

/-! The starting values of the walks for `E_1`, from the convergents of `e^x*E_1(x)`. Written by a script. -/

namespace AsIf.E1
open Program (forceNat)
open EFT.Lane (forceInt)

/-- Two neighbouring convergents at `A/2^s`, scaled to integers, `m` steps further. -/
noncomputable def convs (A s : Nat) : Nat → Nat → Int → Int → Int → Int → (Int → Int → Bool) → Bool
  | 0, _, _, b, _, d, k => k b d
  | m+1, i, a, b, c, d, k => forceNat (i+1) fun j => forceNat (A + (2*j+1)*2^s) fun u => forceNat (j*j*2^(2*s)) fun v =>
      forceInt ((u:Int)*b - (v:Int)*a) fun b' => forceInt ((u:Int)*d - (v:Int)*c) fun d' => convs A s m j b b' d d' k

/-- `lo/2^k ≤ G(A/2^s) ≤ (lo+1)/2^k + 2^-j`. -/
noncomputable def gOk (A s n lo k j : Nat) : Bool :=
  convs A s n 0 0 ((2^s : Nat) : Int) 1 ((A + 2^s : Nat) : Int) fun b d => factN (n+1) 1 fun f =>
    decide ((lo:Int)*d ≤ b*((2^k : Nat) : Int)) && (decide (b*((2^k : Nat) : Int) ≤ ((lo+1 : Nat) : Int)*d) &&
      (Nat.blt 0 A && decide (((f^2*2^((2*(n+1)+1)*s + j) : Nat) : Int) ≤ (A:Int)*(d*d))))

/-- `2^100*G(100)`. -/
def g100 : Nat := 12552203083202397184447496826
theorem g100_ok : gOk 100 0 40 g100 100 100 = true := by decide +kernel

/-- `2^330*e^-100/100` and `2^330*E_1(100)`. -/
def f100 : Nat := 813673887479944394786482104561795032422569986367642665
def y100 : Nat := 805695187404810531599961341144962559244990450887595306

/-- `E_1(x)` is close to 9/64 at `x = xe/2^60`. -/
def xe : Nat := 1470948471638360081
/-- `2^90*G(x)` at this place. -/
def gxe : Nat := 623525670176845852131217358
theorem gxe_ok : gOk xe 60 160 gxe 90 73 = true := by decide +kernel

/-- `2^240*e^-x` at this place. -/
def ee : Nat := 493295060466995475206978934022265729523774290940877168899577803771150336

end AsIf.E1
