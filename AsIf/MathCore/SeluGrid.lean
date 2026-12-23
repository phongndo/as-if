import AsIf.MathCore.Expm1Grid
import AsIf.MathCore.Exp2m1Grid
import AsIf.MathCore.SeluMain

/-!
The checks for `lambda*alpha*(1 - e^x)` at a negative input `x = s/2^g`. The sweeps use the constant rounded to
64 bits after the point, the checks of single inputs 101 bits.
-/

namespace AsIf.Selu
open MathCore EFT EFT.Lane Grid Hyp
open AsIf.Exp (cellOf inCell offset units)

/-- `lambda*alpha` in units of `2^-101` and of `2^-64`. -/
def sharp : Nat := 4457311369372063490525355871043
def coarse : Nat := 32431208596769018117

def sharpMix : Mix := ⟨-sharp, 0, sharp⟩
def mix : Mix := ⟨-coarse, 0, coarse⟩

/-- The Maclaurin polynomial at `s/2^g`, in units of `2^-(201+14*g)`, and its error. -/
def nearAt (g : Nat) (s : Int) : Int := Poly.eval (sharpMix.series g 0 inverse) s
def nearErr (g : Nat) (s : Int) : Int := ((sharp*s.natAbs^3*2^(37+11*g) + s.natAbs*2^(111+13*g) : Nat) : Int)

/-- The value from the cell `c` of `e^x`, in units of `2^-2057/10!`, and its error. -/
def farAt (g : Nat) (s c : Int) : Int := sharpMix.precise g s c
def farErr (c : Int) : Int := sharpMix.slack c + units 1967

/-- The conditions on the input. -/
def nearIn (g : Nat) (s : Int) : Bool := decide (s < 0) && decide (4*s.natAbs ≤ 2^g)
def farIn (g : Nat) (s c : Int) : Bool := decide (s < 0) && decide (s.natAbs ≤ 128*2^g) && decide (g ≤ 60) &&
  inCell (offset (2^100) g s c) && decide (-256 ≤ c/32) && decide (c/32 ≤ 255)

/-- The value at `s/2^g` lies strictly between the midpoints next to `y`. -/
def nearOk (g : Nat) (s : Int) (y : Nat) : Bool :=
  nearIn g s && decide (0 < y) && decide (y ≤ 0x7f800000) &&
  decide (((mid (y-1)*2^(51+14*g) : Nat) : Int) + nearErr g s < nearAt g s) &&
  decide (nearAt g s + nearErr g s < ((mid y*2^(51+14*g) : Nat) : Int))
def farOk (g : Nat) (s : Int) (y : Nat) : Bool :=
  let c := cellOf (2^100) g s
  farIn g s c && decide (0 < y) && decide (y ≤ 0x7f800000) &&
  decide ((mid (y-1) : Int)*units 1907 + farErr c < farAt g s c) &&
  decide (farAt g s c + farErr c < (mid y : Int)*units 1907)

def ok (g : Nat) (s : Int) (y : Nat) : Bool := cond (Nat.ble 29 g) (nearOk g s y) (farOk g s y)

/-- `2^K` is at most the value at `s/2^g`, and `2^(K+1)` is at least the value. -/
def nearLo (g : Nat) (s K : Int) : Bool := nearIn g s && decide (((2^(201+14*g+K).toNat : Nat) : Int) + nearErr g s ≤ nearAt g s)
def nearHi (g : Nat) (s K : Int) : Bool := nearIn g s && decide (nearAt g s + nearErr g s ≤ ((2^(202+14*g+K).toNat : Nat) : Int))
def farLo (g : Nat) (s K : Int) : Bool :=
  let c := cellOf (2^100) g s
  farIn g s c && decide (units (2057+K).toNat + farErr c ≤ farAt g s c)
def farHi (g : Nat) (s K : Int) : Bool :=
  let c := cellOf (2^100) g s
  farIn g s c && decide (farAt g s c + farErr c ≤ units (2058+K).toNat)

/-- The separation that the sweeps show, for the scale `g`. -/
def relOf (g : Nat) : Nat := if g = 29 then 264 else if g = 30 then 68 else if g = 31 then 43 else 40
def slopeOf (g : Nat) : Nat := 50 + 21*2^(24-g)

def patchFits (r : Patch) : Bool :=
  r.mix == mix && r.d == 1 && r.rel == relOf r.g*coarse && r.sound && decide (29 ≤ r.g) && decide (r.g ≤ 74) &&
  decide (-2^24 < r.lo) && decide (r.hi ≤ -2^23+1) && decide (-60 ≤ r.K - 64) &&
  nearHi r.g r.lo (r.K-64) && nearLo r.g (r.hi-1) (r.K-64)
def spanFits (r : Span) : Bool :=
  r.mix == mix && r.r1 == slopeOf r.g*coarse && r.r2 == 30*coarse && r.sound && decide (19 ≤ r.g) && decide (r.g ≤ 28) &&
  decide (-2^24 < r.lo) && decide (r.hi ≤ -2^23+1) && decide (-60 ≤ r.K - 64) && decide (r.g = 19 → -0xa00000 < r.lo) &&
  farHi r.g r.lo (r.K-64) && farLo r.g (r.hi-1) (r.K-64)

noncomputable abbrev points (g : Nat) (lo hi : Int) (skip : List Nat) (i n : Nat) : Bool :=
  Power.pointRange ok hardWords fast g lo hi skip i n

end AsIf.Selu
