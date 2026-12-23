import AsIf.MathCore.AtOverGrid
import AsIf.MathCore.AtanpiRuns

/-!
The sweeps of `1/2 ± arctan(x)/π`. The number `1/2` is an even multiple of the midpoint spacing, so the
sweeps are those of `arctan(x)/π` with the midpoints of the result. From `2^28` on the lower result is
`1/(π*x)`, and one sweep serves all exponents.
-/

namespace AsIf.CauchyCdf
open Packed Sweep Alg
open Atan (Run U value terms top bot)
open Atanpi (invPi)

set_option exponentiation.threshold 1100

/-- The sizes of a run, as in `Atan.Run.ok` without the binade of the results. The series of the arctangent
is also short enough when the input is large. -/
def sizes (u : Run) : Bool :=
  let B := 2^u.k; let C := u.const invPi; let p := top u.b; let q := bot u.b
  let S := q*q + p*u.X*(p*u.X); let Z := u.X + u.n*B
  Nat.ble (26+3*u.k+u.h) 200 && Nat.ble (2^23) u.X && Nat.ble u.X u.lo && Nat.ble u.hi Z &&
  Nat.ble (C*(p*B)^4*(p*Z)*q*(5*S^2) + C*(p*B)^5*q^5) (u.E*(5*S^5)) &&
  Nat.ble 1 C && Nat.ble C (2^118) && Nat.ble u.E C && Nat.ble u.E (2^90) && Nat.ble (powers B) (2^43) &&
  (Nat.ble C (13*2^52*powers B) || (Nat.ble (C*(p*Z)) (13*2^48*powers B*q) ||
    (Nat.blt q (p*u.X) && (Nat.ble (C*q) (12*2^48*powers B*(p*u.X)) && Nat.ble C (2^90*powers B))))) &&
  Nat.ble (4*u.margin) (2^(200-u.h)) && Nat.ble u.slack u.D && Nat.ble 25 u.h && Nat.ble u.h 100

/-- `arctan(x)/π` in units of `2^-200`. -/
def exact (b m : Nat) : Nat := Atan.exact invPi b m

/-- The error of the double word before the last rounding, for significands from `lo` up to `hi`, in units
of `2^-200`: from `8` on the lower tail has its own series. -/
def errAt (tail : Bool) (b lo hi : Nat) : Nat :=
  cond (tail && Nat.ble 130 b) (19*2^301/(2^b*lo) + 1) <|
  cond (Nat.ble b 122) (2^151 + 2^134 + 19*hi*2^(b+1)) <| cond (Nat.ble b 126) (5*2^151 + 12*hi*2^(b+1))
    (24*2^151 + 20*2^301/(2^b*lo) + 1)

/-- The lower results of a run lie in the binade of its midpoints. -/
def lowerFits (u : Run) : Bool :=
  Nat.ble (2^24*2^(200-u.h) + exact u.b (u.hi-1) + 2^100) (2^199) &&
    Nat.ble (2^199 + 2^100) (exact u.b u.lo + 2^25*2^(200-u.h))

/-! ### `1/(π*x)` -/

/-- Runs for `2^25/(π*m)`. The parts are those of `Atan.Run`, and `F` bounds the last coefficients. -/
structure Flat where
  h : Nat
  k : Nat
  X : Nat
  n : Nat
  lo : Nat
  hi : Nat
  D : Nat
  F : Nat
  skip : List Nat

def Flat.full (u : Flat) : Nat := 26+3*u.k+u.h
def Flat.num (u : Flat) : Nat := invPi/2^(200-u.full)*2^25

noncomputable def Flat.clear (s : Moments) (u : Flat) : Bool :=
  forceNat u.num fun A => sweep s (28+6*u.k) u.k (26+3*u.k) u.D (AtOver.coefTop A 1 u.F) u.n u.X 0 u.skip

theorem flat_cubic {u : Flat} (clear : u.clear (moments (28+6*u.k) u.k) = true) {m : Nat}
    (lo : u.X ≤ m) (hi : m < u.X + u.n*2^u.k) (hl : m ∉ u.skip) :
    ∃ Z c0 c1 c2 c3, u.X ≤ Z ∧ Z ≤ m ∧ m < Z + 2^u.k ∧ AtOver.Divided 1 Z u.num 0 0 0 c0 c1 c2 c3 ∧
      c3.natAbs ≤ u.F ∧ ∀ z : Int, z % 2 = 1 → u.D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)).natAbs := by
  simp only [Flat.clear, forceNat_eq] at clear
  have step : ∀ X g f, AtOver.coefTop u.num 1 u.F (2^(26+3*u.k+1)) X g f = true → ∃ c0 c1 c2 c3 g',
      (AtOver.Divided 1 X u.num 0 0 0 c0 c1 c2 c3 ∧ c3.natAbs ≤ u.F) ∧ f (residue (2^(26+3*u.k+1)) c0)
        (residue (2^(26+3*u.k+1)) c1) (residue (2^(26+3*u.k+1)) c2) (residue (2^(26+3*u.k+1)) c3) g' = true := by
    intro X g f h
    obtain ⟨c0, c1, c2, c3, q, b, h⟩ := AtOver.divide_spec h
    exact ⟨c0, c1, c2, c3, 0, ⟨q, b⟩, h⟩
  obtain ⟨Z, c0, c1, c2, c3, z1, z2, z3, ⟨q, b⟩, far⟩ := sweep_sound (moments_of _ _) step clear lo hi hl
  exact ⟨Z, c0, c1, c2, c3, z1, z2, z3, q, b, far⟩

/-- The distance from the midpoints in units of `2^-200`. -/
def Flat.unit (u : Flat) : Nat := 2^(200-u.full)
def Flat.slack (u : Flat) : Nat := powers (2^u.k) + u.F*(2^u.k)^4/u.lo + 2^26/u.lo + 2
def Flat.margin (u : Flat) : Nat := (u.D - u.slack)*u.unit

/-- `2^25/(π*m)` in units of `2^-200`. -/
def flat (m : Nat) : Nat := invPi*2^25/m

def Flat.ok (u : Flat) : Bool :=
  let Z := u.X + u.n*2^u.k
  Nat.ble u.full 100 && Nat.ble (2^23) u.X && Nat.ble u.X u.lo && Nat.ble u.hi Z && Nat.ble u.hi (2^24) &&
  Nat.ble (4*u.margin) (2^(200-u.h)) && Nat.ble u.slack u.D && Nat.ble 20 u.h && Nat.ble u.h 25 &&
  Nat.ble (powers (2^u.k)) (2^43)

/-- The results of a run lie in the binade of its midpoints. -/
def Flat.above (u : Flat) : Bool := Nat.ble (2^24*2^(200-u.h) + 2^160) (flat (u.hi-1))
def Flat.below (u : Flat) : Bool := Nat.ble (flat u.lo + 2^160) (2^25*2^(200-u.h))

/-- The error for exponent fields up to 249, and for those whose results are scaled in the last step. -/
def errFlat : Nat := 2^145
def errLast : Nat := 4*2^151
/-- The distance that keeps the first rounding of a scaled result on the side of the last. -/
def errPair : Nat := 56*2^151

end AsIf.CauchyCdf
