import AsIf.MathCore.SoftplusModel

/-!
The function `log (cosh x)` as a maker. From `2^-8` on it is `x - ln 2 + log (1 + e^(-2x))`; below it is a series in `x^2`,
relative to the power of 2 in `x^2`.
-/

namespace AsIf.Logcosh
open Packed Poly Sweep Cell MathCore Grid Sigmoid1 Softplus

/-- `1/2 - q/12 + q^2/45 - 17*q^3/2520 + ...`, in units of `2^-100`. -/
def coeffs : List Int := [
  633825300114114700748351602688, -105637550019019116791391933782,
  28170013338405097811037849008, -8551611192015833264065061307,
  2772287026954152482991026410, -936290486620390696845942938]

/-- Horner's scheme. -/
noncomputable def series (R n : Nat) (q : Near) : List Int → (Near → Bool) → Bool
  | [], f => f ⟨[], 0⟩
  | c::l, f => series R n q l fun p => q.mul R n p fun p => Near.hold ⟨addP [c] p.p, p.e + 1⟩ f

/-- For `2^-h ≤ x < 2^(1-h)`: with `w = 2^h*x`, the value is `2^(-2h)*w^2*(1/2 - x^2/12 + ...)`. -/
noncomputable def smallAt (n h : Nat) : Make := fun R z f =>
  Near.hold ⟨[z*((2^(20+h) : Nat) : Int), ((2^(100+h) : Nat) : Int)], 0⟩ fun w => w.mul R n w fun s =>
  Near.hold (shift (-((2*h : Nat) : Int)) s) fun q => forceNat (norm R q.p + q.e) fun b => Nat.ble b (2^94) &&
  series R n q coeffs fun p => s.mul R n p fun r =>
  Near.hold ⟨r.p, r.e + ((norm R s.p + s.e)*b^6/2^600 + 1)⟩ fun r => f r (-((2*h : Nat) : Int))

/-- `d` and `l` are the numbers of terms of the exponential and of the logarithm. -/
noncomputable def wideAt (n d l : Nat) : Make := fun R z f =>
  Near.exp R n d ⟨[-(z*((2^21 : Nat) : Int)), -((2^101 : Nat) : Int)], 0⟩ fun U k => decide (k ≤ 0) &&
    Near.hold (shift k U) fun u => Near.add (const ((2^100 : Nat) : Int)) u fun v => log R n l 0 v fun L =>
    Near.add ⟨[z*((2^20 : Nat) : Int) - ln2N, ((2^100 : Nat) : Int)], 2⟩ L fun F => f F 0

/-- The maker for inputs `s/2^g`. -/
noncomputable def makeAt (g n d l : Nat) : Make := cond (Nat.ble 32 g) (smallAt n (g-23)) (wideAt n d l)

end AsIf.Logcosh
