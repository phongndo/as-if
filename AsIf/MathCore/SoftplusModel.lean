import AsIf.MathCore.Sigmoid1Main

/-!
Logarithms of the polynomials of `Sigmoid1Model.lean`, and the softplus as a maker.
-/

namespace AsIf.Softplus
open Packed Poly Sweep Cell MathCore Grid Sigmoid1
open AsIf.Exp2 (entry)

/-- The coefficients `(-1)^j*D/(j+1)` for `j < k`, the last one first. -/
def turns (D : Nat) : Nat → List Int
  | 0 => []
  | k+1 => (-1)^k*((D/(k+1) : Nat) : Int) :: turns D k

/-- `1 - w/2 + w^2/3 - ...` with `k` terms. -/
noncomputable def logSeries (R n : Nat) (w : Near) (k : Nat) (f : Near → Bool) : Bool :=
  packed R n w (turns (fact k) k) (fact k) f

/-- A trial: the last of 64 entries `2^(J/64)` whose product with `a` is below 2, in units of `2^-100`. -/
noncomputable def pick (a : Nat) : Nat → Nat → Nat
  | 0, J => J
  | k+1, J => cond (Nat.blt (a*entry (J+2^k)) (2^201)) (pick a k (J+2^k)) (pick a k J)

/-- The logarithm of a value near `[2^-c, 2^(1-c))`. The value is multiplied by `M/2^101`, about its reciprocal; the series
has `d` terms. -/
noncomputable def log (R n d c : Nat) (t : Near) (f : Near → Bool) : Bool :=
  forceNat ((t.p.headD 0).toNat*2^c) fun a => forceNat (pick a 6 0) fun J => Nat.blt J 64 &&
  forceNat (entry J*2^c) fun M =>
  Near.hold ⟨addP [-((2^100 : Nat) : Int)] (divP (2^101) (scaleP M t.p)), t.e*M/2^101 + 1 + t.p.length⟩ fun w =>
  forceNat (norm R w.p + w.e) fun s => Nat.ble s (2^99) &&
  logSeries R n w d fun u => w.mul R n u fun u =>
  Near.hold ⟨addP u.p [(64*(1 - (c : Int)) - J)*ln2N/64], u.e + (s^(d+1)*2/2^(100*d) + 1) + 2*c + 5⟩ f

/-- A model times `2^k` for `k ≤ 0`. -/
def shift (k : Int) (m : Near) : Near := ⟨divP (2^(-k).toNat) m.p, m.e/2^(-k).toNat + 1 + m.p.length⟩

/-- `log(1 + e^x)`: for `x ≥ 0` as `x + log(1 + e^-x)`; for `e^x < 2^-11` by the series, relative to the power of 2 in
`e^x`. `d` and `l` are the numbers of terms of the exponential and of the logarithm. -/
noncomputable def softplusAt (n d l : Nat) : Make := fun R z f =>
  cond (decide (z < 0))
    (Near.exp R n d (argumentAt z) fun U k => decide (k ≤ 0) &&
      Near.hold (shift k U) fun u =>
      cond (decide (-12 ≤ k))
        (Near.add (const ((2^100 : Nat) : Int)) u fun v => log R n l 0 v fun L => f L 0)
        (forceNat (norm R u.p + u.e) fun s => Nat.ble s (2^99) &&
          logSeries R n u 9 fun S => U.mul R n S fun r =>
          Near.hold ⟨r.p, r.e + (s^9*(norm R U.p + U.e)*2/2^900 + 1)⟩ fun r => f r k))
    (Near.exp R n d ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ fun U k => decide (k ≤ 0) &&
      Near.hold (shift k U) fun u => Near.add (const ((2^100 : Nat) : Int)) u fun v => log R n l 0 v fun L =>
      Near.add (argumentAt z) L fun F => f F 0)

end AsIf.Softplus
