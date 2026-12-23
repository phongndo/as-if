import AsIf.MathCore.SoftplusModel
import AsIf.MathCore.ErfcfMills

/-!
Makers (`Sigmoid1Model.lean`) for the logarithms of `erfc` and of the normal distribution. Up to 10 the tail of the Gaussian is
a polynomial around a point `i/32` of the tables in `ErfcfTable.lean`. From there on it is the asymptotic series. Very small and
very large arguments are `2^j*X` for `1 ≤ X < 2`, and `X` is the argument of the maker.
-/

namespace AsIf.Logerfc
open Packed Poly Sweep Cell MathCore Grid Sigmoid1
open AsIf.Mills (tailI gaussAt limOf)
set_option exponentiation.threshold 6000

/-- The value times `a/c`. The bound grows by `x` units. -/
noncomputable def times (a c x : Nat) (t : Near) (f : Near → Bool) : Bool :=
  Near.hold ⟨divP c (scaleP (a : Int) t.p), t.e*a/c + 2 + t.p.length + x⟩ f

/-- A polynomial with coefficients in units of `2^-110`, at `t`. -/
noncomputable def polyAt (R n : Nat) (t : Near) : List Int → (Near → Bool) → Bool
  | [], f => f ⟨[], 0⟩
  | c::l, f => polyAt R n t l fun u => t.mul R n u fun u =>
    Near.hold ⟨addP [c/((2^10 : Nat) : Int)] u.p, u.e + 1⟩ f

/-- The logarithm of a value of any size. -/
noncomputable def logAt (R n l : Nat) (t : Near) (f : Near → Bool) : Bool :=
  forceNat (100 - level (t.p.headD 0).toNat 110) fun c => Softplus.log R n l c t f

/-- `(∫_x^∞ exp(-c*t^2/2) dt)/exp(-c*(i/32)^2/2)` for the point `i/32` next to `x`, as far as the polynomial goes. -/
noncomputable def cellAt (c R n : Nat) (z : Int) (f : Near → Nat → Bool) : Bool :=
  forceNat ((2*z + ((2^75 : Nat) : Int))/((2^76 : Nat) : Int)).toNat fun i => Nat.ble i (limOf c) &&
  Near.hold ⟨[(z - ((i*2^75 : Nat) : Int))*((2^25 : Nat) : Int), ((2^105 : Nat) : Int)], 0⟩ fun t =>
  Nat.ble (norm R t.p) (2^100) && tailI c i fun T => polyAt R n t T fun v => f v i

/-- `-log(q*∫_x^∞ exp(-c*t^2/2) dt)` for `q = K/2^98`. -/
noncomputable def fallAt (c K n l : Nat) : Make := fun R z f =>
  cellAt c R n z fun v i => times K (2^98) (2^17) v fun w => logAt R n l w fun L =>
  Near.hold ⟨addP [((c*i^2*2^89 : Nat) : Int)] (scaleP (-1) L.p), L.e⟩ fun F => f F 0

/-- `q*∫_x^∞ exp(-c*t^2/2) dt` as `2^-e` times a value. -/
noncomputable def massAt (c K R n : Nat) (z : Int) (f : Near → Nat → Bool) : Bool :=
  cellAt c R n z fun v i => forceNat (K*(gaussAt c i).1) fun A => times A (2^208) (2^23) v fun w =>
  forceNat (gaussAt c i).2 fun e => f w e

/-- `log(2 - q*∫_x^∞ exp(-t^2) dt)`. -/
noncomputable def riseAt (K n l : Nat) : Make := fun R z f =>
  massAt 2 K R n z fun w e => times 1 (2^e) 0 w fun u => Near.sub (const ((2^101 : Nat) : Int)) u fun v =>
  logAt R n l v fun L => f L 0

/-- `1/(j+1)` in units of `2^-110`. -/
def inverses : List Int := (List.range 9).map fun j => ((2^110/(j+1) : Nat) : Int)

/-- `-log(1 - q*∫_x^∞ exp(-t^2/2) dt)`. Small values are taken relative to `2^-e`. -/
noncomputable def lossAt (K n l : Nat) : Make := fun R z f =>
  massAt 1 K R n z fun w e => times 1 (2^e) 0 w fun u =>
  cond (Nat.blt e 12)
    (Near.sub (const ((2^100 : Nat) : Int)) u fun v => logAt R n l v fun L =>
      Near.hold ⟨scaleP (-1) L.p, L.e⟩ fun L => f L 0)
    (Nat.ble (norm R u.p + u.e) (2^89) && polyAt R n u inverses fun S => Near.hold ⟨S.p, S.e + 16⟩ fun S =>
      w.mul R n S fun r => f r (-(e : Int)))

/-- `1 - w + 3*w^2 - 15*w^3 + ...` in units of `2^-110`. -/
def asymptotic : List Int := [1, -1, 3, -15, 105, -945, 10395, -135135, 2027025, -34459425, 654729075, -13749310575].map
  fun a => a*((2^110 : Nat) : Int)

/-- `-log(q*∫_x^∞ exp(-c*t^2/2) dt)/2^(2k)` at `x = 2^k*X`, for `Q/2^100 = c/q`. The bound for the first omitted term is
`e` units. -/
noncomputable def farAt (c Q e k n l : Nat) : Make := fun R z f =>
  (argumentAt z).mul R n (argumentAt z) fun s => times (c*2^(2*k)) 1 0 s fun t =>
  Near.div R n (const ((2^100 : Nat) : Int)) t fun w => forceNat (norm R w.p + w.e) fun m =>
  Nat.ble (m^12*316234143225) (e*2^1100) && Nat.ble m (2^100) && polyAt R n w asymptotic fun S =>
  Near.hold ⟨S.p, S.e + e⟩ fun S => logAt R n l S fun A =>
  times Q (2^102) 8 (argumentAt z) fun y => logAt R n l y fun B => Near.sub B A fun u =>
  Near.add u ⟨[(((k+2)*ln2N : Nat) : Int)], 2*(k+2)⟩ fun u => times 1 (2^(2*k)) 0 u fun u =>
  times c 2 0 s fun h => Near.add h u fun F => f F (((2*k : Nat)) : Int)

/-- `±log(1 ∓ erf x)*2^j = K/2^98*X ± (K/2^98)^2/2*X^2/2^j ± ...` at `x = X/2^j`, for a positive `x` (the upper sign) and a negative
one. The result has `n` coefficients, because the lanes of a sweep need four and a single input needs one. -/
noncomputable def tinyAt (neg : Bool) (K j n : Nat) : Make := fun R z f =>
  (argumentAt z).mul R n (const ((2^100 : Nat) : Int)) fun x => x.mul R n x fun s => times K (2^98) 32 x fun a =>
  times (K^2) (2^(197+j)) 64 s fun b => cond neg (a.sub b) (a.add b) fun v =>
  Near.hold ⟨addP v.p (List.replicate n 0), v.e + 2^(102-2*j)⟩ fun v => f v (-(j : Int))

end AsIf.Logerfc
