import AsIf.MathCore.BesselITools

/-!
Integer polynomials for `e^(-x)*I_0 x` and `e^(-x)*I_1 x`: the power series up to 8, and Taylor
polynomials on eight cells in each binade from 8 to `2^39`. Every polynomial comes with the
residual of the differential equation. The real numbers are in `real/AsIfReal/BesselIScaled.lean`.
-/

namespace AsIf.BesselI
open Packed Poly Sweep MathCore EFT.Lane Erf
open Cell (forceInts forceInts_eq)
open Arc (evalI evalI_eq)
set_option exponentiation.threshold 6000

variable {α : Type}

/-! ### Up to 8 -/

/-- The coefficients of `Σ (-8)^k*(1*3*...*(2k-1))/(k!)^2*v^k` after the power `k`, from `c` at `k`. -/
noncomputable def serI : Nat → Nat → Int → (List Int → α) → α
  | 0, _, _, f => f []
  | n+1, k, c, f => forceInt (-(8*((2*k+1 : Nat):Int)*c)/(((k+1)*(k+1) : Nat):Int)) fun d => serI n (k+1) d fun l => f (d::l)

def ser : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | n+1, k, c => let d := -(8*((2*k+1 : Nat):Int)*c)/(((k+1)*(k+1) : Nat):Int); d :: ser n (k+1) d

theorem serI_eq (n k : Nat) (c : Int) (f : List Int → α) : serI n k c f = f (ser n k c) := by
  induction n generalizing k c f with
  | zero => rfl
  | succ n ih => simp only [serI, forceInt_eq, ih, ser]

/-- `e^(-8v)*I_0 (8v)` in units of `2^-130`, and `e^(-8v)*I_1 (8v)` in units of `2^-133`. -/
def nearW0 : List Int := 2^130 :: ser 106 0 (2^130)
def nearW1 : List Int := add (scale 8 nearW0) (der nearW0)

/-- `v*p'' + (16v+1)*p' + 8p`, from `p`, `p'` and `p''`. -/
def nearRes (p q r : List Int) : List Int := add (0::r) (add (scale 16 (0::q)) (add q (scale 8 p)))

noncomputable def nearResOk : Bool :=
  serI 106 0 (2^130) fun l => forceInts (2^130::l) fun p => forceInts (der p) fun q => forceInts (der q) fun r =>
  forceInts (nearRes p q r) fun s => match s with
    | [] => false
    | c::t => decide (c = 0) && totalN t 0 fun R => Nat.ble R (2^20)

/-! ### From 8 on -/

/-- The ratio of the Taylor coefficients at `k+1` and `k`, in units of `2^-128`, from the ratio `r` after it. The large
constants stay out of the recursive definitions, whose equations are checked by unfolding. -/
def ratNext (a z k : Nat) (r : Int) : Int :=
  -((z*(2*k+1)*2^256 : Nat):Int)/((((k+1)*(2*(k+1)+2*a*z)*2^128 : Nat):Int) + ((2*a*(k+2)*(k+1) : Nat):Int)*r)

/-- A recurrence that runs backwards from the power `k+n` to `k`. -/
noncomputable def backI (g : Nat → Int → Int) : Nat → Nat → (List Int → α) → α
  | 0, _, f => f []
  | n+1, k, f => backI g n (k+1) fun l => forceInt (g k (l.headD 0)) fun r => f (r::l)

def back (g : Nat → Int → Int) : Nat → Nat → List Int
  | 0, _ => []
  | n+1, k => g k ((back g n (k+1)).headD 0) :: back g n (k+1)

theorem backI_eq (g : Nat → Int → Int) (n k : Nat) (f : List Int → α) : backI g n k f = f (back g n k) := by
  induction n generalizing k f with
  | zero => rfl
  | succ n ih => simp only [backI, ih, forceInt_eq, back]

/-- The ratios of neighbouring Taylor coefficients from the power `k` on, by Miller's backward recurrence. No proof
depends on how good they are. -/
noncomputable def ratI (a z : Nat) : Nat → Nat → (List Int → α) → α := backI (ratNext a z)
def rat (a z : Nat) : Nat → Nat → List Int := back (ratNext a z)

theorem ratI_eq (a z n k : Nat) (f : List Int → α) : ratI a z n k f = f (rat a z n k) :=
  backI_eq (ratNext a z) n k f

/-- The products of `c` with the ratios. -/
noncomputable def chainI : Int → List Int → (List Int → α) → α
  | _, [], f => f []
  | c, r::l, f => forceInt (c*r/2^128) fun d => chainI d l fun m => f (d::m)

def chained : Int → List Int → List Int
  | _, [] => []
  | c, r::l => c*r/2^128 :: chained (c*r/2^128) l

theorem chainI_eq (c : Int) (l : List Int) (f : List Int → α) : chainI c l f = f (chained c l) := by
  induction l generalizing c f with
  | nil => rfl
  | cons r l ih => simp only [chainI, forceInt_eq, ih, chained]

/-- The power at which the backward recurrence starts. The other solution of the recurrence fades late for small `z`. -/
def startOf (z : Nat) : Nat := cond (Nat.ble z 8) 110 24

/-- `2^120*e^(-x)*I_0 x` for `x = z*(a+t)/2` and `|t| ≤ 1`, from the value `c` at `t = 0`. -/
def wide (a z : Nat) (c : Int) : List Int := c :: chained c ((rat a z (startOf z) 0).take 24)

noncomputable def wideI (a z : Nat) (c : Int) (f : List Int → α) : α :=
  ratI a z (startOf z) 0 fun l => forceInts (l.take 24) fun l => chainI c l fun m => f (c::m)

theorem wideI_eq (a z : Nat) (c : Int) (f : List Int → α) : wideI a z c f = f (wide a z c) := by
  simp only [wideI, ratI_eq, forceInts_eq, chainI_eq, wide]

/-- `2^120*z*e^(-x)*I_1 x`. -/
def wide1 (a z : Nat) (c : Int) : List Int := add (scale z (wide a z c)) (scale 2 (der (wide a z c)))

/-- `2(a+t)*p'' + 2p' + z*(2(a+t)*p' + p)`, from `p`, `p'` and `p''`. -/
def wideRes (a z : Nat) (p q r : List Int) : List Int :=
  add (scale 2 (add (times a r) q)) (scale z (add (scale 2 (times a q)) p))

/-- The cell `i` belongs to `x = z*(a+t)/2`. It starts at `wideAt i` and ends at `wideAt (i+1)`. -/
def wideA (i : Nat) : Nat := 17+2*(i%8)
def wideZ (i : Nat) : Nat := 2^(i/8)
def wideAt (i : Nat) : Nat := wideZ i*(8+i%8)

/-- The cells from left to right. `P` and `Q` are the values at the left end from the cell before, and `E` bounds
their errors. No error is above `2^26` units. -/
noncomputable def wides : Nat → List Int → Int → Int → Nat → Bool
  | _, [], _, _, _ => true
  | i, c::l, P, Q, E => forceNat (wideA i) fun a => forceNat (wideZ i) fun z => wideI a z c fun p =>
    forceInts (der p) fun q => forceInts (der q) fun r => forceInts (wideRes a z p q r) fun s => totalN s 0 fun R =>
    evalI p (-1) fun u => evalI q (-1) fun v =>
    forceNat (E + (P-u).natAbs + (Q-(u+2*v/z)).natAbs + R/(8*z) + 3) fun E => Nat.ble E (2^26) &&
    evalI p 1 fun P => evalI q 1 fun v => forceInt (P+2*v/z) fun Q => wides (i+1) l P Q E

end AsIf.BesselI
