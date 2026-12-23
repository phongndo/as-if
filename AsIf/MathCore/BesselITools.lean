import AsIf.MathCore.ErffPoly

/-!
Integer polynomials for the modified Bessel functions: the power series, Taylor polynomials on
`[n, n+1]`, and polynomials in `1/x`, each with the residual of the differential equation. The
real numbers behind them are in `real/AsIfReal/BesselITools.lean`.
-/

namespace AsIf.BesselI
open Packed Poly Sweep MathCore EFT.Lane Erf
open Cell (moveI moveI_eq forceInts forceInts_eq)
open Arc (lineFrom evalI evalI_eq)
set_option exponentiation.threshold 6000

variable {α : Type}

/-! ### The power series -/

/-- The coefficients of `Σ 16^k*w^k/(k!*(k+n)!)` from `k` on, in units of `2^-130`. `d` is `k!*(k+n)!`. -/
def besFrom (n : Nat) : Nat → Nat → Nat → List Int
  | 0, _, _ => []
  | N+1, k, d => ((2^(130+4*k)/d : Nat) : Int) :: besFrom n N (k+1) (d*((k+1)*(k+1+n)))

/-- `I_0 (8*v) = p(v^2)` and `I_1 (8*v) = 4*v*p(v^2)`. -/
def besList (n : Nat) : List Int := besFrom n 36 0 1

/-- The coefficients of `p(x^2)`. -/
def even : List Int → List Int
  | [] => []
  | a::l => a::0::even l

/-! ### Derivatives and residuals -/

/-- The coefficients of the derivative, when the list starts at the power `k`. -/
def derFrom : Nat → List Int → List Int
  | _, [] => []
  | k, a::l => (k:Int)*a :: derFrom (k+1) l

def der : List Int → List Int
  | [] => []
  | _::l => derFrom 1 l

/-- The coefficients of `(a+t)*p`. -/
def times (a : Int) (p : List Int) : List Int := add (scale a p) (0::p)

/-- Taylor coefficients from the power `j+2` on, for `4(a+t)*y'' + 4y' = (a+t)*y`. The three before are `p`,
`c` and `d`. -/
noncomputable def growI (a : Int) : Nat → Nat → Int → Int → Int → (List Int → α) → α
  | 0, _, _, _, _, f => f []
  | n+1, j, p, c, d, f => forceInt ((a*c + p - 4*(((j+1)*(j+1) : Nat) : Int)*d)/(4*a*(((j+2)*(j+1) : Nat) : Int))) fun e =>
    growI a n (j+1) c d e fun l => f (e::l)

def grow (a : Int) : Nat → Nat → Int → Int → Int → List Int
  | 0, _, _, _, _ => []
  | n+1, j, p, c, d =>
    let e := (a*c + p - 4*(((j+1)*(j+1) : Nat) : Int)*d)/(4*a*(((j+2)*(j+1) : Nat) : Int))
    e :: grow a n (j+1) c d e

theorem growI_eq (a : Int) (n j : Nat) (p c d : Int) (f : List Int → α) :
    growI a n j p c d f = f (grow a n j p c d) := by
  induction n generalizing j p c d f with
  | zero => rfl
  | succ n ih => simp only [growI, forceInt_eq, ih, grow]

/-- `2^90*I_0 ((2n+1+t)/2)` for `|t| ≤ 1`, from the value `c` and the slope `d` at `t = 0`. Twice the
derivative is `2^90*I_1`. -/
def taylor (n : Nat) (u : Int × Int) : List Int := u.1 :: u.2 :: grow (2*n+1 : Nat) 22 0 0 u.1 u.2

noncomputable def taylorI (n : Nat) (u : Int × Int) (f : List Int → α) : α :=
  growI (2*n+1 : Nat) 22 0 0 u.1 u.2 fun l => f (u.1 :: u.2 :: l)

theorem taylorI_eq (n : Nat) (u : Int × Int) (f : List Int → α) : taylorI n u f = f (taylor n u) := by
  simp only [taylorI, growI_eq, taylor]

/-- `4(a+t)*p'' + 4p' - (a+t)*p`, from `p`, `p'` and `p''`. -/
def cellRes (a : Int) (p q r : List Int) : List Int :=
  sub (add (scale 4 (times a r)) (scale 4 q)) (times a p)

/-- The cells `[n, n+1]`, `[n+1, n+2]`, ... from left to right. `E` bounds the error at the left end, and
`P` and `Q` are the values there from the cell before. The errors stay below `2^-80` of the values. -/
noncomputable def cells : Nat → List (Int × Int) → Int → Int → Nat → Bool
  | _, [], _, _, _ => true
  | n, u::l, P, Q, E => taylorI n u fun p => forceInts (der p) fun q => forceInts (der q) fun r =>
    forceInts (cellRes (2*n+1 : Nat) p q r) fun s => totalN s 0 fun R =>
    evalI p (-1) fun a => evalI q (-1) fun b =>
    forceNat ((E + (P-a).natAbs + (Q-2*b).natAbs + R/(2*n) + 1)*2719/1000 + 1) fun E =>
    decide (((E*2^80 : Nat) : Int) ≤ 2*b) && decide (2*b ≤ a) &&
    evalI p 1 fun P => evalI q 1 fun Q => forceInt (2*Q) fun Q => cells (n+1) l P Q E

/-! ### Polynomials in `1/x` -/

/-- `4*((v+s)²p'' + (2(v+s)-64)p' + (1/4-n²)p)`, from `p`, `p'` and `p''`. -/
def farRes (n s : Nat) (p q r : List Int) : List Int :=
  add (add (scale 4 (times s (times s r))) (scale 8 (times s q))) (add (scale (-256) q) (scale (1-4*(n:Int)*n) p))

/-- The residual of `p` is at most `ρ` units on `[-1, 1]`. -/
noncomputable def farOk (n s ρ : Nat) (p : List Int) : Bool :=
  forceInts (der p) fun q => forceInts (der q) fun r => forceInts (farRes n s p q r) fun R =>
  below 5 [((4*ρ : Nat) : Int)] R

/-- The table `T` of the C code is within `δ` units of `2^-149` of `p`, which has units of `2^-100`. -/
noncomputable def tableOk (T : List DF) (δ : Nat) (p : List Int) : Bool :=
  forceInts (ints T) fun c => forceInts (scale (2^49) p) fun p => forceInts (sub c p) fun d => below 8 [(δ:Int)] d

end AsIf.BesselI
