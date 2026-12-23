import AsIf.MathCore.BesselITools

/-!
Taylor polynomials for `e^x*K_0 x` and `K_0 x` on cells, and the checks that chain them from large `x` down. The slope gives
`K_1`. Every polynomial comes with the residual of the differential equation, so nothing has to be known about the way in
which the coefficients are found. The real numbers are in `real/AsIfReal/BesselKCells.lean`.
-/

namespace AsIf.BesselK
open Packed Poly Sweep MathCore EFT.Lane Erf
open BesselI (der times)
open Cell (forceInts forceInts_eq)
open Arc (evalI evalI_eq)
set_option exponentiation.threshold 6000

variable {α : Type}

/-! ### Coefficients -/

/-- `n` more coefficients from the power `k+2` on. The step takes `k` and the three coefficients before. -/
noncomputable def growI (g : Nat → Int → Int → Int → Int) : Nat → Nat → Int → Int → Int → (List Int → α) → α
  | 0, _, _, _, _, f => f []
  | n+1, k, p, c, d, f => forceInt (g k p c d) fun e => growI g n (k+1) c d e fun l => f (e::l)

def grow (g : Nat → Int → Int → Int → Int) : Nat → Nat → Int → Int → Int → List Int
  | 0, _, _, _, _ => []
  | n+1, k, p, c, d => g k p c d :: grow g n (k+1) c d (g k p c d)

theorem growI_eq (g : Nat → Int → Int → Int → Int) (n k : Nat) (p c d : Int) (f : List Int → α) :
    growI g n k p c d f = f (grow g n k p c d) := by
  induction n generalizing k p c d f with
  | zero => rfl
  | succ n ih => simp only [growI, forceInt_eq, ih, grow]

/-- `2C((a+t)y''+y') = A(2(a+t)y'+y)`, the equation of `e^x*K_0 x` for `x = A(a+t)/(2C)`. -/
def stepV (a A C k : Nat) (_ c d : Int) : Int :=
  (((A*(2*a*(k+1)) : Nat) : Int)*d + ((A*(2*k+1) : Nat) : Int)*c - ((2*C*((k+1)*(k+1)) : Nat) : Int)*d)/((2*C*a*((k+2)*(k+1)) : Nat) : Int)
/-- `4C²((a+t)y''+y') = (a+t)y`, the equation of `K_0 x` for `x = (a+t)/(2C)`. -/
def stepK (a C k : Nat) (p c d : Int) : Int :=
  ((a:Int)*c + p - ((4*(C*C)*((k+1)*(k+1)) : Nat) : Int)*d)/((4*(C*C)*(a*((k+2)*(k+1))) : Nat) : Int)

/-- Ratios of neighbouring coefficients from the power `k+n` back to `k`, in units of `2^-128`, for `C = 1` and large `A`,
where the recurrence is only stable in this direction. -/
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

def ratio (a A k : Nat) (r : Int) : Int :=
  -((A*(2*k+1)*2^256 : Nat):Int)/(((2*(k+1)*(A*a-(k+1))*2^128 : Nat):Int) - ((2*a*((k+2)*(k+1)) : Nat):Int)*r)

/-- The products of `c` with the ratios. -/
noncomputable def chainedI : Int → List Int → (List Int → α) → α
  | _, [], f => f []
  | c, r::l, f => forceInt (c*r/2^128) fun d => chainedI d l fun m => f (d::m)

def chained : Int → List Int → List Int
  | _, [] => []
  | c, r::l => c*r/2^128 :: chained (c*r/2^128) l

theorem chainedI_eq (c : Int) (l : List Int) (f : List Int → α) : chainedI c l f = f (chained c l) := by
  induction l generalizing c f with
  | nil => rfl
  | cons r l ih => simp only [chainedI, forceInt_eq, ih, chained]

/-! ### Cells -/

/-- The numerator and the denominator of the width `z = 2^s/2^53` of a cell. The cell is `x = z(a+t)/2` for `|t| ≤ 1`. -/
def zA (s : Nat) : Nat := 2^(s-53)
def zC (s : Nat) : Nat := 2^(53-s)

/-- The cells for `e^x*K_n x` (`v = true`) are eight in each binade from `2^-50` to `2^52`. Those for `K_n x` are the same
up to 8, and `[n, n+1]` up to 104. -/
def cellA (v : Bool) (i : Nat) : Nat := cond (v || Nat.blt i 424) (17+2*(i%8)) (2*(i-416)+1)
def cellS (v : Bool) (i : Nat) : Nat := cond (v || Nat.blt i 424) (i/8) 53

/-- `2^U*e^x*K_0 x` or `2^U*K_0 x` as a polynomial in `t`, from the value `c` and the slope `d` at 0. -/
def poly (v : Bool) (a s : Nat) (c d : Int) : List Int :=
  cond v (cond (Nat.ble s 55) (c::d::grow (stepV a (zA s) (zC s)) 29 0 0 c d) (c::chained c ((back (ratio a (zA s)) 48 0).take 30)))
    (c::d::grow (stepK a (zC s)) 29 0 0 c d)

noncomputable def polyI (v : Bool) (a s : Nat) (c d : Int) (f : List Int → α) : α :=
  forceNat (zA s) fun A => forceNat (zC s) fun C =>
  cond v (cond (Nat.ble s 55) (growI (stepV a A C) 29 0 0 c d fun l => f (c::d::l))
    (backI (ratio a A) 48 0 fun l => forceInts (l.take 30) fun l => chainedI c l fun l => f (c::l)))
    (growI (stepK a C) 29 0 0 c d fun l => f (c::d::l))

theorem polyI_eq (v : Bool) (a s : Nat) (c d : Int) (f : List Int → α) : polyI v a s c d f = f (poly v a s c d) := by
  simp only [polyI, forceNat_eq, growI_eq, backI_eq, forceInts_eq, chainedI_eq, poly]
  cases v <;> cases Nat.ble s 55 <;> rfl

/-- `zA s` times the same for `K_1`. -/
def poly1 (v : Bool) (a s : Nat) (c d : Int) : List Int :=
  add (cond v (scale (zA s) (poly v a s c d)) []) (scale (-((2*zC s : Nat) : Int)) (der (poly v a s c d)))

/-- The residual of the equation, from `p`, `p'` and `p''`. -/
def res (v : Bool) (a A C : Nat) (p q r : List Int) : List Int :=
  cond v (add (scale ((2*C : Nat) : Int) (add (times a r) q)) (scale (-(A:Int)) (add (scale 2 (times a q)) p)))
    (add (scale ((4*(C*C) : Nat) : Int) (add (times a r) q)) (scale (-1) (times a p)))

/-- `K_1` from the value `u` and the slope `w` of the polynomial, rounded down. -/
def other (v : Bool) (A C : Nat) (u w : Int) : Int := cond v u 0 + (-((2*C : Nat) : Int))*w/(A:Int)

/-- The bound `E` of the errors at the right end becomes one for the whole cell. `J` and `I` are the jumps of the two values,
`R` bounds the residual. Above 2 the bound is for `√(d²+e²)` (with the weight `√x` for `v = true`), and below 2 for
`√(d²+(4x*e)²)`. -/
def grown (low v : Bool) (a A C E J I R : Nat) : Nat :=
  cond low ((E + J + (2*(a+1)*I)/C + cond v (4*R/C) (2*R/(C*C)) + 3)*(4*(a-1)*(C*C))/((4*(a-1)-1)*(C*C) - 4*(a-1)*(a+1)) + 1) <|
  cond v ((E + J + I + R/(8*A) + 3)*(2*A*(a-1)*a)/(2*A*((a-1)*(a-1)) - C) + 1)
    ((E + J + I + R/(16*C) + 3)*(cond (Nat.beq C 1) 2719 (cond (Nat.beq C 2) 1649 1285)*(a-1))/(1000*(a-3)) + 1)

/-- One step down. `P` and `Q` are the values at the right end from the cell before. The error stays below `2^-73` of the
least value. -/
noncomputable def step (low v : Bool) (U a s : Nat) (c d P Q : Int) (E : Nat) (f : Int → Int → Nat → Bool) : Bool :=
  forceNat (zA s) fun A => forceNat (zC s) fun C => polyI v a s c d fun p =>
  forceInts (der p) fun q => forceInts (der q) fun r => forceInts (res v a A C p q r) fun l => totalN l 0 fun R =>
  evalI p 1 fun u => evalI q 1 fun w => forceNat (P-u).natAbs fun J => forceNat (Q-other v A C u w).natAbs fun I =>
  forceNat (grown low v a A C E J I R) fun E => decide (((E*2^73 : Nat) : Int) ≤ u) && (cond low (Nat.ble (E*2^73) (2^U)) true &&
  evalI p (-1) fun u => evalI q (-1) fun w => forceInt (other v A C u w) fun Q => f u Q (E+1))

/-- The cells from `i` down. -/
noncomputable def cells (low v : Bool) (U : Nat) : Nat → List (Int × Int) → Int → Int → Nat → (Int → Int → Nat → Bool) → Bool
  | _, [], P, Q, E, f => f P Q E
  | i, c::l, P, Q, E, f => forceNat (cellA v i) fun a => forceNat (cellS v i) fun s =>
    step low v U a s c.1 c.2 P Q E fun P Q E => cells low v U (i-1) l P Q E f

end AsIf.BesselK
