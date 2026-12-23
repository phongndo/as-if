import AsIf.MathCore.ErffPoly

/-!
Integer polynomials for the exponential integral: sums, products and derivatives, each with a version for the kernel
that evaluates every coefficient once. A function is described by a differential equation. The kernel builds a
polynomial, forms the residual of the equation and bounds the sum of its absolute coefficients.
-/

namespace AsIf.E1
open Packed Poly Sweep EFT.Lane
open Cell (forceInts forceInts_eq)

variable {α : Type}

def plus : List Int → List Int → List Int
  | [], r => r
  | a::l, [] => a::l
  | a::l, b::r => (a+b)::plus l r

noncomputable def plusI : List Int → List Int → (List Int → α) → α
  | [], r, f => f r
  | a::l, [], f => f (a::l)
  | a::l, b::r, f => forceInt (a+b) fun c => plusI l r fun t => f (c::t)

theorem plusI_eq (l r : List Int) (f : List Int → α) : plusI l r f = f (plus l r) := by
  induction l generalizing r f with
  | nil => rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r => simp only [plusI, forceInt_eq, ih, plus]

def scaled (c : Int) : List Int → List Int
  | [] => []
  | a::l => c*a :: scaled c l

noncomputable def scaledI (c : Int) : List Int → (List Int → α) → α
  | [], f => f []
  | a::l, f => forceInt (c*a) fun a => scaledI c l fun l => f (a::l)

theorem scaledI_eq (c : Int) (l : List Int) (f : List Int → α) : scaledI c l f = f (scaled c l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [scaledI, forceInt_eq, ih, scaled]

def times : List Int → List Int → List Int
  | [], _ => []
  | a::l, q => plus (scaled a q) (0::times l q)

noncomputable def timesI : List Int → List Int → (List Int → α) → α
  | [], _, f => f []
  | a::l, q, f => timesI l q fun r => scaledI a q fun s => plusI s (0::r) f

theorem timesI_eq (l q : List Int) (f : List Int → α) : timesI l q f = f (times l q) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [timesI, ih, scaledI_eq, plusI_eq, times]

/-- The coefficients `n*a_0, (n+1)*a_1, ...`. -/
def rise : Nat → List Int → List Int
  | _, [] => []
  | n, a::l => (n:Int)*a :: rise (n+1) l

noncomputable def riseI : Nat → List Int → (List Int → α) → α
  | _, [], f => f []
  | n, a::l, f => forceInt ((n:Int)*a) fun a => forceNat (Nat.succ n) fun n => riseI n l fun l => f (a::l)

theorem riseI_eq (n : Nat) (l : List Int) (f : List Int → α) : riseI n l f = f (rise n l) := by
  induction l generalizing n f with
  | nil => rfl
  | cons a l ih => simp only [riseI, forceInt_eq, forceNat_eq, ih, rise]

/-- The derivative. -/
def der : List Int → List Int
  | [] => []
  | _::l => rise 1 l

noncomputable def derI : List Int → (List Int → α) → α
  | [], f => f []
  | _::l, f => riseI 1 l f

theorem derI_eq (l : List Int) (f : List Int → α) : derI l f = f (der l) := by
  cases l with
  | nil => rfl
  | cons a l => exact riseI_eq 1 l f

theorem eval_plus (l r : List Int) (x : Int) : eval (plus l r) x = eval l x + eval r x := by
  induction l generalizing r with
  | nil => simp [plus, eval]
  | cons a l ih =>
    cases r with
    | nil => simp [plus, eval]
    | cons b r => simp only [plus, eval, ih]; grind

/-- The value at -1, with every step evaluated. -/
noncomputable def lastI : List Int → (Int → α) → α
  | [], f => f 0
  | a::l, f => lastI l fun v => forceInt (a - v) f

theorem lastI_eq (l : List Int) (f : Int → α) : lastI l f = f (eval l (-1)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [lastI, ih, forceInt_eq, eval]; congr 1; omega

/-- The value at 1. -/
noncomputable def firstI : List Int → (Int → α) → α
  | [], f => f 0
  | a::l, f => firstI l fun v => forceInt (a + v) f

theorem firstI_eq (l : List Int) (f : Int → α) : firstI l f = f (eval l 1) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [firstI, ih, forceInt_eq, eval]; congr 1; omega

/-- The coefficients of `2^(r*K) * p(j/2^r)`, for a list of at most `K+1` entries. -/
noncomputable def lineI (r : Nat) : Nat → List Int → (List Int → α) → α
  | _, [], f => f []
  | K, a::l, f => forceInt (a*2^(r*K)) fun a => forceNat (Nat.pred K) fun K => lineI r K l fun l => f (a::l)

theorem lineI_eq (r K : Nat) (l : List Int) (f : List Int → α) : lineI r K l f = f (Arc.lineFrom r K l) := by
  induction l generalizing K f with
  | nil => rfl
  | cons a l ih =>
    simp only [lineI, forceInt_eq, forceNat_eq, ih, Arc.lineFrom]
    rfl

end AsIf.E1
