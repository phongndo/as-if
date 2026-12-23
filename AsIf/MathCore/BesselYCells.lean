import AsIf.MathCore.BesselJNear

/-!
Polynomials for `Y_0` and `Y_1` below 8, from the series with the logarithm. The cell `(s, t)` has the inputs `x = (t+v)/2^s` for
`|v| ≤ 1`, with `t = 5` or `7`, so there are two cells in each binade. The error analysis is in `real/AsIfReal/BesselYCells.lean`.
-/

namespace AsIf.BesselY
open MathCore EFT.Lane Erf Poly BesselI BesselJ
open Sweep (forceNat forceNat_eq)
open AsIf.Cell (forceInts forceInts_eq)

set_option exponentiation.threshold 20000

variable {α : Type}

/-- `ln 2`, Euler's constant and `2/π` in units of `2^-140`. -/
def LN2 : Nat := 966106166171702452789019208761976768099343
def EULER : Nat := 804521216723095004591472353849402918791709
def RATIO : Nat := 887318458244749869440223047438835285495222

/-- `ln (t/4)` in units of `2^-150`. -/
def lnC (t : Nat) : Int := cond (Nat.beq t 5) 318481118755419835666031410040207485724383610
  798710342132659769113795683169810014847275986

/-- `n` terms of `σ*Σ (-v)^i/((j+i)*t^(j+i))` in units of `2^-150`, for `p = t^j`. -/
def logTail (t : Nat) : Nat → Nat → Nat → Int → List Int
  | 0, _, _, _ => []
  | n+1, j, p, σ => σ*((2^150/(j*p) : Nat) : Int) :: logTail t n (j+1) (p*t) (-σ)

/-- `n` terms of `σ*Σ (-v)^i/t^(j+i)`, for `p = t^j`. -/
def recTail (t : Nat) : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | n+1, p, σ => σ*((2^150/p : Nat) : Int) :: recTail t n (p*t) (-σ)

def terms (t : Nat) : Nat := cond (Nat.beq t 5) 60 52

/-- `log (x/2) + γ` in units of `2^-150`. -/
def logL (t s : Nat) : List Int := (lnC t + 2^10*((EULER:Int) - ((s:Int)-1)*(LN2:Int))) :: logTail t (terms t) 1 t 1

/-- The harmonic numbers in units of `2^-150`. -/
def hN : Nat → Nat
  | 0 => 0
  | k+1 => hN k + 2^150/(k+1)

/-- The coefficients of `(t+v)^2*p(v) + (2t+v)*a + b`. -/
def square (t : Int) : Int → Int → List Int → List Int
  | a, b, [] => [2*t*a+b, a]
  | a, b, c::l => (t*t*c + 2*t*a + b) :: square t c a l

/-- `A - h_i - (t+v)^2*r/(M*(i+1)*(i+1+n))`, one step of Horner's scheme for the series in `-x^2/4`. -/
def step (A : List Int) (t M n i : Nat) (r : List Int) : List Int :=
  add [-(((hN i + hN (i+n))/2 : Nat) : Int)] (add A (scale (-1) (floorAll (M*((i+1)*(i+1+n))) (square t 0 0 r))))

def horner (A : List Int) (t M n : Nat) : Nat → List Int → List Int
  | 0, r => r
  | i+1, r => horner A t M n i (step A t M n i r)

noncomputable def hornerF (A : List Int) (t M n : Nat) (k : List Int → α) : Nat → List Int → α
  | 0, r => k r
  | i+1, r => forceNat (M*((i+1)*(i+1+n))) fun q => forceInt (-(((hN i + hN (i+n))/2 : Nat) : Int)) fun h =>
      floorI q (square t 0 0 r) fun p => forceInts (add [h] (add A (scale (-1) p))) fun r => hornerF A t M n k i r

theorem hornerF_eq (A : List Int) (t M n : Nat) (k : List Int → α) (i : Nat) (r : List Int) :
    hornerF A t M n k i r = k (horner A t M n i r) := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih => simp only [hornerF, forceNat_eq, forceInt_eq, floorI_eq, forceInts_eq, ih, horner, step]

/-- A cell: the order, the numbers `s` and `t`, the number `I` of terms of the series, the exponent `E`, and the length of the
polynomial. -/
structure Cell where
  n : Nat
  s : Nat
  t : Nat
  I : Nat
  E : Nat
  m : Nat

/-- `π/2*Y_n x`, times `2^(s+1)` for `n = 1`, in units of `2^-150`. -/
def Cell.sum (C : Cell) (r : List Int) : List Int :=
  cond (Nat.beq C.n 0) r (add (scale (-((2^(2*C.s+1) : Nat) : Int)) (recTail C.t (terms C.t) C.t 1)) (times C.t r))

/-- All coefficients of `Y_n x/2^E`, in units of `2^-130`. -/
def Cell.whole (C : Cell) : List Int :=
  floorAll (2^(cond (Nat.beq C.n 0) (160+C.E) (161+C.s+C.E))) (scale (RATIO : Nat) (C.sum (horner (logL C.t C.s) C.t (4^(C.s+1)) C.n C.I [])))

noncomputable def Cell.wholeF (C : Cell) (k : List Int → α) : α :=
  forceInts (logL C.t C.s) fun A => forceNat (4^(C.s+1)) fun M => hornerF A C.t M C.n (fun r => forceInts (C.sum r) fun r =>
    floorI (2^(cond (Nat.beq C.n 0) (160+C.E) (161+C.s+C.E))) (scale (RATIO : Nat) r) k) C.I []

theorem Cell.wholeF_eq (C : Cell) (k : List Int → α) : C.wholeF k = k C.whole := by
  simp only [Cell.wholeF, Cell.whole, forceInts_eq, forceNat_eq, hornerF_eq, floorI_eq]

/-- The polynomial of the cell. -/
noncomputable def Cell.loc (C : Cell) : Local := ⟨C.wholeF fun l => l.take C.m, 130, 0, C.t, C.s, C.E⟩

/-- `Σ_(j<I) W^j/(j!*(j+n)!)`. -/
def weight (W : Rat) (n : Nat) : Nat → Nat → Rat → Rat → Rat
  | 0, _, _, a => a
  | k+1, j, u, a => weight W n k (j+1) (u*W/((j+1)*(j+1+n) : Nat)) (a+u)

/-- The largest term that the series drops, `W^I/(I!*(I+n)!)`. -/
def nextTerm (W : Rat) (n : Nat) : Nat → Rat
  | 0 => 1
  | j+1 => nextTerm W n j*W/((j+1)*(j+1+n) : Nat)

/-- The size of `x/2`, for `n = 1`. -/
def Cell.half (C : Cell) : Rat := cond (Nat.beq C.n 0) 1 (4/2^C.s)

noncomputable def Cell.ok (C : Cell) : Bool :=
  Nat.ble C.n 1 && (Nat.beq C.t 5 || Nat.beq C.t 7) && Nat.ble C.s 160 && Nat.ble C.E 30 && Nat.ble 1 C.I && Nat.ble C.I 40 &&
    (Nat.beq C.n 0 || Nat.ble C.s (C.E+4)) && Nat.ble C.m 1000 &&
  decide (4*(16/4^C.s : Rat) ≤ ((C.I+1)*(C.I+1+C.n) : Nat)) &&
  (let b := weight (16/4^C.s) C.n C.I 0 1 0
   decide (C.half*(((C.s+22 : Nat) : Rat)/2^140*b + 2*((C.s+4+C.I : Nat) : Rat)*nextTerm (16/4^C.s) C.n C.I) ≤ 1/2^125) &&
   decide (C.half*(((C.s+4+C.I : Nat) : Rat)*(b+1)) ≤ 2^15)) &&
  C.wholeF fun l => totalN (l.drop C.m) 0 fun d => Nat.ble (l.length + d) 256

end AsIf.BesselY
