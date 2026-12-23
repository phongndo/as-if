import AsIf.MathCore.ExpCell

/-!
Integer polynomials for the gamma function. A list `[c₀, c₁, …]` stands for `c₀ + c₁*v + …`.

`refR` is a polynomial of degree 24 within `2^-80` of `Γ(5/2+t)` on `[-1/2, 1/2]`, and `polyP` the polynomial of
`asif_tgamma_25_df`, both in units of `2^-100`. On a piece `t = (a+v)/2^s`, `|v| ≤ 1`, `curveOk` bounds the
second derivative of `log Γ(5/2+t) - log R(t)` and `fitOk` the distance from `P` to `R`. The kernel runs them;
the real numbers behind them are in `real/AsIfReal/GammaPoly.lean`.
-/

namespace AsIf.GammaPoly
open EFT.Lane Cell Sweep

variable {α : Type}

/-! ### Operations -/

def add : List Int → List Int → List Int
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b) :: add p q

def smul (c : Int) : List Int → List Int
  | [] => []
  | a::p => c*a :: smul c p

def mul : List Int → List Int → List Int
  | [], _ => []
  | a::p, q => add (smul a q) (0 :: mul p q)

/-- `[i*c₀, (i+1)*c₁, …]`. -/
def derivFrom (i : Nat) : List Int → List Int
  | [] => []
  | c::q => (i:Int)*c :: derivFrom (i+1) q

/-- The derivative, one coefficient shorter. -/
def deriv : List Int → List Int
  | [] => []
  | _::q => derivFrom 1 q

/-- `2^(s*(length-1)) * p((a+v)/2^s)`. -/
def compose (a : Int) (s : Nat) : List Int → List Int
  | [] => []
  | c::q => add [c*((2^(s*q.length) : Nat) : Int)] (mul [a, 1] (compose a s q))

/-- `Σ l_i*(A+v)^(n-1-i)` for `n` entries, the leading one first. -/
def hornerLin (A : Int) : List Int → List Int → List Int
  | [], h => h
  | c::l, h => hornerLin A l (add (mul h [A, 1]) [c])

/-- The sum of the absolute values bounds the polynomial on `[-1, 1]`. -/
def norm : List Int → Nat
  | [] => 0
  | a::p => a.natAbs + norm p

/-- A lower bound on `[-1, 1]`. -/
def low : List Int → Int
  | [] => 0
  | a::p => a - norm p

/-! Every coefficient once: each intermediate list is a list of literals. -/

noncomputable def composeF (a : Int) (s : Nat) : List Int → (List Int → α) → α
  | [], f => f []
  | c::q, f => composeF a s q fun h => forceInts (add [c*((2^(s*q.length) : Nat) : Int)] (mul [a, 1] h)) f

theorem composeF_eq (a : Int) (s : Nat) (p : List Int) (f : List Int → α) : composeF a s p f = f (compose a s p) := by
  induction p generalizing f with
  | nil => rfl
  | cons c q ih => simp only [composeF, ih, forceInts_eq, compose]

noncomputable def hornerLinF (A : Int) : List Int → List Int → (List Int → α) → α
  | [], h, f => f h
  | c::l, h, f => forceInts (add (mul h [A, 1]) [c]) fun h => hornerLinF A l h f

theorem hornerLinF_eq (A : Int) (l h : List Int) (f : List Int → α) : hornerLinF A l h f = f (hornerLin A l h) := by
  induction l generalizing h with
  | nil => rfl
  | cons c l ih => simp only [hornerLinF, forceInts_eq, ih, hornerLin]

/-! ### The trigamma function in pieces -/

/-- `30030` times the coefficients of `Stirling.tail`, from `w` to `w^15`. -/
def tailC : List Int := [30030, 15015, 5005, 0, -1001, 0, 715, 0, -1001, 0, 2275, 0, -7601, 0, 35035]

/-- The coefficient `m` of `tailC`, times `2^(s*m)`, from `m = 1` on. -/
def scaled (s : Nat) : Nat → List Int → List Int
  | _, [] => []
  | m, c::l => c*((2^(s*m) : Nat) : Int) :: scaled s (m+1) l

/-- The shift `A_j = 2^s*(5/2+j) + a`. -/
def shiftA (a : Int) (s j : Nat) : Int := ((2^(s-1)*(5+2*j) : Nat) : Int) + a

/-- Adds `4^s/(A_j+v)^2` for `j` from `j` on, `k` times, to `N/Q`. -/
def addSquares (a : Int) (s : Nat) : Nat → Nat → List Int → List Int → List Int × List Int
  | _, 0, N, Q => (N, Q)
  | j, k+1, N, Q =>
    let sq := mul [shiftA a s j, 1] [shiftA a s j, 1]
    addSquares a s (j+1) k (add (mul N sq) (smul ((4^s : Nat) : Int) Q)) (mul Q sq)

noncomputable def addSquaresF (a : Int) (s : Nat) : Nat → Nat → List Int → List Int → (List Int → List Int → α) → α
  | _, 0, N, Q, f => f N Q
  | j, k+1, N, Q, f =>
    forceInt (shiftA a s j) fun A => forceInts (mul [A, 1] [A, 1]) fun sq =>
    forceInts (add (mul N sq) (smul ((4^s : Nat) : Int) Q)) fun N => forceInts (mul Q sq) fun Q =>
    addSquaresF a s (j+1) k N Q f

theorem addSquaresF_eq (a : Int) (s j k : Nat) (N Q : List Int) (f : List Int → List Int → α) :
    addSquaresF a s j k N Q f = f (addSquares a s j k N Q).1 (addSquares a s j k N Q).2 := by
  induction k generalizing j N Q with
  | zero => rfl
  | succ k ih => simp only [addSquaresF, forceInt_eq, forceInts_eq, ih, addSquares]

/-- The power `(A+v)^k`. -/
def powLin (A : Int) : Nat → List Int
  | 0 => [1]
  | k+1 => mul (powLin A k) [A, 1]

noncomputable def powLinF (A : Int) : Nat → (List Int → α) → α
  | 0, f => f [1]
  | k+1, f => powLinF A k fun p => forceInts (mul p [A, 1]) f

theorem powLinF_eq (A : Int) (k : Nat) (f : List Int → α) : powLinF A k f = f (powLin A k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [powLinF, ih, forceInts_eq, powLin]

/-- The trigamma series up to `n` shifts and the Stirling tail, as `N/Q` in `v`, for `t = (a+v)/2^s`. -/
def trig (a : Int) (s n : Nat) : List Int × List Int :=
  addSquares a s 0 n (hornerLin (shiftA a s n) (scaled s 1 tailC) [])
    (smul 30030 (powLin (shiftA a s n) 15))

noncomputable def trigF (a : Int) (s n : Nat) (f : List Int → List Int → α) : α :=
  forceInt (shiftA a s n) fun A => forceInts (scaled s 1 tailC) fun c => hornerLinF A c [] fun N =>
  powLinF A 15 fun p => forceInts (smul 30030 p) fun Q => addSquaresF a s 0 n N Q f

theorem trigF_eq (a : Int) (s n : Nat) (f : List Int → List Int → α) : trigF a s n f = f (trig a s n).1 (trig a s n).2 := by
  simp only [trigF, forceInt_eq, forceInts_eq, hornerLinF_eq, powLinF_eq, addSquaresF_eq, trig]

/-- `q` times `(A_j - 1)^2` for `k` shifts from `j` on. -/
def sqMin (a : Int) (s : Nat) : Nat → Nat → Nat → Nat
  | _, 0, q => q
  | j, k+1, q => sqMin a s (j+1) k (q*((shiftA a s j - 1).toNat)^2)

/-- The lower bound of `Q` on `[-1, 1]`. -/
def qmin (a : Int) (s n : Nat) : Nat := sqMin a s 0 n (30030*((shiftA a s n - 1).toNat)^15)

/-! ### Data -/

/-- `Γ(5/2+t)` on `[-1/2, 1/2]`, in units of `2^-100` (Chebyshev interpolation of degree 24). -/
def refR : List Int := [1685139140982910512665123346592, 1184916777393354203752867219197,
  829751574262577852939648411608, 321820038438863722095007139828, 139027340911809312256769810926,
  35951560543990348757342479756, 13173936440669011514678570747, 2037622189463477736938266030,
  956409582190923509350951171, 4996806830784258658773163, 77744979790629382897163396, -16228024342305471834394508,
  9195396276815790665389736, -3245494849900835166988618, 1371785912745162181107201, -539187513001219922614515,
  217455983629230451451943, -86850921893132996172398, 34790134135238449168077, -13950774295873442263952,
  5582605860174633353239, -2154500682225169460114, 861959200524397913256, -459790033918600497030,
  183930475287555802012]

/-- The polynomial of `asif_tgamma_25_df`, in units of `2^-100`. -/
def polyP : List Int := [1685139140982910515185526505472, 1184916777393354584452260429824,
  829751574262578413634974646272, 321820038438785429233368825856, 139027340911840710512284270592,
  35951560548371924659570999296, 13173936438914157589869625344, 2037622079684394286990753792,
  956409626158428814120583168, 4998262321832546845851648, 77744396850471490910420992, -16238932962157111468359680,
  9199765392587198312742912, -3199247359510686556225536, 1353262800964933788893184, -641479688498132585283584,
  258427301214429221224448]

/-! ### The checks -/

/-- On `t = (a+v)/2^s`: `|T*R^2 - (R''*R - R'^2)| ≤ R^2/2^e`, where `T` sums `n` squares and the tail. In `v`,
`R^(i)` is scaled by `2^(s*(24-i)+100)` and `T` is `N/Q`. -/
noncomputable def curveWith (r : List Int) (a : Int) (s n e : Nat) : Bool :=
  composeF a s r fun Rv => forceInts (deriv r) fun d1 => composeF a s d1 fun R1 =>
  forceInts (deriv d1) fun d2 => composeF a s d2 fun R2 =>
  forceInts (mul R2 Rv) fun x => forceInts (mul R1 R1) fun y => forceInts (add x (smul (-1) y)) fun K =>
  trigF a s n fun N Q => forceInts (mul Rv Rv) fun RR => forceInts (mul N RR) fun NR =>
  forceInts (mul Q K) fun QK => forceInts (add NR (smul (-((4^s : Nat) : Int)) QK)) fun L =>
  forceInt (low Rv) fun lr => forceNat (norm L) fun nl => forceNat (qmin a s n) fun q =>
  Nat.blt 0 s && decide (0 < lr) && decide (1 < shiftA a s 0) &&
  Nat.ble (nl*2^e) (q*lr.toNat*lr.toNat)

noncomputable def curveOk (a : Int) (s n e : Nat) : Bool := curveWith refR a s n e

/-- On `t = (a+v)/2^s`: `|p - R| ≤ k/2^e*R`. -/
noncomputable def fitWith (p : List Int) (a : Int) (s k e : Nat) : Bool :=
  forceInts (add p (smul (-1) refR)) fun d => composeF a s d fun Dv => composeF a s refR fun Rv =>
  forceInt (low Rv) fun lr => forceNat (norm Dv) fun nd =>
  decide (0 < lr) && Nat.ble (nd*2^e) (k*lr.toNat)

noncomputable def fitOk (a : Int) (s k e : Nat) : Bool := fitWith polyP a s k e

/-- The value at `a/2^s`, times `2^(24*s)`, in units of `2^-100`. -/
def at0 (a : Int) (s : Nat) : Int := (compose a s refR).headD 0

end AsIf.GammaPoly
