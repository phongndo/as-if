import AsIf.MathCore.BesselKWide
import AsIf.MathCore.BesselITable

/-!
The arithmetic of `K_0` from `2^-26` to 2: ranges of the values of Horner's scheme, with the errors of the pairs, and from them a
bound for the relative error in each range of inputs.
-/

namespace AsIf.BesselK
open MathCore EFT.Lane Alg Sweep Erf
open Cell (forceInts forceInts_eq)
open Arc (evalI evalI_eq)
open BesselI (T04 seriesOk)
set_option exponentiation.threshold 20000

/-! ### Horner's scheme on an interval -/

/-- What is known of Horner's scheme for arguments between `P` and `Q`: the exact values are between `lo` and `hi`, the computed
pair has the size `fit` and the error `err`, and `dev` is a Lipschitz bound. -/
structure Trail where
  ok : Bool
  lo : Rat
  hi : Rat
  fit : Rat
  err : Rat
  dev : Rat

/-- The larger absolute value of two numbers `lo ≤ hi`. -/
def larger (lo hi : Rat) : Rat := cond (decide (0 ≤ lo+hi)) hi (-lo)
def least2 (a b : Rat) : Rat := cond (decide (a ≤ b)) a b
def most2 (a b : Rat) : Rat := cond (decide (a ≤ b)) b a
def coef (c : DF) : Rat := ((val c.hi + val c.lo : Int) : Rat)/2^149
def size (c : DF) : Rat := ((val c.hi).natAbs : Rat)/2^149

/-- One step: `c + u*r`. -/
def Trail.step (P Q : Rat) (c : DF) (r : Trail) : Trail :=
  let m := r.fit*(1+1/2^17)
  let t := size c + m*(1+1/2^19)
  let lo := coef c + least2 (least2 (P*r.lo) (P*r.hi)) (least2 (Q*r.lo) (Q*r.hi))
  let hi := coef c + most2 (most2 (P*r.lo) (P*r.hi)) (most2 (Q*r.lo) (Q*r.hi))
  let e := r.err*larger P Q + (97/16*m + 193/64*t)/2^48
  ⟨r.ok && wordsOk c && decide (t ≤ 2^20), lo, hi, (larger lo hi + e)*(1+1/2^20) + t/2^10 + 1/2^50, e, larger r.lo r.hi + larger P Q*r.dev⟩

def trail (P Q : Rat) : List DF → Trail
  | [] => ⟨false, 0, 0, 0, 0, 0⟩
  | [c] => ⟨wordsOk c && decide (size c ≤ 2^20), coef c, coef c, size c + 1/2^50, 0, 0⟩
  | c::d::l => (trail P Q (d::l)).step P Q c

/-! ### The errors of `K_0` -/

/-- Inputs between `x0` and `x1`, where `K_0 x1 ≥ k/2^20`. `r` is 0 below 1, 1 below 5/4 and 2 below 2. The errors of the code
are at most `ks/2^48` for `e^x*K_0 x` and `kp/2^48` for `K_0 x`. -/
structure Zone where
  r : Nat
  x0 : Rat
  x1 : Rat
  k : Nat
  ks : Nat
  kp : Nat

/-- With `Λ = log (2/x)`, the error of the logarithm is at most `(a*Λ+b)/2^48`, and the sizes in the sum with `-log 2` are
`c*Λ+d`. -/
def logE (r : Nat) : Rat × Rat := cond (Nat.beq r 0) (73/10, 22401/10000) (cond (Nat.beq r 1) (-73/10, 12361/1000) (0, 129/10))
def logT (r : Nat) : Rat × Rat := cond (Nat.beq r 0) (1+1/2^20, 12502/100000) (-1, 151131/100000)

/-- The error of `lnHalf`, and its size. -/
def lnE (r : Nat) : Rat × Rat := ((logE r).1 + 193/64*(logT r).1, (logE r).2 + 193/64*(logT r).2 + 3/10)
def lnA (r : Nat) : Rat × Rat := (1+1/2^20+(logT r).1/2^10, (logT r).2/2^10+1/2^30)

/-- The two polynomials on a zone. -/
def trailI (z : Zone) : Trail := trail (z.x0^2/8-1-1/2^20) (z.x1^2/8-1+1/2^20) T04
def trailR (z : Zone) : Trail := trail (z.x0^2/2-1-1/2^20) (z.x1^2/2-1+1/2^20) R0

/-- The errors in units of `2^-48`, with those of the arguments and of the coefficients. -/
def errI (t : Trail) : Rat := t.err*2^48 + t.dev*(506/100) + 64/100
def errR (t : Trail) : Rat := t.err*2^48 + t.dev*(506/100) + 1/4

/-- The sizes in the last sum. -/
def sumT (r : Nat) (i q : Trail) : Rat × Rat :=
  (i.fit*(1+1/2^19)*(lnA r).1, q.fit + i.fit*(1+1/2^19)*(lnA r).2)

/-- The error of the result. -/
def sumE (r : Nat) (i q : Trail) : Rat × Rat :=
  (i.fit*(1+1/2^19)*(lnE r).1 + errI i + 97/16*(i.fit*(lnA r).1) + 193/64*(sumT r i q).1,
    errR q + i.fit*(1+1/2^19)*(lnE r).2 + 97/16*(i.fit*(lnA r).2) + 193/64*(sumT r i q).2)

/-- `a*Λ+b ≤ κ*K_0 x`, because `K_0 x ≥ Λ*i.lo + q.lo` and `K_0 x ≥ k/2^20`. -/
def under (i q : Trail) (k : Nat) (a b κ : Rat) : Bool :=
  let α := a/(i.lo-1/2^30)
  decide (0 ≤ a) && decide (α ≤ κ) && decide (b - α*(q.lo-1/2^30) ≤ (κ-α)*(k/2^20))

def zoneOk (z : Zone) : Bool :=
  let i := trailI z
  let q := trailR z
  let e := sumE z.r i q
  let t := sumT z.r i q
  decide (0 ≤ z.x0) && i.ok && q.ok && decide (1/2 ≤ i.lo) && decide (1/2 ≤ i.fit) && decide (i.fit ≤ 3) && decide (q.fit ≤ 1) && decide (-1 ≤ q.lo) &&
  under i q z.k t.1 t.2 300 && decide (z.kp ≤ 1000) &&
  under i q z.k e.1 e.2 (z.kp-1/2) &&
  under i q z.k (1001/1000*e.1 + 61/10*(t.1/2^10)) (1001/1000*e.2 + 61/10*(t.2/2^10))
    (z.ks-1/2-611/100-cond (Nat.beq z.r 0) 22 27)

/-- `K_0 x ≥ k/2^20` at the left end of the cell `i`. -/
noncomputable def endOk (i k : Nat) : Bool := cellLineI false 0 i fun L => forceNat (lineU false 0 i) fun U =>
  evalI L ((cellLo false i:Int)-(cellO false i:Int)) fun S => decide ((k:Int)*2^U*(2^30+1) ≤ 2^50*S)

/-! ### The series below 2 -/

/-- `1/1 + ... + 1/k` -/
def harQ : Nat → Rat
  | 0 => 0
  | k+1 => harQ k + 1/(k+1)

/-- `k!` -/
def fact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*fact k

/-- The coefficients of `K_0 x + log (x/2)*I_0 x` and of `(K_1 x - 1/x - log (x/2)*I_1 x)/x` in `x²/4`, where `c` is the
constant `-γ`. -/
def coef0 (c : Rat) (k : Nat) : Rat := (c + harQ k)/((fact k:Nat):Rat)^2
def coef1 (c : Rat) (k : Nat) : Rat := (1/(k+1) - 2*c - 2*harQ (k+1))/((k+1)*((fact k:Nat):Rat)^2)/4

/-- The list `l` has the numbers `f k` in units of `2^-130`, rounded down. -/
def floorsOk (f : Nat → Rat) (l : List Int) : Bool :=
  (List.range l.length).all fun k => decide ((l.getD k 0 : Rat) ≤ f k*2^130) && decide (f k*2^130 ≤ (l.getD k 0 : Rat)+1)

def sumQ (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => sumQ f k + f k

/-- The series at `x = 2`, where the logarithm is 0, has the value of the cell. -/
noncomputable def constOk (c : Rat) : Bool := cellLineI false 0 408 fun L => forceNat (lineU false 0 408) fun U =>
  evalI L ((cellLo false 408:Int)-(cellO false 408:Int)) fun S =>
  decide ((S:Rat)/2^U - sumQ (coef0 c) 22 ≤ 1/2^64) && decide (sumQ (coef0 c) 22 - (S:Rat)/2^U ≤ 1/2^64)

end AsIf.BesselK
