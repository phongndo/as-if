import AsIf.Optimizations.ActivationBoundary

/-!
Positive expansions for the Gaussian integral and Euler's arctangent.
Use π = 4 atan(1), with the same series as for any other argument.
The limits are defined by explicit sequences of rationals. No table
of transcendental constants is needed.
-/

namespace AsIf.Gaussian
open Format ExpExpr PositiveSeries ActivationBoundary

/-- Series with n-th term (p/q)^n / (1·3·…·(2n+1)).
After k with p ≤ kq, every subsequent ratio is at most 1/2. -/
def gaussian (p q : Nat) : Series where
  ratio i := ⟨p, q * (2*i+3)⟩
  check k := decide (0 < q ∧ p ≤ q*k)
  bound k h i := by
    obtain ⟨hq,hp⟩ := of_decide_eq_true h
    refine ⟨Nat.mul_pos hq (by omega), fun hi => ?_⟩
    dsimp only
    have t := Nat.le_trans hp (Nat.mul_le_mul_left q hi)
    rw [Nat.mul_add, Nat.mul_left_comm q]
    omega

/-- Euler's series after removing p·q/(p²+q²), for p/q in [0,1]. -/
def circular (p q : Nat) : Series where
  ratio i := ⟨p*p*(2*i+2), (p*p+q*q)*(2*i+3)⟩
  check _ := decide (0 < q ∧ p ≤ q)
  bound _ h i := by
    obtain ⟨hq,hp⟩ := of_decide_eq_true h
    refine ⟨Nat.mul_pos (Nat.add_pos_right _ (Nat.mul_pos hq hq)) (by omega), fun _ => ?_⟩
    dsimp only
    rw [← Nat.mul_assoc 2]
    exact Nat.mul_le_mul (by have := Nat.mul_le_mul hp hp; omega) (by omega)

def atanSmall (p q : Nat) : Expr :=
  .times (.rat (p*q) (p*p+q*q)) (.series (circular p q))

def pi : Expr := .times (.rat 4 1) (atanSmall 1 1)

def atan (p q : Nat) : Expr :=
  if p ≤ q then atanSmall p q else .minus (.times (.rat 1 2) pi) (atanSmall q p)

/-- Calculate |Φ(±p/q) − 1/2| directly, avoiding
the formation of p/(q√2). -/
def displacement (p q : Nat) : Expr :=
  let e := Expr.exp (p*p) (2*q*q)
  let a := Expr.times (.rat p q) (.series (gaussian (p*p) (q*q)))
  ratio a (.times e (.root (.times (.rat 2 1) pi)))

def cdf (x : Nat) : Expr :=
  let d := displacement (units x) scale32
  if binary32.sign ≤ x then .minus (.rat 1 2) d else .plus (.rat 1 2) d

def a32 (x : Nat) := Expr.rat (units x) scale32
def expSquare (x : Nat) := Expr.exp (units x * units x) (scale32 * scale32)

def erfMag (x : Nat) : Expr :=
  let p := units x
  let q := scale32
  let s := Expr.series (gaussian (2*p*p) (q*q))
  ratio (.times (.rat (2*p) q) s) (.times (expSquare x) (.root pi))

def erfc (x : Nat) : Expr :=
  if binary32.sign ≤ x then .plus (.rat 1 1) (erfMag x)
  else .minus (.rat 1 1) (erfMag x)

/-- For positive a ≥ 2 use the Laplace continued fraction. Its
successive numerators after normalization are n/(2a²). -/
def erfcx (x : Nat) : Expr :=
  let p := units x
  let q := scale32
  if x < binary32.sign ∧ 2*q ≤ p then
    ratio (.fraction (q*q) (2*p*p)) (.times (a32 x) (.root pi))
  else .times (expSquare x) (erfc x)

inductive Op where
  | atan | atanPi | atanOverX | erf | erfc | erfcx | cdf | gelu | density
  | cauchyCdf | cauchyDensity | logCauchyDensity

def domainOf (op : Op) (x : Nat) : Bool :=
  decide (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf) &&
  match op with
  | .atanOverX => decide (0 < units x)
  | _ => true

def formulaOf (op : Op) (x : Nat) : Result :=
  let neg := decide (binary32.sign ≤ x)
  let atn := atan (units x) scale32
  let angle := ratio atn pi
  let a := a32 x
  let d := Expr.times pi (.plus (.rat 1 1) (.times a a))
  match op with
  | .atan => ⟨neg,false,atn⟩
  | .atanPi => ⟨neg,false,angle⟩
  | .atanOverX => ⟨false,false,ratio atn a⟩
  | .erf => ⟨neg,false,erfMag x⟩
  | .erfc => ⟨false,false,erfc x⟩
  | .erfcx => ⟨false,false,erfcx x⟩
  | .cdf => ⟨false,false,cdf x⟩
  | .gelu => ⟨neg,false,.times a (cdf x)⟩
  | .density =>
    let e := Expr.exp (units x * units x) (2 * scale32 * scale32)
    ⟨false,false,.inverse (.times (.root (.times (.rat 2 1) pi)) e)⟩
  | .cauchyCdf =>
    ⟨false,false,if neg then .minus (.rat 1 2) angle else .plus (.rat 1 2) angle⟩
  | .cauchyDensity => ⟨false,false,.inverse d⟩
  | .logCauchyDensity => ⟨true,true,d⟩

def rounded (f : Format) (op : Op) (x r : Nat) :=
  let z := formulaOf op x
  domainOf op x = true ∧ offset f z ≤ r ∧ magnitude z.logarithm f z.body (r - offset f z)

theorem rounded_unique {f : Format} {op : Op} {x r s : Nat}
    (hr : rounded f op x r) (hs : rounded f op x s) : r = s := by
  have a := hr.2.1
  have b := hs.2.1
  have h := unique hr.2.2 hs.2.2
  omega

def testAt (k : Nat) (f : Format) (op : Op) (x r : Nat) : Bool :=
  let z := formulaOf op x
  domainOf op x && decide (offset f z ≤ r) &&
    test (2^(2*k+96)) k z.logarithm f z.body (r - offset f z)

theorem atPrecision {k : Nat} {f : Format} {op : Op} {x r : Nat} (h : testAt k f op x r) :
    rounded f op x r := by
  simp only [testAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,ActivationBoundary.sound (Nat.pow_pos (by decide)) h.2⟩

def precision : Op → Nat
  | .erfc | .cdf | .gelu => 320
  | .cauchyCdf | .erfcx => 224
  | _ => 128

def cert (f : Format) (op : Op) (x r : Nat) := testAt (precision op) f op x r

theorem certified {f : Format} {op : Op} {x r : Nat}
    (h : cert f op x r) : rounded f op x r :=
  atPrecision (k := precision op) h

end AsIf.Gaussian
