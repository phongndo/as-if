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

def normcdf (f : Format) (x y : Nat) :=
  x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf ∧ magnitude false f (cdf x) y

def cert (f : Format) (x y : Nat) : Bool :=
  decide (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf) &&
  test (2^352) 128 false f (cdf x) y

theorem certified {f : Format} {x y : Nat} (h : cert f x y) : normcdf f x y := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,ActivationBoundary.sound (Nat.pow_pos (by decide)) h.2⟩


end AsIf.Gaussian
