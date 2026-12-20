import AsIf.Optimizations.Gaussian

/-!
Rounding a²/c + ln(z), for z > 1. Evaluate the rational difference
between the midpoint and a²/c exactly *before* exponentiation. Negative
differences are replaced by zero, since the log part is positive. In
the upper check only, an exponent above 384 may be decreased to 384.
Neither change can supply a spurious strict separation.
-/

namespace AsIf.ShiftedLog
open Format ExpCut ExpExpr Exp2Boundary ActivationBoundary

structure Target where
  neg : Bool
  n : Nat
  d : Nat
  body : Expr

def displacement (z : Target) (f : Format) (p : Nat) := p*z.d - z.n*divisor f

def axis (z : Target) (f : Format) (p : Nat) :=
  Expr.exp (displacement z f p) (z.d*divisor f)

def capped (z : Target) (f : Format) (p : Nat) :=
  Expr.exp (min (displacement z f p) (384*(z.d*divisor f))) (z.d*divisor f)

private theorem mono {z : Target} (h : 0 < z.d) (f : Format) {p q : Nat} (leq : p ≤ q) :
    ordered (axis z f p) (axis z f q) := by
  have hd := Nat.mul_pos h (show 0 < divisor f from Nat.pow_pos (by decide))
  exact fun _ => ⟨lower_pos hd _ _,lower_pos hd _ _,
    arg_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ leq) _) _ _⟩

private theorem under {z : Target} (h : 0 < z.d) (f : Format) {p q : Nat} (leq : p ≤ q) :
    ordered (capped z f p) (axis z f q) := by
  have hd := Nat.mul_pos h (show 0 < divisor f from Nat.pow_pos (by decide))
  exact fun _ => ⟨lower_pos hd _ _,lower_pos hd _ _,arg_mono
    (Nat.le_trans (Nat.min_le_left ..) (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ leq) _)) _ _⟩

inductive Op where
  | logCdf | logErfc | logDensity

/-- The Laplace fraction represents the right tail directly. Its parameter
is 1/a² for the normal CDF and 1/(2a²) for erfc. In the central region
use the positive erf series. -/
def formulaOf (op : Op) (x : Nat) : Target :=
  let m := units x
  let p := m*m
  let q := scale32*scale32
  let a := Gaussian.a32 x
  let norm := Expr.root (.times (.rat 2 1) Gaussian.pi)
  match op with
  | .logCdf =>
    if binary32.sign ≤ x ∧ 4*scale32 ≤ m then
      ⟨true,p,2*q,ratio (.times norm a) (.fraction q p)⟩
    else ⟨true,0,1,.inverse (Gaussian.cdf x)⟩
  | .logErfc =>
    if binary32.sign ≤ x then ⟨false,0,1,Gaussian.erfc x⟩
    else if 3*scale32 ≤ m then
      ⟨true,p,q,ratio (.times (.root Gaussian.pi) a) (.fraction q (2*p))⟩
    else ⟨true,0,1,.inverse (Gaussian.erfc x)⟩
  | .logDensity => ⟨true,p,2*q,norm⟩

def offsetOf (f : Format) (z : Target) := if z.neg then f.sign else 0

def valid (x : Nat) (f : Format) (z : Target) (r : Nat) :=
  decide (x < 2*binary32.sign ∧ x % binary32.sign < binary32.inf ∧
    0 < z.d ∧ offsetOf f z ≤ r)

def rounded (f : Format) (op : Op) (x r : Nat) :=
  let z := formulaOf op x
  valid x f z r = true ∧ cell true f (axis z f) z.body (r - offsetOf f z)

theorem unique {f : Format} {op : Op} {x r s : Nat}
    (hr : rounded f op x r) (hs : rounded f op x s) : r = s := by
  have a := hr.1
  have b := hs.1
  simp only [valid,decide_eq_true_eq] at a b
  have h := cell_unique hr.2 hs.2
  omega

def cert (f : Format) (op : Op) (x r : Nat) : Bool :=
  let z := formulaOf op x
  let k := if x < binary32.sign ∧ units x ≥ 4*scale32 then 336 else 160
  valid x f z r && probe (2^(2*k+96)) k true f (axis z f) (capped z f) z.body (r-offsetOf f z)

theorem certified {f : Format} {op : Op} {x r : Nat}
    (h : cert f op x r) : rounded f op x r := by
  simp only [cert,Bool.and_eq_true] at h
  have hx := h.1
  simp only [valid,decide_eq_true_eq] at hx
  exact ⟨h.1,probe_sound (Nat.pow_pos (by decide)) (mono hx.2.2.1 f) (under hx.2.2.1 f) h.2⟩

theorem missed_tails :
    rounded binary32 .logCdf 0xcb000800 0xd6001001 ∧
    rounded binary32 .logCdf 0xdf800000 0xff000000 ∧
    rounded binary32 .logErfc 0x4b000800 0xd6801001 :=
  ⟨certified (by decide +kernel),certified (by decide +kernel),certified (by decide +kernel)⟩

end AsIf.ShiftedLog
