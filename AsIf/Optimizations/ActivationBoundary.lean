import AsIf.Optimizations.ExpExpr
import AsIf.Optimizations.LogBoundary

/-!
Round a nonnegative rational expression in exponentials, or its logarithm.
The exact cuts use all sufficiently late terms of the Euler sequences.
The checker reduces infinitely many strict comparisons to two adjacent
bounds. No sign or domain property of a C implementation is assumed.
-/

namespace AsIf.ActivationBoundary
open Grid Format ExpCut ExpExpr Exp2Boundary StrictRound

def threshold (logarithm : Bool) (f : Format) (p : Nat) : Expr :=
  if logarithm then .exp p (divisor f) else .rat p (divisor f)

def ordered (a b : Expr) : Prop :=
  ∀ j, 0 < (eval j a).d ∧ 0 < (eval j b).d ∧ le (eval j a) (eval j b)

theorem threshold_mono (logarithm : Bool) (f : Format) {p r : Nat} (h : p ≤ r) :
    ordered (threshold logarithm f p) (threshold logarithm f r) := by
  intro j
  have hd : 0 < divisor f := Nat.pow_pos (by decide)
  cases logarithm
  · exact ⟨hd, hd, Nat.mul_le_mul_right _ h⟩
  · exact ⟨lower_pos hd _ _, lower_pos hd _ _, arg_mono h _ _⟩

/-- A cut may pass through an increasing change of scale, for example
an exponential for logarithms. For logarithms also require separation
at zero, to fix the sign even for underflow. -/
def cell (logarithm : Bool) (f : Format) (t : Nat → Expr) (e : Expr) (r : Nat) : Prop :=
  (logarithm = true → separated (t 0) e) ∧
  inCell f (fun p => separated (t p) e) (fun p => separated e (t p)) r

theorem cell_unique {logarithm : Bool} {f : Format} {t : Nat → Expr} {e : Expr} {r s : Nat}
    (hr : cell logarithm f t e r) (hs : cell logarithm f t e s) : r = s :=
  StrictRound.unique (fun _ => asymm) hr.2 hs.2

/-- At the right endpoint an underestimate u of the threshold t suffices.
This permits a cap on the exponent in a large upper comparison. -/
def probe (B k : Nat) (logarithm : Bool) (f : Format) (t u : Nat → Expr)
    (e : Expr) (r : Nat) : Bool :=
  decide (r ≤ f.inf) &&
  (decide (r ≠ 0) || !logarithm || check B k (t 0) e) &&
  (decide (r = 0) || check B k (t (midpoint f (r-1))) e) &&
  (decide (r = f.inf) || check B k e (u (midpoint f r)))

theorem probe_sound {B k : Nat} {logarithm : Bool} {f : Format} {t u : Nat → Expr}
    {e : Expr} {r : Nat} (hb : 0 < B)
    (mono : ∀ {p q}, p ≤ q → ordered (t p) (t q))
    (under : ∀ {p q}, p ≤ q → ordered (u p) (t q))
    (h : probe B k logarithm f t u e r) : cell logarithm f t e r := by
  simp only [probe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf, pos⟩, low⟩, high⟩ := h
  constructor
  · intro hl
    rcases pos with (nz | no) | yes
    · rcases low with z | low
      · contradiction
      · apply smaller (checked hb low)
        intro j
        have t := mono (Nat.zero_le (midpoint f (r-1))) j
        exact ⟨t.1,t.2.2⟩
    · simp [hl] at no
    · exact checked hb yes
  refine ⟨hf, fun i hfin => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rcases low with z | low
    · omega
    · apply smaller (checked hb low)
      intro j
      have t := mono (mid_mono f (show i ≤ r-1 by omega)) j
      exact ⟨t.1,t.2.2⟩
  · rcases high with sat | high
    · omega
    · apply bigger (checked hb high)
      intro j
      exact (under (mid_mono f hi) j).2

def magnitude (logarithm : Bool) (f : Format) := cell logarithm f (threshold logarithm f)

theorem unique {logarithm : Bool} {f : Format} {e : Expr} {r s : Nat}
    (hr : magnitude logarithm f e r) (hs : magnitude logarithm f e s) : r = s :=
  cell_unique hr hs

def test (B k : Nat) (logarithm : Bool) (f : Format) :=
  probe B k logarithm f (threshold logarithm f) (threshold logarithm f)

theorem sound {B k : Nat} {logarithm : Bool} {f : Format} {e : Expr} {r : Nat}
    (hb : 0 < B) (h : test B k logarithm f e r) : magnitude logarithm f e r :=
  probe_sound hb (threshold_mono _ _) (threshold_mono _ _) h

/-- Sign, whether to take a logarithm, and the expression of the
nonnegative magnitude (or of its exponential). -/
structure Result where
  neg : Bool
  logarithm : Bool
  body : Expr

inductive Op where
  | exp | expm1 | sigmoid | silu | softplus | logsigmoid | mish
  | tanh | sinh | cosh | coshm1 | sech | logcosh
  | sigmoidDeriv | tanhDeriv | tanhOverX | sinhOverX | exprel
  | expNegSq | softsign | elu | laplaceCdf | logit | log1mexp | invsoftplus

def units (x : Nat) := value binary32.n (x % binary32.sign)
def scale32 : Nat := 2^binary32.q

/-- Finite binary32 arguments. Omit zeros where a separate limiting
value or zero-sign rule applies. -/
def domain (op : Op) (x : Nat) : Bool :=
  decide (x < 2 * binary32.sign ∧ x % binary32.sign < binary32.inf) &&
  match op with
  | .logit => decide (0 < x ∧ x < 0x3f800000)
  | .log1mexp | .invsoftplus => decide (0 < x ∧ x < binary32.sign)
  | .exprel | .tanhOverX | .sinhOverX => decide (0 < units x)
  | _ => true

def ratio (a b : Expr) : Expr := .times a (.inverse b)

/-- Evaluate sign and magnitude algebraically. The exponential in the
expression language takes a *nonnegative* argument. The Mish identity
uses w = exp(x)(exp(x)+2) and tanh(ln(1+exp(x))) = w/(w+2).
For invsoftplus, either sign is allowed to succeed only when the
claimed log magnitude has an argument strictly greater than one. -/
def formula (op : Op) (x : Nat) : Result :=
  let m := units x
  let neg := decide (binary32.sign ≤ x)
  let a := Expr.rat m scale32
  let one := Expr.rat 1 1
  let two := Expr.rat 2 1
  let e := Expr.exp m scale32
  let t := Expr.inverse e
  let y := if neg then t else e
  let sig := Expr.inverse (.plus one (if neg then e else t))
  let delta := if neg then Expr.minus one t else Expr.minus e one
  let sh := ratio (.minus e t) two
  let ch := ratio (.plus e t) two
  let th := ratio (.minus e t) (.plus e t)
  match op with
  | .exp => ⟨false,false,y⟩
  | .expm1 => ⟨neg,false,delta⟩
  | .sigmoid => ⟨false,false,sig⟩
  | .silu => ⟨neg,false,.times a sig⟩
  | .softplus => ⟨false,true,.plus one y⟩
  | .logsigmoid => ⟨true,true,.plus one (if neg then e else t)⟩
  | .mish =>
    let w := Expr.times y (.plus y two)
    ⟨neg,false,.times a (ratio w (.plus w two))⟩
  | .tanh => ⟨neg,false,th⟩
  | .sinh => ⟨neg,false,sh⟩
  | .cosh => ⟨false,false,ch⟩
  | .coshm1 => ⟨false,false,.minus ch one⟩
  | .sech => ⟨false,false,.inverse ch⟩
  | .logcosh => ⟨false,true,ch⟩
  | .sigmoidDeriv => ⟨false,false,.inverse (.plus two (.plus e t))⟩
  | .tanhDeriv => ⟨false,false,.inverse (.times ch ch)⟩
  | .tanhOverX => ⟨false,false,ratio th a⟩
  | .sinhOverX => ⟨false,false,ratio sh a⟩
  | .exprel => ⟨false,false,ratio delta a⟩
  | .expNegSq => ⟨false,false,.inverse (.exp (m*m) (scale32*scale32))⟩
  | .softsign => ⟨neg,false,ratio a (.plus one a)⟩
  | .elu => ⟨neg,false,if neg then delta else a⟩
  | .laplaceCdf =>
    let h := ratio t two
    ⟨false,false,if neg then h else .minus one h⟩
  | .logit =>
    if m*2 < scale32 then ⟨true,true,.rat (scale32-m) m⟩
    else ⟨false,true,.rat m (scale32-m)⟩
  | .log1mexp => ⟨true,true,.inverse (.minus one t)⟩
  | .invsoftplus =>
    if x < 0x3f317218 then ⟨true,true,.inverse delta⟩
    else ⟨false,true,delta⟩

def offset (f : Format) (z : Result) := if z.neg then f.sign else 0

def rounded (f : Format) (op : Op) (x r : Nat) :=
  let z := formula op x
  domain op x = true ∧ offset f z ≤ r ∧ magnitude z.logarithm f z.body (r - offset f z)

theorem rounded_unique {f : Format} {op : Op} {x r s : Nat}
    (hr : rounded f op x r) (hs : rounded f op x s) : r = s := by
  have a := hr.2.1
  have b := hs.2.1
  have h := unique hr.2.2 hs.2.2
  omega

def cert (f : Format) (op : Op) (x r : Nat) : Bool :=
  let z := formula op x
  domain op x && decide (offset f z ≤ r) &&
    test (2^352) 128 z.logarithm f z.body (r - offset f z)

theorem certified {f : Format} {op : Op} {x r : Nat} (h : cert f op x r) :
    rounded f op x r := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,sound (Nat.pow_pos (by decide)) h.2⟩

end AsIf.ActivationBoundary
