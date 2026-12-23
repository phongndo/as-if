import AsIf.MathCore.ErffPoly
import AsIf.MathCore.ErfcfTable

/-!
`M(x) = ∫_x^∞ exp(-c*t^2/2) dt / exp(-c*x^2/2)` for `c = 1` and `c = 2`, and the Gaussian, at the points
`i/32`. The kernel walks from the largest point down to 0, where the error shrinks with every step. Around each point
a Taylor polynomial solves the differential equation `y' = a*x*y + b` up to a small residual.
-/

namespace AsIf.Mills
open Packed Poly Sweep Erf EFT.Lane
open Cell (forceInts forceInts_eq)
set_option exponentiation.threshold 6000

variable {α : Type}

/-! ### Polynomial solutions of a linear differential equation -/

/-- The coefficients of `t^n` and above for `y' = a*x*y + b` at `x = X/2^s + t/2^r`. `p` and `c` are the last two, and
`b` is in units of `2^-(s+r)` of theirs. -/
def grow (a X : Int) (s r : Nat) : Nat → Nat → Int → Int → Int → List Int
  | 0, _, _, c, _ => [c]
  | k+1, n, p, c, b =>
    c :: grow a X s r k (n+1) c ((a*X*c*2^r + a*p*2^s + b)/(((n+1)*2^(s+2*r) : Nat) : Int)) 0

noncomputable def growI (a X : Int) (s r : Nat) : Nat → Nat → Int → Int → Int → (List Int → α) → α
  | 0, _, _, c, _, f => f [c]
  | k+1, n, p, c, b, f => forceInt ((a*X*c*2^r + a*p*2^s + b)/(((n+1)*2^(s+2*r) : Nat) : Int)) fun d =>
    growI a X s r k (n+1) c d 0 fun l => f (c::l)

theorem growI_eq (a X : Int) (s r k n : Nat) (p c b : Int) (f : List Int → α) :
    growI a X s r k n p c b f = f (grow a X s r k n p c b) := by
  induction k generalizing n p c b f with
  | zero => rfl
  | succ k ih => simp only [growI, forceInt_eq, ih, grow]

/-- The coefficients of `y' - a*x*y - b`, in units of `2^-(s+r)` of those of `y`. -/
def resid (a X : Int) (s r : Nat) : Nat → Int → Int → List Int → List Int
  | _, p, b, [] => [-(a*p*2^s) - b]
  | n, p, b, c::l => (((n+1 : Nat) : Int)*l.headD 0*2^(s+2*r) - a*X*c*2^r - a*p*2^s - b) :: resid a X s r (n+1) c 0 l

noncomputable def residN (a X : Int) (s r : Nat) : Nat → Int → Int → List Int → Nat → (Nat → α) → α
  | _, p, b, [], k, f => forceNat ((-(a*p*2^s) - b).natAbs + k) f
  | n, p, b, c::l, k, f =>
    forceNat ((((n+1 : Nat) : Int)*l.headD 0*2^(s+2*r) - a*X*c*2^r - a*p*2^s - b).natAbs + k) fun k =>
    residN a X s r (n+1) c 0 l k f

theorem residN_eq (a X : Int) (s r n : Nat) (p b : Int) (l : List Int) (k : Nat) (f : Nat → α) :
    residN a X s r n p b l k f = f (total (resid a X s r n p b l) + k) := by
  induction l generalizing n p b k with
  | nil => simp only [residN, forceNat_eq, resid, total, Nat.add_zero]
  | cons c l ih => simp only [residN, forceNat_eq, ih, resid, total]; congr 1; omega

/-- The antiderivative divided by `t`, for `dx = dt/2^r`. -/
def integral (r : Nat) : Nat → List Int → List Int
  | _, [] => []
  | n, c::l => c/(((n+1)*2^r : Nat) : Int) :: integral r (n+1) l

/-! ### The tables -/

def ratioT (c : Nat) : List Nat := cond (Nat.beq c 2) ratio2 ratio1
def gaussT (c : Nat) : List (Nat × Nat) := cond (Nat.beq c 2) gauss2 gauss1

/-- `M(i/32)` in units of `2^-110`, and the Gaussian as `a*2^-(110+e)`. -/
def ratioAt (c i : Nat) : Nat := (ratioT c).getD i 0
def gaussAt (c i : Nat) : Nat × Nat := (gaussT c).getD i (0, 0)

/-- The Gaussian around `X/2^s`, divided by its value there. -/
def gaussCell (c X s r : Nat) : List Int := grow (-c) X s r 26 0 0 (2^110) 0

/-- One step of the walk. `η` bounds the error of `M((i+1)/32)`, and the bound for `M(i/32)` goes to `f`. -/
noncomputable def stepOk (c i η : Nat) (f : Nat → Bool) : Bool :=
  growI (-c) i 5 5 26 0 0 (2^110) 0 fun C => residN (-c) i 5 5 0 0 0 C 0 fun t => Arc.evalI C 1 fun g =>
  forceInts (integral 5 0 C) fun S => Arc.evalI S 1 fun I =>
  forceNat (ratioAt c i) fun M0 => forceNat (ratioAt c (i+1)) fun M1 =>
  forceNat (gaussAt c i).1 fun a0 => forceNat (gaussAt c (i+1)).1 fun a1 =>
  forceNat (gaussAt c i).2 fun e0 => forceNat (gaussAt c (i+1)).2 fun e1 =>
  Nat.ble t (2^27) && decide (2^108 ≤ g) && decide (g ≤ 2^110) && Nat.ble M1 (2^111) && Nat.ble η (2^110) &&
  decide ((I*2^110 + g*M1 - M0*2^110).natAbs ≤ 2^114) && Nat.ble e0 e1 && Nat.ble (2^110) a1 && Nat.ble a1 (2^111) &&
  decide ((a0*g*2^(e1-e0) - a1*2^110).natAbs ≤ 2^120) && forceNat ((g.toNat*η)/2^110 + 2^16) f

/-- What a step checks. -/
structure Good (c i : Nat) : Prop where
  tot : total (resid (-c) i 5 5 0 0 0 (gaussCell c i 5 5)) ≤ 2^27
  low : 2^108 ≤ eval (gaussCell c i 5 5) 1
  high : eval (gaussCell c i 5 5) 1 ≤ 2^110
  next : ratioAt c (i+1) ≤ 2^111
  step : (eval (integral 5 0 (gaussCell c i 5 5)) 1 * 2^110 + eval (gaussCell c i 5 5) 1 * ratioAt c (i+1) -
    ratioAt c i * 2^110).natAbs ≤ 2^114
  e : (gaussAt c i).2 ≤ (gaussAt c (i+1)).2
  a0 : 2^110 ≤ (gaussAt c (i+1)).1
  a1 : (gaussAt c (i+1)).1 ≤ 2^111
  gauss : ((gaussAt c i).1 * eval (gaussCell c i 5 5) 1 * 2^((gaussAt c (i+1)).2-(gaussAt c i).2) -
    (gaussAt c (i+1)).1 * 2^110).natAbs ≤ 2^120

/-- The error bound after a step. -/
def nextErr (c i η : Nat) : Nat := ((eval (gaussCell c i 5 5) 1).toNat*η)/2^110 + 2^16

theorem step_spec {c i η : Nat} {f : Nat → Bool} (h : stepOk c i η f = true) :
    Good c i ∧ η ≤ 2^110 ∧ f (nextErr c i η) = true := by
  simp only [stepOk, growI_eq, residN_eq, Arc.evalI_eq, forceInts_eq, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq,
    Nat.ble_eq, Nat.add_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tot, low⟩, high⟩, next⟩, small⟩, step⟩, e⟩, a0⟩, a1⟩, gauss⟩, rest⟩ := h
  exact ⟨⟨tot, low, high, next, step, e, a0, a1, gauss⟩, small, rest⟩

/-- The walk from `b+k` down to `b`. Up to the index `lim` the error is at most `2^24` units. -/
noncomputable def walk (c lim b : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k+1, η => stepOk c (b+k) η fun η => (Nat.blt lim (b+k) || Nat.ble η (2^24)) && walk c lim b k η

/-- The first index and the last one that is used. -/
def topOf (c : Nat) : Nat := cond (Nat.beq c 2) 416 592
def limOf (c : Nat) : Nat := cond (Nat.beq c 2) 332 470

/-- The first part of the walk starts with `M(x) ≤ 1/(c*x)`. -/
noncomputable def walkTop (c b k : Nat) : Bool :=
  forceNat (ratioAt c (b+k)) fun M => Nat.ble (32*2^110) ((M+1)*(c*(b+k))) && walk c (limOf c) b k (M+1)
/-- The other parts start with the bound that the part above leaves. -/
noncomputable def walkPart (c b k : Nat) : Bool := walk c (limOf c) b k (2^24)

theorem walkTop_spec {c b k : Nat} (h : walkTop c b k = true) :
    32*2^110 ≤ (ratioAt c (b+k)+1)*(c*(b+k)) ∧ walk c (limOf c) b k (ratioAt c (b+k)+1) = true := by
  simp only [walkTop, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact h

theorem gauss_start : ∀ c, c = 1 ∨ c = 2 → gaussAt c 0 = (2^110, 0) := by
  rintro c (rfl | rfl) <;> decide +kernel

theorem grow_length (a X : Int) (s r k n : Nat) (p c b : Int) : (grow a X s r k n p c b).length = k+1 := by
  induction k generalizing n p c b with
  | zero => rfl
  | succ k ih => rw [grow, List.length_cons, ih]

theorem integral_length (r n : Nat) (l : List Int) : (integral r n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons c l ih => rw [integral, List.length_cons, ih, List.length_cons]

/-- `∫_x^∞` of the Gaussian around `i/32`, divided by the Gaussian at `i/32`. -/
def tailPoly (c i : Nat) : List Int := (ratioAt c i : Int) :: (integral 5 0 (gaussCell c i 5 5)).map fun a => -a

noncomputable def tailI (c i : Nat) (f : List Int → α) : α :=
  growI (-c) i 5 5 26 0 0 (2^110) 0 fun C => forceInts ((ratioAt c i : Int) :: (integral 5 0 C).map fun a => -a) f

theorem tailI_eq (c i : Nat) (f : List Int → α) : tailI c i f = f (tailPoly c i) := by
  simp only [tailI, growI_eq, forceInts_eq, tailPoly, gaussCell]

/-- `M` itself around `i/32`, for `x = i/32 + t/2^r`. -/
def ratioCell (c i r : Nat) : List Int := grow c i 5 r 30 0 0 (ratioAt c i) (-2^(115+r))

/-- Its residual, in units of `2^-110`. -/
noncomputable def ratioOk (c i r : Nat) : Bool :=
  growI c i 5 r 30 0 0 (ratioAt c i) (-2^(115+r)) fun C => residN c i 5 r 0 0 (-2^(115+r)) C 0 fun t =>
  Nat.ble t (2^(24+r))

end AsIf.Mills
