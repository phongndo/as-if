import AsIf.MathCore.StirlingModel

/-! Taylor models of the trigamma function on pieces of a binade, and the sweeps over the binades. -/

namespace AsIf.Trigamma
open Sweep Packed Poly EFT.Lane Stirling
open Cell (forceInts forceInts_eq)

variable {α : Type} (M K : Nat)

/-- The coefficients of the odd powers of the Stirling series from `B₁₂` down to `B₂`. -/
def bernoulli : List Int :=
  [-(691*(M:Int))/2730, 5*(M:Int)/66, -(M:Int)/30, (M:Int)/42, -(M:Int)/30, (M:Int)/6]

/-- The Stirling series at `w = 1/y`. The error covers the rest of the series, `3617/510*w^17`. -/
def tail (w : Model) : Model :=
  let u := w.mul M K w
  let p := horner M K u (bernoulli M) (Model.const (7*(M:Int)/6))
  ((w.add (u.div 2)).add ((w.mul M K u).mul M K p)).add ⟨[], 8*w.hi^17/M^16 + 1⟩

noncomputable def tailF (w : Model) (f : Model → α) : α :=
  mulF M K w w fun u => forceInts (bernoulli M) fun B => forceInt (7*(M:Int)/6) fun c =>
  hornerF M K u B (Model.const c) fun p => mulF M K w u fun v => mulF M K v p fun q =>
  divF u 2 fun h => addF w h fun s => addF s q fun r => forceNat (8*w.hi^17/M^16 + 1) fun e => addF r ⟨[], e⟩ f

theorem tailF_eq (w : Model) (f : Model → α) : tailF M K w f = f (tail M K w) := by
  simp only [tailF, mulF_eq, forceInts_eq, forceInt_eq, hornerF_eq, divF_eq, addF_eq, forceNat_eq, tail]

/-- `r + trigamma (y/N)` for `y = A + H*v`, by `n` steps of the recurrence. -/
def from1 (N : Nat) (H : Int) (n A : Nat) (r : Model) : Model :=
  shifts M K N H n A (r.add (tail M K (recip M K N H (A+n*N)).1))

noncomputable def from1F (N : Nat) (H : Int) (n A : Nat) (r : Model) (f : Model → α) : α :=
  forceNat (A+n*N) fun B => recipF M K N H B fun w _ => tailF M K w fun t => addF r t fun r => shiftsF M K N H n A r f

theorem from1F_eq (N : Nat) (H : Int) (n A : Nat) (r : Model) (f : Model → α) :
    from1F M K N H n A r f = f (from1 M K N H n A r) := by
  simp only [from1F, forceNat_eq, recipF_eq, tailF_eq, addF_eq, shiftsF_eq, from1]

/-- `trigamma (y/N)` for `y = A + H*v`, and `trigamma (-y/N)` for `2*y < N`. -/
def model (neg : Bool) (N H n A : Nat) : Model :=
  bif neg then from1 M K N (-(H:Int)) n (N-A) (recip M K N H A).2 else from1 M K N H n A ⟨[], 0⟩

noncomputable def modelF (neg : Bool) (N H n A : Nat) (f : Model → α) : α :=
  cond neg (forceNat (N-A) fun B => recipF M K N H A fun _ s => from1F M K N (-(H:Int)) n B s f) (from1F M K N H n A ⟨[], 0⟩ f)

theorem modelF_eq (neg : Bool) (N H n A : Nat) (f : Model → α) : modelF M K neg N H n A f = f (model M K neg N H n A) := by
  cases neg <;> simp only [modelF, forceNat_eq, recipF_eq, from1F_eq, model, Bool.cond_true, Bool.cond_false]

/-- The inputs `±2^E*(1 + i/2^23)` with `E = b - 64`, as `±(2^23+i)*s/N`. -/
structure Binade where
  neg : Bool
  b : Nat
  /-- steps of the recurrence -/
  n : Nat
  K : Nat
  /-- a guess of the first exponent of the results in units of `2^-P` -/
  h : Nat
  shape : Shape
  skip : List Nat

def Binade.s (u : Binade) : Nat := 2^(u.b-64)
def Binade.N (u : Binade) : Nat := 2^(23+(64-u.b))

/-- The model of the inputs from `j*2^l` on, and the conditions for its use. -/
noncomputable def Binade.at (u : Binade) (M : Nat) (j : Nat) (f : Model → Bool) : Bool :=
  forceNat (2^(u.shape.l-1)*u.s) fun H => forceNat ((2^23 + j*2^u.shape.l + 2^(u.shape.l-1))*u.s) fun A =>
  forceNat u.N fun N => Nat.ble (2*H) A && cond u.neg (Nat.blt (A+2*H) N) true && modelF M u.K u.neg N H u.n A f

/-- Pieces `j, ..., j+n-1`. -/
noncomputable def Binade.walk (u : Binade) (M : Nat) (S : Moments) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, j, h => u.at M j fun a => pick h a.hi fun h => u.shape.piece S a (j*2^u.shape.l) h u.skip &&
      forceNat (j+1) fun j => u.walk M S n j h

noncomputable def Binade.part (u : Binade) (j n : Nat) : Bool :=
  Nat.ble 1 u.shape.l && Nat.ble u.shape.eps (2^30) && forceNat (2^u.shape.P) fun M =>
  forceMoments (moments (Cell.width u.shape.k u.shape.t) u.shape.k) fun S => u.walk M S n j u.h

end AsIf.Trigamma
