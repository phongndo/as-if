import AsIf.MathCore.Atanh
import AsIf.MathCore.AsinCell

/-!
The inverse hyperbolic tangent on a chain of pieces from 0 to almost 1. On each piece it is a Taylor polynomial.
The checks use its derivative `1/(1-x^2)` and the values where two pieces meet, so the numbers of the table need no
proof of their own. The sweeps keep the polynomials away from the rounding midpoints, except at listed inputs.
-/

namespace AsIf.Atanh
open Packed Poly Sweep EFT EFT.Lane MathCore
open Cell (moveI moveI_eq forceInts forceInts_eq)
open Arc (lineFrom evalI evalI_eq)
open Asinh (goodAt)

set_option exponentiation.threshold 2000

/-- The coefficients `k, k+1, ...` of `2^100*atanh ((C + R*z)/2^h)` in `z`, for `A = 2^h - C` and `B = 2^h + C`:
`((R/A)^k - (-R/B)^k)/(2*k)`. `a` and `b` are the powers before `k`. -/
def terms (A B R : Int) : Nat → Nat → Int → Int → List Int
  | 0, _, _, _ => []
  | n+1, k, a, b => (a*R/A - -(b*R)/B)/((2*k : Nat) : Int) :: terms A B R n (k+1) (a*R/A) (-(b*R)/B)

noncomputable def termsF {α : Type} (A B R : Int) : Nat → Nat → Int → Int → (List Int → α) → α
  | 0, _, _, _, f => f []
  | n+1, k, a, b, f => forceInt (a*R/A) fun a => forceInt (-(b*R)/B) fun b =>
    forceInt ((a - b)/((2*k : Nat) : Int)) fun c => termsF A B R n (k+1) a b fun l => f (c::l)

theorem termsF_eq {α : Type} (A B R : Int) (n k : Nat) (a b : Int) (f : List Int → α) :
    termsF A B R n k a b f = f (terms A B R n k a b) := by
  induction n generalizing k a b f with
  | zero => rfl
  | succ n ih => simp only [termsF, forceInt_eq, ih, terms]

theorem terms_length (A B R : Int) (n k : Nat) (a b : Int) : (terms A B R n k a b).length = n := by
  induction n generalizing k a b with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

/-- The inputs `X/2^h` for `lo ≤ X < hi`. The polynomial has the degree `deg`, the centre `C/2^h`, the radius
`2^r/2^h` and the constant term `base`. In units of `2^-100`, its derivative is right within `eps` and its value
within `err`. The results lie between `2^24/2^g` and `2^25/2^g`. Blocks of `2^k` inputs keep the distance `D` from
the midpoints, except at the offsets in `skip`. -/
structure Piece where
  h : Nat
  C : Nat
  r : Nat
  deg : Nat
  base : Int
  eps : Nat
  err : Nat
  lo : Nat
  hi : Nat
  g : Nat
  k : Nat
  D : Nat
  skip : List Nat

variable (p : Piece)

def Piece.line : List Int :=
  p.base :: terms ((2^p.h - p.C : Nat) : Int) ((2^p.h + p.C : Nat) : Int) ((2^p.r : Nat) : Int) p.deg 1 (2^100) (2^100)

noncomputable def Piece.withLine {α : Type} (f : List Int → α) : α :=
  forceInt ((2^p.h - p.C : Nat) : Int) fun A => forceInt ((2^p.h + p.C : Nat) : Int) fun B =>
  forceInt ((2^p.r : Nat) : Int) fun R => termsF A B R p.deg 1 (2^100) (2^100) fun l => f (p.base::l)

theorem Piece.withLine_eq {α : Type} (f : List Int → α) : p.withLine f = f p.line := by
  simp only [Piece.withLine, forceInt_eq, termsF_eq]; rfl

theorem Piece.line_length : p.line.length = p.deg + 1 := by
  rw [Piece.line, List.length_cons, terms_length]

/-- `2^r` to the degree, the scale of a value at an integer. -/
def Piece.scale : Nat := 2^(p.r*p.deg)

/-- The polynomial at the input `X/2^h`, in units of `2^-100/scale`. -/
def Piece.at (X : Nat) : Int := eval (lineFrom p.r p.deg p.line) ((X : Int) - p.C)

/-! The derivative. -/

def addL : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | c::a, d::b => (c+d) :: addL a b

def mulL : List Int → List Int → List Int
  | [], _ => []
  | c::a, b => addL (b.map (c*·)) (0 :: mulL a b)

def derive : List Int → List Int
  | [] => []
  | _::l => addL l (0 :: derive l)

/-- `2^(2*h) - (C + 2^r*z)^2`. -/
def Piece.quad : List Int :=
  [((2^p.h - p.C : Nat) : Int)*((2^p.h + p.C : Nat) : Int), -2*(p.C : Int)*((2^p.r : Nat) : Int), -((4^p.r : Nat) : Int)]

/-- `P'(z)*(1-x^2)` is close to `2^100*2^r/2^h` for `|z| ≤ 1`. -/
noncomputable def Piece.smooth : Bool :=
  Nat.blt (p.C + 2^p.r) (2^p.h) && Nat.ble p.C (p.lo + 2^p.r) && Nat.ble p.hi (p.C + 2^p.r) && Nat.ble p.lo p.hi &&
  p.withLine fun l => forceInts (derive l) fun d => forceInts p.quad fun q => forceInts (mulL q d) fun e =>
    Nat.ble (Poly.size (addL e [-((2^(100+p.r+p.h) : Nat) : Int)]) 1) (p.eps*(2^(2*p.h) - (p.C + 2^p.r)^2))

/-! The chain. -/

noncomputable def Piece.withAt {α : Type} (X : Nat) (f : Int → α) : α :=
  p.withLine fun l => evalI (lineFrom p.r p.deg l) ((X : Int) - p.C) f

theorem Piece.withAt_eq {α : Type} (X : Nat) (f : Int → α) : p.withAt X f = f (p.at X) := by
  simp only [Piece.withAt, Piece.withLine_eq, evalI_eq]; rfl

/-- `q` starts where `p` ends, with nearly the same value. -/
noncomputable def Piece.joins (p q : Piece) : Bool :=
  Nat.beq (p.hi*2^q.h) (q.lo*2^p.h) && p.withAt p.hi fun a => q.withAt q.lo fun b =>
  forceNat p.scale fun s => forceNat q.scale fun t =>
    Nat.ble ((a*(t:Int) - b*(s:Int)).natAbs + (p.err + 2*q.eps)*(s*t)) (q.err*(s*t))

noncomputable def chain : Piece → List Piece → Bool
  | _, [] => true
  | p, q::l => p.joins q && chain q l

/-! The sweeps. -/

def Piece.t : Nat := 3*p.k + 26
def Piece.w : Nat := 6*p.k + 28
/-- The midpoints are odd multiples of `2^half` in the units of `Piece.at`. -/
def Piece.half : Nat := 100 + p.r*p.deg - p.g

noncomputable def Piece.clear : Bool :=
  Nat.ble p.t p.half && p.withLine fun l => moveI ((p.lo : Int) - p.C) (lineFrom p.r p.deg l) fun q =>
  forceNat p.k fun k => forceNat p.t fun t => forceNat p.w fun w =>
  forceMoments (moments w k) fun s =>
    sweep s w k (p.half - t) t (p.D*p.scale) ((p.hi - p.lo + 2^k - 1)/2^k) q p.skip

theorem Piece.clear_sound {p : Piece} (h : p.clear = true) {X : Nat} (lo : p.lo ≤ X) (hi : X < p.hi)
    (hs : X - p.lo ∉ p.skip) {z : Int} (hz : z % 2 = 1) :
    p.D*p.scale ≤ (p.at X - z*2^p.half).natAbs := by
  simp only [Piece.clear, Piece.withLine_eq, moveI_eq, forceNat_eq, forceMoments_eq, Bool.and_eq_true,
    Nat.ble_eq] at h
  obtain ⟨ht, h⟩ := h
  have hn : X - p.lo < (p.hi - p.lo + 2^p.k - 1)/2^p.k*2^p.k := by
    have := Nat.lt_div_mul_add (a := p.hi - p.lo + 2^p.k - 1) (Nat.pow_pos (n := p.k) (show 0 < 2 by decide))
    omega
  have r := Sweep.sweep_sound (moments_of _ _) h hn hs hz
  rw [eval_move, show p.half - p.t + p.t = p.half by omega,
    show (((X - p.lo : Nat) : Int) + ((p.lo : Int) - p.C)) = (X : Int) - p.C by omega] at r
  exact r

/-- The binade of the results. -/
noncomputable def Piece.inside : Bool :=
  Nat.blt p.lo p.hi && Nat.ble p.g (100 + p.r*p.deg) && p.withAt p.lo fun a => p.withAt (p.hi-1) fun b =>
  forceNat p.scale fun s => forceNat (2^p.half) fun H =>
    decide ((((2^24*H + p.err*s : Nat)) : Int) ≤ a) && decide (b + ((p.err*s : Nat) : Int) ≤ ((2^25*H : Nat) : Int))

/-- `D` is at most half a unit. It exceeds the error of the polynomial and that of the function: `8*a/2^48` up to 1/4, and
`(96*y + 200)/2^51` for the result `y` above. -/
def Piece.tolerant : Bool :=
  Nat.ble (2^23) p.lo && Nat.ble p.hi (2^24) && Nat.ble 24 p.h && Nat.ble p.h 35 && Nat.ble p.g 36 && Nat.ble (p.D*2^p.g) (2^99) &&
  cond (Nat.ble (4*p.hi) (2^p.h)) (Nat.ble (p.err + 16*p.hi*2^(51-p.h)) p.D)
    (Nat.ble p.g 26 && Nat.ble (p.err + (48*2^(26-p.g) + 200)*2^49) p.D)

/-- The function at the listed inputs. -/
noncomputable def Piece.hits (good : W → Bool) : Bool :=
  p.skip.all fun n => Nat.ble (p.hi - p.lo) n || goodAt good (((p.lo + n)*2^(149-p.h) : Nat) : Int)

theorem Piece.of_hits {p : Piece} {good : W → Bool} (h : p.hits good = true) {X : Nat} (lo : p.lo ≤ X)
    (hi : X < p.hi) (hs : X - p.lo ∈ p.skip) : goodAt good ((X*2^(149-p.h) : Nat) : Int) = true := by
  unfold Piece.hits at h
  have h := List.all_eq_true.mp h _ hs
  rw [Bool.or_eq_true, Nat.ble_eq, show p.lo + (X - p.lo) = X by omega] at h
  rcases h with h | h
  · omega
  · exact h

/-- The words with the values `(2^24-1-i)/2^24`, for `i < n`. -/
noncomputable def topOk (good : W → Bool) (i n : Nat) : Bool :=
  (List.range n).all fun j => goodAt good (((2^24-1-(i+j))*2^125 : Nat) : Int)

end AsIf.Atanh
