import AsIf.MathCore.BesselITable

/-!
Sharper error bounds of the polynomials below 4 for `i0ef` and `i1ef`. They follow the sizes of the partial sums on
short ranges, so fewer inputs have to be listed.
-/

namespace AsIf.BesselI
open MathCore EFT.Lane
open Erf (wordsOk)

def wordRat (w : W) : Rat := (val w : Rat)/2^149
def size (x : Rat) : Rat := if x ≤ 0 then -x else x

/-- What is known about Horner's scheme at a number within `δ` of `μ`: the value is within `r` of `m`, a difference
quotient is within `s` of `d`, `A` bounds the first word of the code's value, and `E` its error in units of `2^-48`. -/
structure Near where
  m : Rat
  r : Rat
  d : Rat
  s : Rat
  A : Rat
  E : Rat

/-- One step of the scheme. `P` bounds the error of the product and `L` the second words. -/
def nearStep (μ δ : Rat) (c : DF) (n : Near) (P L : Rat) : Bool × Near :=
  let m := wordRat c.hi + wordRat c.lo + μ*n.m
  let r := size μ*n.r + δ*(size n.m + n.r)
  let w := r + L + P/2^48
  let E := P + (1+1/2^10)*(2*(size m + w) + L*2^24)
  (wordsOk c && decide (0 ≤ δ) && decide (1/2^60 ≤ n.A*argMax) && decide (n.A*argMax ≤ 2^60) &&
    decide (size (wordRat c.hi) + n.A*argMax*(1+1/2^19) ≤ 2^60) && decide (L ≤ 1/2^12*(size m - w)),
    ⟨m, r, n.m + μ*n.d, n.r + size μ*n.s + δ*(size n.d + n.s), (size m + w + E/2^48)*(1+1/2^22), E⟩)

def near (μ δ : Rat) : List DF → Bool × Near
  | [] => (false, ⟨0, 0, 0, 0, 0, 0⟩)
  | [c] => (wordsOk c, ⟨wordRat c.hi + wordRat c.lo, 0, 0, 0, size (wordRat c.hi), 0⟩)
  | c::d::l =>
    let n := near μ δ (d::l)
    let s := nearStep μ δ c n.2 (n.2.E*(size μ + δ) + prodErr*(n.2.A*argMax))
      (size (wordRat c.lo) + (1+1/2^9)/2^24*(n.2.A*argMax*(1+1/2^19)))
    (n.1 && s.1, s.2)

/-- A lower bound of `e^a`. -/
def expLow (a : Rat) : Rat := 1+a+a^2/2+a^3/6+a^4/24+a^5/120+a^6/720+a^7/5040+a^8/40320

/-- The inputs from `a` to `b ≤ 2^e`. For `n = 0` the error of the code is at most `B0*2^-48`, for `n = 1` at most `B1*x*2^-48`. -/
structure Span where
  a : Rat
  b : Rat
  e : Nat
  B0 : Nat
  B1 : Nat

def Span.near (s : Span) (T : List DF) : Bool × Near :=
  BesselI.near ((s.a^2/8-1+(s.b^2/8-1))/2) ((s.b^2/8-s.a^2/8)/2+1/2^20) T

/-- The error of the argument in units of `2^-48`. -/
def Span.arg (s : Span) : Rat := if s.b ≤ 2 then (s.b^2+8001/1000)*(1008/1000)/8+2016/1000 else 506/100

/-- The error of the polynomial with the error of its argument and its distance from the function. -/
def Span.dist (s : Span) (n : Near) : Rat := n.E + (size n.d + n.s)*s.arg + 65/100

def Span.top (n : Near) : Rat := n.m + n.r + 1/2^30

def Span.common (s : Span) (n : Near) : Bool :=
  decide (n.A ≤ 498*(n.m - n.r - 1/2^30)) && decide (s.dist n ≤ 97*n.A) && decide (1/2^10 ≤ n.A) && decide (n.A ≤ 2^7)

def Span.ok0 (s : Span) : Bool :=
  let n := s.near T04
  n.1 && s.common n.2 &&
    decide (1001/1000*s.dist n.2 + 61/10*n.2.A + (17+5*2^s.e)*Span.top n.2 ≤ (s.B0:Rat)*expLow s.a)

def Span.ok1 (s : Span) : Bool :=
  let n := s.near U04
  n.1 && s.common n.2 &&
    decide (1001/1000*(s.dist n.2 + 202/100*n.2.A) + 611/100*n.2.A + (17+5*2^s.e)*Span.top n.2 ≤ (s.B1:Rat)*expLow s.a)

def Span.range (s : Span) : Bool := decide (0 ≤ s.a) && decide (s.a ≤ s.b) && decide (s.b ≤ 4) && decide (s.b ≤ 2^s.e) && Nat.ble s.e 7

/-- The spans with the number of their binade; the first one holds all below 1/8. -/
def spans : List (Nat × Span) := [
  (123, ⟨0, 1/8, 0, 87, 28⟩), (124, ⟨1/8, 1/4, 0, 78, 25⟩), (125, ⟨1/4, 1/2, 0, 71, 23⟩),
  (126, ⟨1/2, 3/4, 0, 57, 18⟩), (126, ⟨3/4, 1, 0, 57, 18⟩), (127, ⟨1, 3/2, 1, 46, 14⟩), (127, ⟨3/2, 2, 1, 46, 14⟩),
  (128, ⟨2, 5/2, 2, 31, 9⟩), (128, ⟨5/2, 3, 2, 31, 9⟩), (128, ⟨3, 7/2, 2, 31, 9⟩), (128, ⟨7/2, 4, 2, 31, 9⟩)]

theorem spans_range : (spans.all fun s => s.2.range) = true := by decide +kernel
theorem spans_ok0 : (spans.all fun s => s.2.ok0) = true := by decide +kernel
theorem spans_ok1 : (spans.all fun s => s.2.ok1) = true := by decide +kernel

/-- The error of the code in the binade `k` in units of `2^-48`, or of `x*2^-48` for `n = 1` below 4. -/
def errOf (n k : Nat) : Nat :=
  cond (Nat.beq n 0) ([87, 78, 71, 57, 46, 31, 34, 29].getD (k-123) 0) ([28, 25, 23, 18, 14, 9, 31, 27].getD (k-123) 0)

theorem spans_err : (spans.all fun s => Nat.beq (errOf 0 s.1) s.2.B0 && Nat.beq (errOf 1 s.1) s.2.B1) = true := by decide +kernel

end AsIf.BesselI
