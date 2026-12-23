import AsIf.MathCore.DawsnCell

/-! Bounds for the arithmetic of `dawsnf`: the polynomials and the asymptotic series. -/

namespace AsIf.Dawsn
open MathCore EFT EFT.Lane Erf

/-- The size of a word. -/
def size (c : W) : Rat := ((val c).natAbs : Rat)/2^149

/-- Whether no step on words leaves the range, a bound for the result and its error. `Q` bounds the argument, and `δ` its
rounding error. -/
def reachW (Q δ : Rat) : List W → Bool × Rat × Rat
  | [] => (false, 0, 0)
  | [c] => (decide (finite c), size c, 0)
  | c::d::l =>
    let r := reachW Q δ (d::l)
    (r.1 && decide (finite c) && decide (size c + r.2.1*Q ≤ 2^60),
      (size c + r.2.1*Q)*(1+1/2^23) + 1/2^148,
      r.2.2*(Q*(1+1/2^20)) + r.2.1*δ + (size c + r.2.1*Q)*(1+1/2^20)/2^24 + 1/2^148)

/-- The steps on pairs, from a word with these bounds. -/
def reachD (Q : Rat) (r0 : Bool × Rat × Rat) : List DF → Bool × Rat × Rat
  | [] => r0
  | c::l =>
    let r := reachD Q r0 l
    (r.1 && wordsOk c && decide (1/2^60 ≤ r.2.1*Q) && decide (r.2.1*Q ≤ 2^60) &&
        decide (size c.hi + r.2.1*Q*(1+1/2^19) ≤ 2^60),
      (size c.hi + r.2.1*Q*(1+1/2^19))*(1+1/2^19),
      r.2.2*(Q*(1+1/2^20)) + ((6+1/2^4)*(r.2.1*Q) + (3+1/2^6)*(size c.hi + r.2.1*Q*(1+1/2^19)))/2^48 + r.2.1/2^149)

def reachP (c : List (List W)) (deg : Nat) (Q δ : Rat) : Bool × Rat × Rat := reachD Q (reachW Q δ (topT c deg)) (lowT c)

/-- The argument, its rounding error, the size of the values and their error, for the branches 0 to 6. -/
def boundsT : List (Rat × Rat × Rat × Rat) := [
  (1/4+1/2^20, 1/2^26+1/2^40, 119/100, 545/100/2^48), (1+1/2^20, 1/2^24+1/2^40, 204/100, 2155/100/2^48),
  (25/16+1/2^19, (25/16+1/2^19)/2^24, 313/100, 20800/100/2^48), (1/2, 0, 53/100, 3822/100/2^48), (5/8, 0, 26/100, 2124/100/2^48),
  (7/8, 0, 15/100, 494/100/2^48), (11/8, 0, 10/100, 136/100/2^48)]
def boundOk (b : Nat) : Bool :=
  let t := boundsT.getD b (0, 0, 0, 0)
  let r := cond (Nat.ble b 2) (reachP ASIF_DAWSN_M0 20 t.1 t.2.1) (reachP (segC (b-3)) 18 t.1 t.2.1)
  r.1 && decide (r.2.1 ≤ t.2.2.1) && decide (r.2.2 ≤ t.2.2.2)
theorem bounds_ok : ((List.range 7).all boundOk) = true := by decide +kernel

/-- The same for the terms `(2n-1)!!*w^n` of the series, for `|w| ≤ Q` up to the error `δ`. -/
def reachT (Q δ : Rat) : Nat → Bool × Rat × Rat
  | 0 => (true, 1, 0)
  | n+1 =>
    let r := reachT Q δ n
    (r.1 && decide (1/2^60 ≤ r.2.1*Q) && decide (r.2.1*Q ≤ 2^20),
      r.2.1*Q*(1+1/2^19)*(2*n+1)*(1+1/2^19),
      (r.2.2*Q + r.2.1*(1+1/2^19)*δ + (6+1/2^4)/2^48*(r.2.1*Q))*(2*n+1) + (2+1/2^6)/2^48*(r.2.1*Q*(1+1/2^19)*(2*n+1)))
/-- And for their sum. -/
def reachS (Q δ : Rat) : Nat → Bool × Rat × Rat
  | 0 => (true, 1, 0)
  | n+1 =>
    let r := reachS Q δ n
    let t := reachT Q δ (n+1)
    (r.1 && t.1 && decide (r.2.1 + t.2.1 ≤ 2^20), (r.2.1 + t.2.1)*(1+1/2^19),
      r.2.2 + t.2.2 + (3+1/2^6)/2^48*(r.2.1 + t.2.1))
theorem series_ok : (reachS (1/128+1/2^20) (15/2^55) 15).1 = true ∧ (reachS (1/128+1/2^20) (15/2^55) 15).2.1 ≤ 101/100 ∧
    (reachS (1/128+1/2^20) (15/2^55) 15).2.2 ≤ 46/2^48 := by decide +kernel

end AsIf.Dawsn
