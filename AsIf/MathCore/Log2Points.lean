import AsIf.MathCore.Log2Grid
import AsIf.MathCore.Eval

/-!
The inputs that the sweeps of `log2f` skip. The kernel runs the arithmetic on each of them. The
result lies between the same midpoints as the exact polynomial, except for the 49 inputs that
the C function looks up in a table.
-/

namespace AsIf.Log2
open Poly Program MathCore EFT.Lane LogTools

/-- Registers 0 and 1 hold the significand and the reciprocal, 8 and 10 the reduced argument. -/
def reduction : List Op := [
  .const 0xbf800000#32, .twoProd 0 1, .twoSum 3 2, .add 6 4, .add 5 7, .sub 8 5, .sub 7 9]

/-- The input `2^e*(1 + m/2^23)`, if it is a word. -/
def word (e : Int) (m : Nat) : W :=
  BitVec.ofNat 32 (if -126 ≤ e then (e+127).toNat*2^23+m else (2^23+m)/2^(-126-e).toNat)

/-- The input is a word. This only excludes subnormal inputs. -/
def valid (e : Int) (m : Nat) : Bool :=
  decide (-126 ≤ e) || decide ((2^23+m) % 2^(-126-e).toNat = 0)

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG2.map fun l => at1 l 0#32

noncomputable def pointOk (es : List Int) (u : Run) (n : Nat) : Bool :=
  Nat.ble (u.hi-u.lo) n || forceNat (u.lo+n) fun m =>
  runFast 8 10 reduction [ASIF_LOG2_INVC.getD u.j 0, BitVec.ofNat 32 (0x3f800000+m)] 2 fun a b =>
  runFast 107 109 body [b, a] 2 fun p q =>
  forceInt (eval (line u.j) m) fun P =>
  es.all fun e =>
    (forceWord (ofInt (BitVec.ofInt 32 e)) fun w =>
      runFast 20 22 tail [w, ASIF_LOG2_LO.getD u.j 0, ASIF_LOG2_HI.getD u.j 0, q, p] 5 fun h l =>
      forceWord (addFast h l) fun y => sideOk (P + e*2^448) y) ||
    hardWords.contains (word e m) || !valid e m

/-- Every skipped input with its run. -/
def pairs (l : List Run) : List (Run × Nat) := l.flatMap fun u => u.skip.map (u, ·)

noncomputable def pairOk (es : List Int) (p : Run × Nat) : Bool := pointOk es p.1 p.2

/-- The exponents with results in `[2^k, 2^(k+1)]`. -/
def exponentsOf (k : Nat) : List Int :=
  (List.range (2^k)).flatMap fun i : Nat =>
    [((2^k+i : Nat) : Int), -((2^k+1+i : Nat) : Int)].filter fun e => decide (-149 ≤ e) && decide (e < 128)

end AsIf.Log2
