import AsIf.MathCore.Log2p1Link
import AsIf.MathCore.Log2p1Small
import AsIf.MathCore.Log2p1Patch

/-!
The sweeps of `log2p1f` near 0. The inputs `±m/2^g`, `g = k+23`, `2^23 ≤ m < 2^24`, are cut into pieces whose
results lie in one binade. On a piece the Taylor polynomial stays `needOf k` units of `2^-(60+g)` away from
every midpoint, except at listed inputs. There the kernel runs the C code and compares its result with the
polynomial.
-/

namespace AsIf.Log2p1
open Poly Program MathCore EFT EFT.Lane LogTools
open Erf (Piece Band chain inside)
open Arc (lineFrom)
open Cell (forceInts forceInts_eq)

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

/-- The room for the errors of the C code and of the Taylor polynomial, in units of `2^-(60+g)`. -/
def needOf (k : Nat) : Nat := 2^41 + 2^33 + 2^(44-k)

/-- The pieces cover `2^23 ≤ m < 2^24`, and `m = 2^24` too when `k = 4`. Each stays away from the midpoints. -/
noncomputable def clearWith (ps : List Piece) (k : Nat) (neg : Bool) : Bool :=
  chain (2^24 + cond (k == 4) 1 0) ps (2^23) && forceNat (k+23) fun g =>
  forceInts (lineFrom g 20 (coeffs neg)) fun L => forceNat (100+20*g) fun U =>
  ps.all fun u => Nat.beq u.g g && u.ok L U 0 0 (needOf k)

/-- The word `m/2^g`, or `-m/2^g`, for `2^23 ≤ m ≤ 2^24`. -/
def wordOf (g m : Nat) (neg : Bool) : W := BitVec.ofNat 32 (cond neg (2^31) 0 + (149-g)*2^23 + m)

/-- `smallP` with integer constants. -/
def smallI : List Inst := smallM.map compile

theorem small_compiled : smallM.map compile = smallI := rfl

/-- The kernel runs the branch on `x` and passes the sum of the result pair to `k`. -/
noncomputable def smallSum (x : W) (k : Int → Bool) : Bool :=
  evalI smallI [val x] 1 fun r => forceInt (Int.add (at_ r 182 179) (at_ r 182 181)) k

theorem smallSum_sound {x : W} (fx : finite x) {k : Int → Bool} (h : smallSum x k = true) :
    finite (smallC x).hi ∧ finite (smallC x).lo ∧ k (val (smallC x).hi + val (smallC x).lo) = true := by
  unfold smallSum at h
  have one : Values [val x] [x] := ⟨rfl, fun i hi => by match i, hi with | 0, _ => exact ⟨fx, rfl⟩⟩
  rw [← small_compiled] at h
  obtain ⟨r, vr, h⟩ := evalI_sound smallM (ws := [x]) small_good one h
  change Values r (run (expand 1 smallM) _) at vr
  rw [small_macros] at vr
  have len : (run smallP [x]).length = 182 := by rw [run_length, small_size]; rfl
  have r1 := vr.2 179 (by rw [len]; decide)
  have r2 := vr.2 181 (by rw [len]; decide)
  rw [len] at r1 r2
  rw [r1.2, r2.2, forceInt_eq] at h
  have e1 : (smallC x).hi = get (run smallP [x]) 179 := by rw [small_eq]
  have e2 : (smallC x).lo = get (run smallP [x]) 181 := by rw [small_eq]
  rw [e1, e2]
  exact ⟨r1.1, r2.1, h⟩

/-- The result of the C code without the table. -/
def smallRound (x : W) : W := fadd (smallC x).hi (smallC x).lo

/-- The sum `S` of the pair rounds to a word with the sign `neg` between the midpoints next to the polynomial
`P/2^T`, which is within `2^(T-39-g)/2^T` of the function. -/
noncomputable def skipCheck (g m : Nat) (neg : Bool) (S : Int) : Bool :=
  !decide (S = 0) && forceWord (Logf.sumCode S) fun y => (decide (2^31 ≤ y.toNat) == neg) &&
  inside (100+20*g) (eval (lineFrom g 20 (coeffs neg)) m) ((2^(100+20*g-39-g) : Nat) : Int) (y.toNat % 2^31)

/-- A listed input: a word of the table, or the C code passes `skipCheck`. -/
noncomputable def skipOk (g m : Nat) (neg : Bool) : Bool :=
  forceWord (wordOf g m neg) fun x => hardWords.contains x || smallSum x (skipCheck g m neg)

theorem skip_sound {g m : Nat} {neg : Bool} (h : skipOk g m neg = true) (fx : finite (wordOf g m neg))
    (soft : hardWords.contains (wordOf g m neg) = false) :
    (decide (2^31 ≤ (smallRound (wordOf g m neg)).toNat) == neg) = true ∧
      inside (100+20*g) (eval (lineFrom g 20 (coeffs neg)) m) ((2^(100+20*g-39-g) : Nat) : Int)
        ((smallRound (wordOf g m neg)).toNat % 2^31) = true := by
  unfold skipOk at h
  rw [forceWord_eq, soft, Bool.false_or] at h
  obtain ⟨f1, f2, h⟩ := smallSum_sound fx h
  unfold skipCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ne, h⟩ := h
  have ne : val (smallC (wordOf g m neg)).hi + val (smallC (wordOf g m neg)).lo ≠ 0 := by simpa using ne
  unfold smallRound
  rw [Logf.sum_word f1 f2 ne]
  rw [forceWord_eq, Bool.and_eq_true] at h
  exact h

/-- The listed inputs of the pieces that lie in their range. -/
noncomputable def skipsWith (ps : List Piece) (neg : Bool) : Bool :=
  ps.all fun u => u.band.skip.all fun m => Nat.ble (u.band.lo+u.band.n) m || skipOk u.g m neg

end AsIf.Log2p1
