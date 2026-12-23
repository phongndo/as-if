import AsIf.MathCore.BesselIMain
import AsIf.MathCore.BesselICells

/-! The tables of the C code against the exact functions, and the errors of their evaluation. -/

namespace AsIf.BesselI
open MathCore EFT.Lane Erf Poly
open Cell (forceInts forceInts_eq)
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- `T` is within `δ` units of `2^-149` of `p`, which has units of `2^-(149-k)`, on `[-1, 1]`. -/
noncomputable def seriesOk (T : List DF) (k δ : Nat) (p : List Int) : Bool :=
  forceInts (ints T) fun c => forceInts (scale (2^k) p) fun p => forceInts (sub c p) fun d => below 8 [(δ:Int)] d

/-- `4*v*p(v^2)` for the list `p` of `I_1`. -/
def oddList : List Int := 0 :: even (scale 4 (besList 1))

/-- `I_0` in `x^2/8-1` below 4, in `x-5` from 4 to 6 and in `x-7` from 6 to 8. The errors are at most
`0.63`, `4.4` and `39.5` units of `2^-48`. -/
theorem table04 : seriesOk T04 19 (63*2^101/100) (zoom 3 1 (besList 0)) = true := by decide +kernel
theorem table46 : seriesOk T46 19 (44*2^101/10) (zoom 3 5 (even (besList 0))) = true := by decide +kernel
theorem table68 : seriesOk T68 19 (395*2^101/10) (zoom 3 7 (even (besList 0))) = true := by decide +kernel

/-- `I_1 x/x` below 4, then `I_1`. -/
theorem table04' : seriesOk U04 18 (11*2^101/100) (zoom 3 1 (besList 1)) = true := by decide +kernel
theorem table46' : seriesOk U46 19 (35*2^101/10) (zoom 3 5 oddList) = true := by decide +kernel
theorem table68' : seriesOk U68 19 (215*2^101/10) (zoom 3 7 oddList) = true := by decide +kernel

/-- The polynomials in `1/x`. The errors are at most half a unit of `2^-48`. -/
theorem table_far : ∀ n < 2, tableOk (farT n 3) (2^100) (star n 3) = true ∧ tableOk (farT n 1) (2^100) (star n 1) = true := by
  decide +kernel

/-- Horner's scheme on these tables: `1+1/2^10` bounds the argument, and a product errs by `6+1/2^4` units. -/
def argMax : Rat := 1+1/2^10
def prodErr : Rat := 6+1/2^4

/-- No step leaves the range, the result is at most `A`, and its error is at most `E` units of `2^-48`. -/
def reachOk (T : List DF) (A E : Rat) : Bool :=
  (reach argMax prodErr T).1 && decide ((reach argMax prodErr T).2.1 ≤ A) && decide ((reach argMax prodErr T).2.2 ≤ E/2^48)

/-- A Lipschitz bound of the polynomial on `[-1-2^-10, 1+2^-10]`, with a bound of its values. -/
def slope : List DF → Rat × Rat
  | [] => (0, 0)
  | c::l => let r := slope l
    ((((val c.hi).natAbs + (val c.lo).natAbs : Nat) : Rat)/2^149 + argMax*r.1, r.1 + argMax*r.2)

theorem reach_near : reachOk T04 12 124 = true ∧ reachOk T46 68 768 = true ∧ reachOk T68 430 4970 = true ∧
    reachOk U04 3 23 = true ∧ reachOk U46 62 712 = true ∧ reachOk U68 402 4680 = true := by decide +kernel

theorem reach_far : ∀ n < 2, reachOk (farT n 3) (102/100) (32/10) = true ∧ reachOk (farT n 1) (102/100) (32/10) = true := by
  decide +kernel

theorem slope_near : (slope T04).2 ≤ 99/10 ∧ (slope U04).2 ≤ 17/10 := by decide +kernel
theorem slope_far : ∀ n < 2, (slope (farT n 3)).2 ≤ 1/64 ∧ (slope (farT n 1)).2 ≤ 1/64 := by decide +kernel

/-- A lower bound of the values. -/
def least : List DF → Rat
  | [] => 0
  | c::l => ((val c.hi + val c.lo : Int) : Rat)/2^149 - argMax*(slope l).1

theorem least_far : ∀ n < 2, 94/100 ≤ least (farT n 3) ∧ 94/100 ≤ least (farT n 1) := by decide +kernel

end AsIf.BesselI
