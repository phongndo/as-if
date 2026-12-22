import AsIf.MathCore.AtanpiAll
import AsIf.MathCore.AtanpiTiny

/-!
The checks behind `atanpif` reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.Atanpi
open Alg Packed Sweep MathCore EFT EFT.Lane
open Atan (Run exact exactAt inside chain codeOf)

set_option maxRecDepth 100000
set_option exponentiation.threshold 400
set_option Elab.async false

/-- The first 28 blocks of the first run of the binade 118, with the listed input 8831212. -/
def small : Run := ⟨118, 35, 14, 8388608, 28, 8388608, 8847360, 1008012770724265, 2099612, [8831212]⟩

noncomputable def clears (K : Nat) (u : Run) : Bool :=
  forceMoments (moments (28+6*u.k) u.k) fun s => u.clear K s

theorem small_accepted : clears invPi small = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clears invPi { small with skip := [] } = false := by decide +kernel
/-- A hundred times the distance is not true. -/
theorem needs_distance : clears invPi { small with D := 100*small.D } = false := by decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : clears invPi { small with h := 36 } = false := by decide +kernel
/-- `1/π` rounded to one word has other hard inputs. -/
theorem needs_constant : clears (10680707*2^175) small = false := by decide +kernel

theorem sizes_accept : small.ok invPi = true := by decide +kernel
/-- Half of the bound for the rest of the Taylor series is not enough. -/
theorem sizes_need_rest : ({ small with E := small.E/2 } : Run).ok invPi = false := by decide +kernel
theorem sizes_need_spacing : ({ small with h := 36 } : Run).ok invPi = false := by decide +kernel

/-- A binade without its first run is not covered. -/
theorem cover_needs_runs : chain (runs.filter fun u => Nat.beq u.b 118) (2^23) = true ∧
    chain ((runs.filter fun u => Nat.beq u.b 118).drop 1) (2^23) = false := by decide +kernel

/-- The rounded sum is wrong for every input in the table of the function. -/
theorem table_needed : (table.all fun p => !runOk p.1) = true := by decide +kernel

/-- One unit more or less in a table result is rejected. -/
theorem table_rejects : (table.all fun p => !inside (p.2+1) (exactAt invPi p.1) &&
    !inside (p.2-1) (exactAt invPi p.1)) = true := by decide +kernel

/-- For the input 8831212 of the binade 118 the distance alone is not enough. The arithmetic is. -/
theorem needs_run : pointFar small 8831212 = false ∧ runOk (codeOf 118 8831212) = true := by decide +kernel

/-! ### The tiny branch -/

/-- The first 80 blocks of the third sweep, with one listed input. -/
def shortTiny (l : List Nat) : Tiny := ⟨8388608, 11010048, 80, 26, true, l⟩

theorem tiny_accepts : (shortTiny [2163492, 2450094]).clear = true := by decide +kernel
theorem tiny_needs_listed : (shortTiny [2163492]).clear = false := by decide +kernel
theorem tiny_needs_right_listed : (shortTiny [2163492, 2450095]).clear = false := by decide +kernel

/-- For the significand 10695401 the scaled pair lies exactly between two results. Only the rule for
ties gives the right one. -/
theorem needs_tie : dfMulWordF invPair (BitVec.ofNat 32 (0x3f800000 + (10695401 - 2^23))) (fun r =>
    Tiny.inside (rate*10695401) ((val r.hi + val r.lo)*2^75) (2^199) (2^198) true (roomOf 10695401 + 2^144) &&
    !Tiny.inside (rate*10695401) ((val r.hi + val r.lo)*2^75) (2^199) (2^198) false (roomOf 10695401 + 2^144)) =
      true := by decide +kernel

/-- The second word of `1/π` is needed. -/
theorem needs_low_word :
    dfMulWordF ⟨0x3ea2f983#32, 0#32⟩ 0x3f800000#32 (fun r =>
      decide (2^177 < ((val r.hi + val r.lo)*2^75 - (rate*2^23 : Nat)).natAbs)) = true ∧
    dfMulWordF invPair 0x3f800000#32 (fun r =>
      decide (((val r.hi + val r.lo)*2^75 - (rate*2^23 : Nat)).natAbs < 2^177)) = true := by decide +kernel

end AsIf.Atanpi
