import AsIf.MathCore.AsinpiRuns

/-!
The checks behind the arcsine over `pi` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Asinpi
open Arc Alg EFT EFT.Lane MathCore Acospi

set_option Elab.async false
set_option maxRecDepth 100000

/-- The cell with the results from 0.15625 on, cut to its first `n` midpoints. -/
def short (n : Nat) : Cell :=
  let u := (cells.filter fun u => u.g == 27 && u.m0 == 20971521).headD ⟨false, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
  { u with n := n, skip := u.skip.filter (· < n) }

/-! The sweep needs each exception, the right curve, enough precision and a true error bound. -/

theorem sweep_accepts : (short (2^18)).clear taylorPi = true := by decide +kernel
theorem sweep_needs_exceptions : { short (2^15) with skip := [] }.clear taylorPi = false := by
  decide +kernel
theorem sweep_needs_curve : { short (2^18) with cos := true }.clear taylorPi = false := by
  decide +kernel
theorem sweep_needs_degree : { short (2^18) with deg := 5 }.clear taylorPi = false := by decide +kernel
theorem sweep_needs_loss : { short (2^18) with c := 1 }.clear taylorPi = false := by decide +kernel
theorem sweep_needs_grid : { short (2^18) with h := (short 1).h + 3 }.clear taylorPi = false := by
  decide +kernel

/-! The tolerance, the grid of the inputs and the cover are checked too. -/

theorem tolerant_accepts : tolerant (short 699051) = true := by decide +kernel
theorem tolerant_rejects : tolerant { short 699051 with d := (short 1).d/2 } = false := by
  decide +kernel
theorem ends_accepts : (short 699051).ends taylorPi = true := by decide +kernel
theorem ends_needs_grid : { short 699051 with h := (short 1).h - 1 }.ends taylorPi = false := by
  decide +kernel
theorem ends_needs_odd : { short 699051 with m0 := (short 1).m0 + 1 }.ends taylorPi = false := by
  decide +kernel
theorem cover_needs_all : cover 27 (last 27) (first 27)
    ((cells.filter (·.g == 27)).filter fun u => !(u.m0 == (short 1).m0)) = false := by decide +kernel

/-! The direct evaluation. The table is needed: the arithmetic alone is wrong on its inputs. -/

noncomputable def plain (a : W) : W := cond (BitVec.ule a 0x3f000000#32)
  (smallF a fun s => dfMulF s Atanpi.invPair fun p => addF p.hi p.lo fun w => w)
  (twiceF a fun q => dfMulF q Atanpi.invPair fun p => dfNegF p fun p =>
    dfAddWordF p 0x3f000000#32 fun r => addF r.hi r.lo fun w => w)

/-- The result, moved by `d` words, lies between the right midpoints. -/
noncomputable def right (d a : W) : Bool :=
  forceWord (plain a) fun y => between taylorPi false 77 0x3effffff a (y + d)

theorem table_accepts : hardWords.all good = true := by decide +kernel
theorem table_is_needed : hardWords.all (fun a => !right 0#32 a) = true := by decide +kernel

theorem hits_accepts : (short (2^18)).hitsOk taylorPi (right 0#32) = true := by decide +kernel
theorem hits_reject : (short (2^18)).hitsOk taylorPi (right 1#32) = false ∧
    (short (2^18)).hitsOk taylorPi (right (-1#32)) = false ∧
    (short (2^18)).hitsOk taylorPi (fun a => forceWord (plain (a ^^^ 1#32)) fun y =>
      between taylorPi false 77 0x3effffff a y) = false := by decide +kernel

end AsIf.Asinpi
