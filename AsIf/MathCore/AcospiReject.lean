import AsIf.MathCore.AcospiRuns

/-!
The checks behind the arccosine over `pi` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Acospi
open Arc Alg EFT EFT.Lane MathCore

set_option Elab.async false
set_option maxRecDepth 100000

/-- The cell with the results from 2/3 on, cut to its first `n` midpoints. -/
def short (n : Nat) : Cell :=
  let u := (cells.filter fun u => u.g == 25 && u.m0 == 22369623).headD ⟨true, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
  { u with n := n, skip := u.skip.filter (· < n) }

/-! The sweep needs each exception, the right curve, enough precision and a true error bound. -/

theorem sweep_accepts : (short (2^18)).clear taylorPi = true := by decide +kernel
theorem sweep_needs_exceptions : { short (2^15) with skip := [] }.clear taylorPi = false := by
  decide +kernel
theorem sweep_needs_curve : { short (2^18) with cos := false }.clear taylorPi = false := by
  decide +kernel
theorem sweep_needs_degree : { short (2^18) with deg := 5 }.clear taylorPi = false := by decide +kernel
theorem sweep_needs_loss : { short (2^18) with c := 1 }.clear taylorPi = false := by decide +kernel
theorem sweep_needs_grid : { short (2^18) with h := (short 1).h + 3 }.clear taylorPi = false := by
  decide +kernel

/-! The tolerance, the grid of the inputs and the cover are checked too. -/

theorem tolerant_accepts : tolerant (short (2^20)) = true := by decide +kernel
theorem tolerant_rejects : tolerant { short (2^20) with d := (short 1).d/2 } = false := by
  decide +kernel
theorem ends_accepts : (short (2^20)).ends taylorPi = true := by decide +kernel
theorem ends_needs_grid : { short (2^20) with h := (short 1).h - 1 }.ends taylorPi = false := by
  decide +kernel
theorem ends_needs_odd : { short (2^20) with m0 := (short 1).m0 + 1 }.ends taylorPi = false := by
  decide +kernel
theorem cover_needs_all : cover 25 (last 25) (first 25)
    ((cells.filter (·.g == 25)).filter fun u => !(u.m0 == (short 1).m0)) = false := by decide +kernel

/-! The direct evaluation. The hard input is needed: the arithmetic alone is wrong there. -/

noncomputable def plain (x : W) (f : W → Bool) : Bool :=
  forceWord (x &&& 0x7fffffff#32) fun a =>
    cond (BitVec.ule a 0x3f000000#32)
      (smallF a fun s => dfMulF s Atanpi.invPair fun p => cond (x &&& 0x80000000#32 != 0)
        (twoSumF 0x3f000000#32 p.hi fun s => Hyp.rtoF s.hi s.lo p.lo f)
        (negF p.hi fun h => twoSumF 0x3f000000#32 h fun s => negF p.lo fun l => Hyp.rtoF s.hi s.lo l f))
      (twiceF a fun q => dfMulF q Atanpi.invPair fun p => cond (x &&& 0x80000000#32 != 0)
        (dfNegF p fun p => dfAddWordF p 0x3f800000#32 fun r => addF r.hi r.lo f)
        (addF p.hi p.lo f))

/-- The result, moved by `d` words, lies between the right midpoints. -/
noncomputable def right (d x : W) : Bool := plain x fun y => between taylorPi true 77 0x3f7fffff x (y + d)

theorem table_accepts : between taylorPi true 77 0x3f7fffff 0x3f019994#32 0x3ea97cf3#32 = true := by decide +kernel
theorem table_is_needed : right 0#32 0x3f019994#32 = false := by decide +kernel

theorem hits_accepts : (short (2^18)).hitsOk taylorPi (right 0#32) = true := by decide +kernel
theorem hits_reject : (short (2^18)).hitsOk taylorPi (right 1#32) = false ∧
    (short (2^18)).hitsOk taylorPi (right (-1#32)) = false ∧
    (short (2^18)).hitsOk taylorPi (fun x => plain (x ^^^ 0x80000000#32) fun y =>
      between taylorPi true 77 0x3f7fffff x y) = false := by decide +kernel

end AsIf.Acospi
