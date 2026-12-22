import AsIf.MathCore.AcosRuns

/-!
The checks behind the arccosine reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.Acos
open Arc Alg EFT EFT.Lane MathCore

set_option Elab.async false
set_option maxRecDepth 100000

/-- The cell with the results from 1.0472 on, cut to its first `n` midpoints. -/
def short (n : Nat) : Cell :=
  let u := (cells.filter fun u => u.g == 24 && u.m0 == 17569061).headD ⟨true, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
  { u with n := n, skip := u.skip.filter (· < n) }

/-! The sweep needs each exception, the right curve, enough precision and a true error bound. -/

theorem sweep_accepts : (short (2^18)).clear taylor = true := by decide +kernel
theorem sweep_needs_exceptions : { short (2^15) with skip := [] }.clear taylor = false := by
  decide +kernel
theorem sweep_needs_curve : { short (2^20) with cos := false }.clear taylor = false := by
  decide +kernel
theorem sweep_needs_degree : { short (2^18) with deg := 5 }.clear taylor = false := by decide +kernel
theorem sweep_needs_loss : { short (2^18) with c := 1 }.clear taylor = false := by decide +kernel
theorem sweep_needs_grid : { short (2^18) with h := 28 }.clear taylor = false := by decide +kernel

/-! The tolerance, the grid of the inputs and the cover are checked too. -/

theorem tolerant_accepts : tolerant (short (2^20)) = true := by decide +kernel
theorem tolerant_rejects : tolerant { short (2^20) with d := (short 1).d/2 } = false := by
  decide +kernel
theorem ends_accepts : (short (2^20)).ends taylor = true := by decide +kernel
theorem ends_needs_grid : { short (2^20) with h := (short 1).h - 1 }.ends taylor = false := by
  decide +kernel
theorem ends_needs_odd : { short (2^20) with m0 := (short 1).m0 + 1 }.ends taylor = false := by
  decide +kernel
theorem cover_needs_all : cover 24 (2^25) (2^24+1)
    ((cells.filter (·.g == 24)).filter fun u => !(u.m0 == (short 1).m0)) = false := by decide +kernel

/-! The direct evaluation. The table is needed: the arithmetic alone is wrong on its inputs. -/

noncomputable def plain (x : W) : W :=
  forceWord (x &&& 0x7fffffff#32) fun a => bif BitVec.ule a 0x3f000000#32 then
    smallF a fun r => bif x &&& 0x80000000#32 != 0 then dfAddF halfPi r fun r => addF r.hi r.lo fun w => w
      else dfNegF r fun r => dfAddF halfPi r fun r => addF r.hi r.lo fun w => w
  else twiceF a fun q => bif x &&& 0x80000000#32 != 0 then
      dfNegF q fun q => dfAddF fullPi q fun r => addF r.hi r.lo fun w => w
    else addF q.hi q.lo fun w => w
noncomputable def right (f : W → W) (x : W) : Bool :=
  forceWord (f x) fun y => between taylor true 77 0x40490fdb x y

theorem table_accepts : hardWords.all (right as_if_acosf_cr) = true := by decide +kernel
theorem table_is_needed : hardWords.all (fun x => !right plain x) = true := by decide +kernel
theorem hits_accepts : (short (2^18)).hitsOk taylor (right plain) = true := by decide +kernel
theorem hits_reject : (short (2^18)).hitsOk taylor (right fun x => plain x + 1#32) = false ∧
    (short (2^18)).hitsOk taylor (right fun x => plain x - 1#32) = false ∧
    (short (2^18)).hitsOk taylor (right fun x => plain (x ^^^ 0x80000000#32)) = false := by decide +kernel

end AsIf.Acos
