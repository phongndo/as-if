import AsIf.MathCore.LaplaceTable
import AsIf.MathCore.ExpGridRuns

/-!
Planted errors in the proof of `laplace_cdff`, which the checks reject.
-/

namespace AsIf.Laplace
open MathCore EFT.Lane Hyp
open Atan (mag)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Whether the row `[x, y]` holds for the computed result in place of the table entry. -/
noncomputable def computedOk (x : W) : Bool :=
  cond (neg x) (direct x)
    (highP (fneg (mag x)) fun y => between highMix 2 (scaleAt x) (signifAt x) (y.toNat % 2^31))

/-- Without the table these inputs are rounded wrongly, one on each side of 0. -/
theorem table_needed : computedOk 0x3e7a6ac5#32 = false ∧ computedOk 0xbf81eadf#32 = false := by decide +kernel

/-- A table entry one unit off. -/
theorem row_rejects : rowOk [0x3e7a6ac5#32, 0x3f1bc4be#32] = false ∧ rowOk [0xbf81eadf#32, 0x3e398dc0#32] = false := by
  decide +kernel

/-- `1 - e^t/2` in place of `e^t/2`. -/
theorem side_matters : between highMix 2 (scaleAt 0xbf81eadf#32) (signifAt 0xbf81eadf#32) 0x3e398dc1 = false := by
  decide +kernel

/-- A patch without its list of skipped inputs, and one with twice the distance. -/
theorem patch_needs_list : ({ patch0 with skip := [] } : Patch).swept = false := by decide +kernel
theorem patch_needs_distance : ({ patch0 with rel := 40000 } : Patch).swept = false := by decide +kernel

/-- The midpoints of `e^t` do not serve for the subnormal results `e^t/2`: the sweep of `expf` accepts other lists. -/
theorem tail_needs_list : tailPart { tail with skip := [] } 0 tail.count = false := by decide +kernel

/-- The runs of `expf` alone do not reach the inputs below `-104`. -/
theorem tail_needed : (AsIf.Exp.expRuns.any fun r => Nat.beq r.g 17 && decide (r.lo ≤ -13893631)) = false := by decide +kernel

/-- Without a patch, some inputs have no range. -/
theorem cover_needs_all : ((List.range 23).all fun i => patches.tail.any fun r => Nat.beq r.g (26+i)) = false := by
  decide +kernel

/-- The edge `-2^-25` is outside the runs of `expf`, and its own check looks at the result. -/
theorem edge_checked : direct 0xb3000000#32 = true ∧
    between lowMix 2 (scaleAt 0xb3000000#32) (signifAt 0xb3000000#32) 0x3effffff = false := by decide +kernel

end AsIf.Laplace
