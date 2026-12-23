import AsIf.MathCore.J0Far
import AsIf.MathCore.J0Tiny

/-!
The checks of `j0f` from 8 on reject wrong facts. Each case is a computation of `J0Sweep*`, `J0Far` or `J0Tiny` with one thing
changed. The unchanged ones are `s6_24` in `J0Sweep5`, `s21_8` in `J0Sweep10`, `farTies_exact` and `tiny_exact`.
-/

namespace AsIf.J0
open MathCore EFT.Lane BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- The slab of the first far tie, `0x4461d6d5`, does not pass without the list of the ties. -/
theorem needs_ties : slab true (cut 6 ds0) (share 1 0 (Run.deepN false 0 (farTiny ++ ASIF_HARD_J0))) 6 [24] = false := by
  decide +kernel

/-- The slab of `0x4ba332e9` does not pass without it: `J_0` is too small there for `Run.sameR`. -/
theorem needs_tiny : slab true (cut 21 ds0) (share 1 0 (Run.deepN false 0 (farTies ++ ASIF_HARD_J0))) 21 [8] = false := by
  decide +kernel

/-- Some inputs of the slab need the full check. -/
theorem needs_full : slab true (cut 6 ds0) (fun _ _ => false) 6 [24] = false := by
  decide +kernel

/-- The code of order 0 is far from the exact values of order 1. -/
theorem needs_order : slab true (cut 6 ds0) (Run.deepR false false Run.CP0 Run.CQ0 (fneg 0x3e000000#32) Run.exact1) 6 [24] = false := by
  decide +kernel

/-- The exact values of the far ties do not round to the neighbours of the results. -/
theorem far_neighbours_rejected : (farTies.all fun l =>
    !Run.hardR false false Run.exact0 ((l.getD 0 0).toNat/2^23-130) (2^23+(l.getD 0 0).toNat%2^23) (l.getD 1 0 + 1#32) &&
      !Run.hardR false false Run.exact0 ((l.getD 0 0).toNat/2^23-130) (2^23+(l.getD 0 0).toNat%2^23) (l.getD 1 0 - 1#32)) = true := by
  decide +kernel

/-- The weaker check `hardT` rejects the neighbours of the result at `0x4ba332e9`, and the exact value of order 1. -/
theorem tiny_neighbours_rejected : (hardT false false Run.exact0 21 10695401 (0x27250206#32 + 1#32) ||
    hardT false false Run.exact0 21 10695401 (0x27250206#32 - 1#32) || hardT false false Run.exact1 21 10695401 0x27250206#32) = false := by
  decide +kernel

end AsIf.J0
