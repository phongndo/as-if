import AsIf.MathCore.Log1pRuns

/-! The listed inputs of the sweeps near 0, and the table of `as_if_log1pf_cr`. -/

namespace AsIf.Log1p
open MathCore

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips_all : ((List.range 26).all fun k => skipsWith (pieces k false) false && skipsWith (pieces k true) true) = true := by
  decide +kernel

/-- The entries of the table are right. -/
theorem entries_ok : (hardWords.all fun x => backOk x (as_if_log1pf_cr x)) = true := by decide +kernel

end AsIf.Log1p
