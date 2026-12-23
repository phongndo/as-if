import AsIf.MathCore.Log10p1Main

/-! The table of `as_if_log10p1f_cr`. -/

namespace AsIf.Log10p1
open MathCore

set_option maxRecDepth 100000
set_option Elab.async false

/-- The entries of the table are right, and none lies in the tiny branch. -/
theorem entries_ok : (hardWords.all fun x => Nat.ble 0x26000000 (x.toNat % 2^31) && checkOk x (as_if_log10p1f_cr x)) = true := by
  decide +kernel

end AsIf.Log10p1
