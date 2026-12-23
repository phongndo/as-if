import AsIf.MathCore.NormcdfInvTable

namespace AsIf.NormcdfInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem mid_clear13 : mid13.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear14 : mid14.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear15 : mid15.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear16 : mid16.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear17 : mid17.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear18 : mid18.all (Strip.clear blockTest side) = true := by decide +kernel

end AsIf.NormcdfInv
