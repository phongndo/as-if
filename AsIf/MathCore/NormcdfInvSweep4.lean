import AsIf.MathCore.NormcdfInvTable

namespace AsIf.NormcdfInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem mid_clear0 : mid0.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear1 : mid1.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear2 : mid2.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear3 : mid3.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear4 : mid4.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear5 : mid5.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear6 : mid6.all (Strip.clear blockTest side) = true := by decide +kernel

end AsIf.NormcdfInv
