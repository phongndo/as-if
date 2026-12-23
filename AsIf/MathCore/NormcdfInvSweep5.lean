import AsIf.MathCore.NormcdfInvTable

namespace AsIf.NormcdfInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem mid_clear7 : mid7.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear8 : mid8.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear9 : mid9.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear10 : mid10.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear11 : mid11.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear12 : mid12.all (Strip.clear blockTest side) = true := by decide +kernel

end AsIf.NormcdfInv
