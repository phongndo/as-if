import AsIf.MathCore.ErfcInvTable

namespace AsIf.ErfcInv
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
theorem mid_clear7 : mid7.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear8 : mid8.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear9 : mid9.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear10 : mid10.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear11 : mid11.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear12 : mid12.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear13 : mid13.all (Strip.clear blockTest side) = true := by decide +kernel

end AsIf.ErfcInv
