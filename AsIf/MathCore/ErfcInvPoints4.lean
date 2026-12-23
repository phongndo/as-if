import AsIf.MathCore.ErfcInvTable

namespace AsIf.ErfcInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem mid_runs0 : mid0.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs1 : mid1.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs2 : mid2.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs3 : mid3.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs4 : mid4.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs5 : mid5.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs6 : mid6.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs7 : mid7.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs8 : mid8.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs9 : mid9.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs10 : mid10.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs11 : mid11.all (Strip.runs side midCode) = true := by decide +kernel
theorem mid_runs12 : mid12.all (Strip.runs side midCode) = true := by decide +kernel

end AsIf.ErfcInv
