import AsIf.MathCore.ErfInvCode

namespace AsIf.ErfInv
open ErfcInv (side mid0 mid1 mid2 mid3 mid4 mid5 mid6 mid7 mid8 mid9 mid10 mid11 mid12)
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem i_runs0 : mid0.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs1 : mid1.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs2 : mid2.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs3 : mid3.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs4 : mid4.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs5 : mid5.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs6 : mid6.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs7 : mid7.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs8 : mid8.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs9 : mid9.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs10 : mid10.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs11 : mid11.all (Strip.runs side iCode) = true := by decide +kernel
theorem i_runs12 : mid12.all (Strip.runs side iCode) = true := by decide +kernel

end AsIf.ErfInv
