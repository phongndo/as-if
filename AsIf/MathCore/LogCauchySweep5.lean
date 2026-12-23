import AsIf.MathCore.LogCauchyWalks

namespace AsIf.LogCauchy
set_option maxRecDepth 100000
set_option Elab.async false

theorem walk5_clear : walk5.clear grain = true := by decide +kernel
theorem walk6_clear : walk6.clear grain = true := by decide +kernel
theorem walk7_clear : walk7.clear grain = true := by decide +kernel

end AsIf.LogCauchy
