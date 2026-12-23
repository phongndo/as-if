import AsIf.MathCore.LogCauchyPoints

namespace AsIf.LogCauchy
set_option maxRecDepth 100000
set_option Elab.async false

theorem hits5_0 : (LogTools.part walk5.hits 60 0).all hitOk = true := by decide +kernel
theorem hits5_1 : (LogTools.part walk5.hits 60 1).all hitOk = true := by decide +kernel
theorem hits5_2 : (LogTools.part walk5.hits 60 2).all hitOk = true := by decide +kernel
theorem hits5_3 : (LogTools.part walk5.hits 60 3).all hitOk = true := by decide +kernel
theorem hits5_4 : (LogTools.part walk5.hits 60 4).all hitOk = true := by decide +kernel

end AsIf.LogCauchy
