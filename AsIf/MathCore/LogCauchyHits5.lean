import AsIf.MathCore.LogCauchyPoints

namespace AsIf.LogCauchy
set_option maxRecDepth 100000
set_option Elab.async false

theorem hits7_0 : (LogTools.part walk7.hits 60 0).all hitOk = true := by decide +kernel
theorem hits7_1 : (LogTools.part walk7.hits 60 1).all hitOk = true := by decide +kernel
theorem hits7_2 : (LogTools.part walk7.hits 60 2).all hitOk = true := by decide +kernel
theorem hits7_3 : (LogTools.part walk7.hits 60 3).all hitOk = true := by decide +kernel
theorem hits7_4 : (LogTools.part walk7.hits 60 4).all hitOk = true := by decide +kernel
theorem hits7_5 : (LogTools.part walk7.hits 60 5).all hitOk = true := by decide +kernel
theorem hits7_6 : (LogTools.part walk7.hits 60 6).all hitOk = true := by decide +kernel

end AsIf.LogCauchy
