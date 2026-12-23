import AsIf.MathCore.LogCauchyPoints

namespace AsIf.LogCauchy
set_option maxRecDepth 100000
set_option Elab.async false

theorem hits6_0 : (LogTools.part walk6.hits 60 0).all hitOk = true := by decide +kernel
theorem hits6_1 : (LogTools.part walk6.hits 60 1).all hitOk = true := by decide +kernel
theorem hits6_2 : (LogTools.part walk6.hits 60 2).all hitOk = true := by decide +kernel
theorem hits6_3 : (LogTools.part walk6.hits 60 3).all hitOk = true := by decide +kernel
theorem hits6_4 : (LogTools.part walk6.hits 60 4).all hitOk = true := by decide +kernel
theorem hits6_5 : (LogTools.part walk6.hits 60 5).all hitOk = true := by decide +kernel
theorem hits6_6 : (LogTools.part walk6.hits 60 6).all hitOk = true := by decide +kernel
theorem hits6_7 : (LogTools.part walk6.hits 60 7).all hitOk = true := by decide +kernel
theorem hits6_8 : (LogTools.part walk6.hits 60 8).all hitOk = true := by decide +kernel

end AsIf.LogCauchy
