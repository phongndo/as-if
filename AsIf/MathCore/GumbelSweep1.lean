import AsIf.MathCore.GumbelRuns

namespace AsIf.Gumbel
set_option maxRecDepth 100000
set_option Elab.async false

theorem clear0 : (LogTools.part runs 1 0).all clearOk = true := by decide +kernel
theorem clear1 : (LogTools.part runs 1 1).all clearOk = true := by decide +kernel
theorem clear2 : (LogTools.part runs 1 2).all clearOk = true := by decide +kernel
theorem clear3 : (LogTools.part runs 1 3).all clearOk = true := by decide +kernel
theorem clear4 : (LogTools.part runs 1 4).all clearOk = true := by decide +kernel
theorem clear5 : (LogTools.part runs 1 5).all clearOk = true := by decide +kernel
theorem clear6 : (LogTools.part runs 1 6).all clearOk = true := by decide +kernel
theorem clear7 : (LogTools.part runs 1 7).all clearOk = true := by decide +kernel
theorem clear8 : (LogTools.part runs 1 8).all clearOk = true := by decide +kernel
theorem clear9 : (LogTools.part runs 1 9).all clearOk = true := by decide +kernel
theorem clear10 : (LogTools.part runs 1 10).all clearOk = true := by decide +kernel
theorem clear11 : (LogTools.part runs 1 11).all clearOk = true := by decide +kernel

end AsIf.Gumbel
