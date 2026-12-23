import AsIf.MathCore.AtanhRuns

/-! The function is right at the listed inputs, part 1. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

theorem run0_hits : run0.all (·.hits good) = true := by decide +kernel
theorem run1_hits : run1.all (·.hits good) = true := by decide +kernel
theorem run2_hits : run2.all (·.hits good) = true := by decide +kernel
theorem run3_hits : run3.all (·.hits good) = true := by decide +kernel
theorem run4_hits : run4.all (·.hits good) = true := by decide +kernel
theorem run5_hits : run5.all (·.hits good) = true := by decide +kernel
theorem run6_hits : run6.all (·.hits good) = true := by decide +kernel
theorem run7_hits : run7.all (·.hits good) = true := by decide +kernel
theorem run8_hits : run8.all (·.hits good) = true := by decide +kernel
theorem run9_hits : run9.all (·.hits good) = true := by decide +kernel
theorem run10_hits : run10.all (·.hits good) = true := by decide +kernel

end AsIf.Atanh
