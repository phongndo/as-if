import AsIf.MathCore.AtanhRuns

/-! The function is right at the listed inputs, part 2. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

theorem run11_hits : run11.all (·.hits good) = true := by decide +kernel
theorem run12_hits : run12.all (·.hits good) = true := by decide +kernel
theorem run13_hits : run13.all (·.hits good) = true := by decide +kernel
theorem run14_hits : run14.all (·.hits good) = true := by decide +kernel
theorem run15_hits : run15.all (·.hits good) = true := by decide +kernel
theorem run16_hits : run16.all (·.hits good) = true := by decide +kernel
theorem run17_hits : run17.all (·.hits good) = true := by decide +kernel

end AsIf.Atanh
