import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear44P : smallClear 44 false = true := by decide +kernel
theorem clear44N : smallClear 44 true = true := by decide +kernel
theorem clear45P : smallClear 45 false = true := by decide +kernel
theorem clear45N : smallClear 45 true = true := by decide +kernel
theorem clear46P : smallClear 46 false = true := by decide +kernel
theorem clear46N : smallClear 46 true = true := by decide +kernel
theorem clear47P : smallClear 47 false = true := by decide +kernel
theorem clear47N : smallClear 47 true = true := by decide +kernel

end AsIf.Log2p1
