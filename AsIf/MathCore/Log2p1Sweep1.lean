import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear4P : smallClear 4 false = true := by decide +kernel
theorem clear4N : smallClear 4 true = true := by decide +kernel
theorem clear5P : smallClear 5 false = true := by decide +kernel
theorem clear5N : smallClear 5 true = true := by decide +kernel
theorem clear6P : smallClear 6 false = true := by decide +kernel
theorem clear6N : smallClear 6 true = true := by decide +kernel
theorem clear7P : smallClear 7 false = true := by decide +kernel
theorem clear7N : smallClear 7 true = true := by decide +kernel

end AsIf.Log2p1
