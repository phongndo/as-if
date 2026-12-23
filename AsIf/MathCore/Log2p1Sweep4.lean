import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear16P : smallClear 16 false = true := by decide +kernel
theorem clear16N : smallClear 16 true = true := by decide +kernel
theorem clear17P : smallClear 17 false = true := by decide +kernel
theorem clear17N : smallClear 17 true = true := by decide +kernel
theorem clear18P : smallClear 18 false = true := by decide +kernel
theorem clear18N : smallClear 18 true = true := by decide +kernel
theorem clear19P : smallClear 19 false = true := by decide +kernel
theorem clear19N : smallClear 19 true = true := by decide +kernel

end AsIf.Log2p1
