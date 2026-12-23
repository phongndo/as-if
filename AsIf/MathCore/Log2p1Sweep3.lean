import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear12P : smallClear 12 false = true := by decide +kernel
theorem clear12N : smallClear 12 true = true := by decide +kernel
theorem clear13P : smallClear 13 false = true := by decide +kernel
theorem clear13N : smallClear 13 true = true := by decide +kernel
theorem clear14P : smallClear 14 false = true := by decide +kernel
theorem clear14N : smallClear 14 true = true := by decide +kernel
theorem clear15P : smallClear 15 false = true := by decide +kernel
theorem clear15N : smallClear 15 true = true := by decide +kernel

end AsIf.Log2p1
