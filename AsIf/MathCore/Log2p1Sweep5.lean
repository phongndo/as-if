import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear20P : smallClear 20 false = true := by decide +kernel
theorem clear20N : smallClear 20 true = true := by decide +kernel
theorem clear21P : smallClear 21 false = true := by decide +kernel
theorem clear21N : smallClear 21 true = true := by decide +kernel
theorem clear22P : smallClear 22 false = true := by decide +kernel
theorem clear22N : smallClear 22 true = true := by decide +kernel
theorem clear23P : smallClear 23 false = true := by decide +kernel
theorem clear23N : smallClear 23 true = true := by decide +kernel

end AsIf.Log2p1
