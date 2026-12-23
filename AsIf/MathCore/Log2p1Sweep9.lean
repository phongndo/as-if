import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear36P : smallClear 36 false = true := by decide +kernel
theorem clear36N : smallClear 36 true = true := by decide +kernel
theorem clear37P : smallClear 37 false = true := by decide +kernel
theorem clear37N : smallClear 37 true = true := by decide +kernel
theorem clear38P : smallClear 38 false = true := by decide +kernel
theorem clear38N : smallClear 38 true = true := by decide +kernel
theorem clear39P : smallClear 39 false = true := by decide +kernel
theorem clear39N : smallClear 39 true = true := by decide +kernel

end AsIf.Log2p1
