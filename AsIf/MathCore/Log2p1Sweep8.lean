import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear32P : smallClear 32 false = true := by decide +kernel
theorem clear32N : smallClear 32 true = true := by decide +kernel
theorem clear33P : smallClear 33 false = true := by decide +kernel
theorem clear33N : smallClear 33 true = true := by decide +kernel
theorem clear34P : smallClear 34 false = true := by decide +kernel
theorem clear34N : smallClear 34 true = true := by decide +kernel
theorem clear35P : smallClear 35 false = true := by decide +kernel
theorem clear35N : smallClear 35 true = true := by decide +kernel

end AsIf.Log2p1
