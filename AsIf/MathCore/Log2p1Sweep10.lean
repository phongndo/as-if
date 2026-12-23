import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear40P : smallClear 40 false = true := by decide +kernel
theorem clear40N : smallClear 40 true = true := by decide +kernel
theorem clear41P : smallClear 41 false = true := by decide +kernel
theorem clear41N : smallClear 41 true = true := by decide +kernel
theorem clear42P : smallClear 42 false = true := by decide +kernel
theorem clear42N : smallClear 42 true = true := by decide +kernel
theorem clear43P : smallClear 43 false = true := by decide +kernel
theorem clear43N : smallClear 43 true = true := by decide +kernel

end AsIf.Log2p1
