import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear48P : smallClear 48 false = true := by decide +kernel
theorem clear48N : smallClear 48 true = true := by decide +kernel
theorem clear49P : smallClear 49 false = true := by decide +kernel
theorem clear49N : smallClear 49 true = true := by decide +kernel
theorem clear50P : smallClear 50 false = true := by decide +kernel
theorem clear50N : smallClear 50 true = true := by decide +kernel
theorem clear51P : smallClear 51 false = true := by decide +kernel
theorem clear51N : smallClear 51 true = true := by decide +kernel

end AsIf.Log2p1
