import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear8P : smallClear 8 false = true := by decide +kernel
theorem clear8N : smallClear 8 true = true := by decide +kernel
theorem clear9P : smallClear 9 false = true := by decide +kernel
theorem clear9N : smallClear 9 true = true := by decide +kernel
theorem clear10P : smallClear 10 false = true := by decide +kernel
theorem clear10N : smallClear 10 true = true := by decide +kernel
theorem clear11P : smallClear 11 false = true := by decide +kernel
theorem clear11N : smallClear 11 true = true := by decide +kernel

end AsIf.Log2p1
