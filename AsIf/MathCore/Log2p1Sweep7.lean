import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear28P : smallClear 28 false = true := by decide +kernel
theorem clear28N : smallClear 28 true = true := by decide +kernel
theorem clear29P : smallClear 29 false = true := by decide +kernel
theorem clear29N : smallClear 29 true = true := by decide +kernel
theorem clear30P : smallClear 30 false = true := by decide +kernel
theorem clear30N : smallClear 30 true = true := by decide +kernel
theorem clear31P : smallClear 31 false = true := by decide +kernel
theorem clear31N : smallClear 31 true = true := by decide +kernel

end AsIf.Log2p1
