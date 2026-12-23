import AsIf.MathCore.Log2p1Pieces

/-! Sweeps near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear24P : smallClear 24 false = true := by decide +kernel
theorem clear24N : smallClear 24 true = true := by decide +kernel
theorem clear25P : smallClear 25 false = true := by decide +kernel
theorem clear25N : smallClear 25 true = true := by decide +kernel
theorem clear26P : smallClear 26 false = true := by decide +kernel
theorem clear26N : smallClear 26 true = true := by decide +kernel
theorem clear27P : smallClear 27 false = true := by decide +kernel
theorem clear27N : smallClear 27 true = true := by decide +kernel

end AsIf.Log2p1
