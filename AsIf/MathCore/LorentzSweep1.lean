import AsIf.MathCore.Lorentz

/-! The sweeps of `1/sqrt(1-x^2)`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Lorentz
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem part114_15_0 : partClear curve 114 15 8388608 runs = true := by
  decide +kernel
theorem part114_15_4194304 : partClear curve 114 15 12582912 runs = true := by
  decide +kernel
theorem part115_15_0 : partClear curve 115 15 8388608 runs = true := by
  decide +kernel
theorem part115_15_4194304 : partClear curve 115 15 12582912 runs = true := by
  decide +kernel
theorem part116_15_0 : partClear curve 116 15 8388608 runs = true := by
  decide +kernel
theorem part116_15_4194304 : partClear curve 116 15 12582912 runs = true := by
  decide +kernel
theorem part117_15_0 : partClear curve 117 15 8388608 runs = true := by
  decide +kernel
theorem part117_15_4194304 : partClear curve 117 15 12582912 runs = true := by
  decide +kernel
theorem part118_15_0 : partClear curve 118 15 8388608 runs = true := by
  decide +kernel
theorem part118_15_4194304 : partClear curve 118 15 12582912 runs = true := by
  decide +kernel
theorem part119_15_0 : partClear curve 119 15 8388608 runs = true := by
  decide +kernel
theorem part119_15_4194304 : partClear curve 119 15 12582912 runs = true := by
  decide +kernel
theorem part120_15_0 : partClear curve 120 15 8388608 runs = true := by
  decide +kernel
theorem part120_15_4194304 : partClear curve 120 15 12582912 runs = true := by
  decide +kernel
theorem part121_15_0 : partClear curve 121 15 8388608 runs = true := by
  decide +kernel

end AsIf.Lorentz
