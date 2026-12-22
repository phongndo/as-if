import AsIf.MathCore.Lorentz

/-! The sweeps of `1/sqrt(1-x^2)`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Lorentz
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem part121_15_4194304 : partClear curve 121 15 12582912 runs = true := by
  decide +kernel
theorem part122_15_0 : partClear curve 122 15 8388608 runs = true := by
  decide +kernel
theorem part122_15_4194304 : partClear curve 122 15 12582912 runs = true := by
  decide +kernel
theorem part123_15_0 : partClear curve 123 15 8388608 runs = true := by
  decide +kernel
theorem part123_15_4194304 : partClear curve 123 15 12582912 runs = true := by
  decide +kernel
theorem part124_15_0 : partClear curve 124 15 8388608 runs = true := by
  decide +kernel
theorem part124_15_4194304 : partClear curve 124 15 12582912 runs = true := by
  decide +kernel
theorem part125_13_0 : partClear curve 125 13 8388608 runs = true := by
  decide +kernel
theorem part125_13_4194304 : partClear curve 125 13 12582912 runs = true := by
  decide +kernel
theorem part126_0_0 : partClear curve 126 0 8388608 runs = true := by
  decide +kernel
theorem part126_10_4194305 : partClear curve 126 10 12582913 runs = true := by
  decide +kernel
theorem part126_10_6140888 : partClear curve 126 10 14529496 runs = true := by
  decide +kernel
theorem part126_9_6291457 : partClear curve 126 9 14680065 runs = true := by
  decide +kernel
theorem part126_8_7340033 : partClear curve 126 8 15728641 runs = true := by
  decide +kernel

end AsIf.Lorentz
