import AsIf.MathCore.Lorentz

/-! The sweeps of `1/sqrt(1-x^2)`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Lorentz
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem part126_8_7855862 : partClear curve 126 8 16244470 runs = true := by
  decide +kernel
theorem part126_7_7864321 : partClear curve 126 7 16252929 runs = true := by
  decide +kernel
theorem part126_6_8126465 : partClear curve 126 6 16515073 runs = true := by
  decide +kernel
theorem part126_6_8257020 : partClear curve 126 6 16645628 runs = true := by
  decide +kernel
theorem part126_5_8257537 : partClear curve 126 5 16646145 runs = true := by
  decide +kernel
theorem part126_4_8323073 : partClear curve 126 4 16711681 runs = true := by
  decide +kernel
theorem part126_4_8355808 : partClear curve 126 4 16744416 runs = true := by
  decide +kernel
theorem part126_3_8355841 : partClear curve 126 3 16744449 runs = true := by
  decide +kernel
theorem part126_2_8372225 : partClear curve 126 2 16760833 runs = true := by
  decide +kernel
theorem part126_1_8380414 : partClear curve 126 1 16769022 runs = true := by
  decide +kernel
theorem part126_1_8380417 : partClear curve 126 1 16769025 runs = true := by
  decide +kernel
theorem part126_1_8384513 : partClear curve 126 1 16773121 runs = true := by
  decide +kernel
theorem part126_0_8386560 : partClear curve 126 0 16775168 runs = true := by
  decide +kernel
theorem part126_0_8386561 : partClear curve 126 0 16775169 runs = true := by
  decide +kernel
theorem part126_0_8387585 : partClear curve 126 0 16776193 runs = true := by
  decide +kernel
theorem part126_0_8388096 : partClear curve 126 0 16776704 runs = true := by
  decide +kernel
theorem part126_0_8388097 : partClear curve 126 0 16776705 runs = true := by
  decide +kernel
theorem part126_0_8388353 : partClear curve 126 0 16776961 runs = true := by
  decide +kernel
theorem part126_0_8388480 : partClear curve 126 0 16777088 runs = true := by
  decide +kernel
theorem part126_0_8388481 : partClear curve 126 0 16777089 runs = true := by
  decide +kernel
theorem part126_0_8388545 : partClear curve 126 0 16777153 runs = true := by
  decide +kernel
theorem part126_0_8388576 : partClear curve 126 0 16777184 runs = true := by
  decide +kernel
theorem part126_0_8388577 : partClear curve 126 0 16777185 runs = true := by
  decide +kernel
theorem part126_0_8388593 : partClear curve 126 0 16777201 runs = true := by
  decide +kernel
theorem part126_0_8388600 : partClear curve 126 0 16777208 runs = true := by
  decide +kernel
theorem part126_0_8388601 : partClear curve 126 0 16777209 runs = true := by
  decide +kernel
theorem part126_0_8388605 : partClear curve 126 0 16777213 runs = true := by
  decide +kernel
theorem part126_0_8388606 : partClear curve 126 0 16777214 runs = true := by
  decide +kernel
theorem part126_0_8388607 : partClear curve 126 0 16777215 runs = true := by
  decide +kernel

end AsIf.Lorentz
