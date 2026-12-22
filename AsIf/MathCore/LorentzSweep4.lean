import AsIf.MathCore.Lorentz

/-! The sweeps of `1/sqrt(1-x^2)`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Lorentz
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem part126_11_1 : partClear curve 126 11 8388609 runs = true := by
  decide +kernel

end AsIf.Lorentz
