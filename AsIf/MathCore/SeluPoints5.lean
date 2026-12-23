import AsIf.MathCore.SeluRuns

/-! The inputs that the sweeps of `seluf` skip, part 5: each is computed on its own. -/

namespace AsIf.Selu

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span11_points : points span11.g span11.lo span11.hi span11.skip 0 span11.skip.length = true := by decide +kernel
theorem span12_points : points span12.g span12.lo span12.hi span12.skip 0 span12.skip.length = true := by decide +kernel
theorem span13_points : points span13.g span13.lo span13.hi span13.skip 0 span13.skip.length = true := by decide +kernel
theorem span14_points : points span14.g span14.lo span14.hi span14.skip 0 span14.skip.length = true := by decide +kernel

end AsIf.Selu
