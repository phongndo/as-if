import AsIf.MathCore.SeluRuns

/-! The inputs that the sweeps of `seluf` skip, part 2: each is computed on its own. -/

namespace AsIf.Selu

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch71_points : points patch71.g patch71.lo patch71.hi patch71.skip 0 patch71.skip.length = true := by decide +kernel
theorem patch72_points : points patch72.g patch72.lo patch72.hi patch72.skip 0 patch72.skip.length = true := by decide +kernel
theorem patch73_points : points patch73.g patch73.lo patch73.hi patch73.skip 0 patch73.skip.length = true := by decide +kernel
theorem patch74_points : points patch74.g patch74.lo patch74.hi patch74.skip 0 patch74.skip.length = true := by decide +kernel
theorem patch75_points : points patch75.g patch75.lo patch75.hi patch75.skip 0 patch75.skip.length = true := by decide +kernel
theorem patch76_points : points patch76.g patch76.lo patch76.hi patch76.skip 0 patch76.skip.length = true := by decide +kernel
theorem patch77_points : points patch77.g patch77.lo patch77.hi patch77.skip 0 patch77.skip.length = true := by decide +kernel
theorem patch78_points : points patch78.g patch78.lo patch78.hi patch78.skip 0 patch78.skip.length = true := by decide +kernel
theorem patch79_points : points patch79.g patch79.lo patch79.hi patch79.skip 0 patch79.skip.length = true := by decide +kernel
theorem patch80_points : points patch80.g patch80.lo patch80.hi patch80.skip 0 patch80.skip.length = true := by decide +kernel
theorem patch81_points : points patch81.g patch81.lo patch81.hi patch81.skip 0 patch81.skip.length = true := by decide +kernel
theorem patch82_points : points patch82.g patch82.lo patch82.hi patch82.skip 0 patch82.skip.length = true := by decide +kernel
theorem patch83_points : points patch83.g patch83.lo patch83.hi patch83.skip 0 patch83.skip.length = true := by decide +kernel
theorem patch84_points : points patch84.g patch84.lo patch84.hi patch84.skip 0 patch84.skip.length = true := by decide +kernel
theorem patch85_points : points patch85.g patch85.lo patch85.hi patch85.skip 0 patch85.skip.length = true := by decide +kernel
theorem patch86_points : points patch86.g patch86.lo patch86.hi patch86.skip 0 patch86.skip.length = true := by decide +kernel
theorem patch87_points : points patch87.g patch87.lo patch87.hi patch87.skip 0 patch87.skip.length = true := by decide +kernel
theorem patch88_points : points patch88.g patch88.lo patch88.hi patch88.skip 0 patch88.skip.length = true := by decide +kernel
theorem patch89_points : points patch89.g patch89.lo patch89.hi patch89.skip 0 patch89.skip.length = true := by decide +kernel
theorem patch90_points : points patch90.g patch90.lo patch90.hi patch90.skip 0 patch90.skip.length = true := by decide +kernel
theorem patch91_points : points patch91.g patch91.lo patch91.hi patch91.skip 0 patch91.skip.length = true := by decide +kernel
theorem span0_points_0 : points span0.g span0.lo span0.hi span0.skip 0 40 = true := by decide +kernel
theorem span0_points_1 : points span0.g span0.lo span0.hi span0.skip 40 41 = true := by decide +kernel
theorem span0_points_2 : points span0.g span0.lo span0.hi span0.skip 81 41 = true := by decide +kernel
theorem span0_points_01 : points span0.g span0.lo span0.hi span0.skip 0 81 = true :=
  Power.pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span0_points : points span0.g span0.lo span0.hi span0.skip 0 span0.skip.length = true :=
  Power.pointRange_join span0_points_01 span0_points_2 rfl rfl

end AsIf.Selu
