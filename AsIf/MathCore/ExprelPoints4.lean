import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! The inputs that the sweeps of `exprelf` skip, part 4: each is computed on its own. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span83_points : span83.points (exprelAt 1 12) hardWords (branchF false) 0 span83.skip.length = true := by decide +kernel
theorem span84_points : span84.points (exprelAt 1 12) hardWords (branchF false) 0 span84.skip.length = true := by decide +kernel
theorem span85_points : span85.points (exprelAt 1 12) hardWords (branchF false) 0 span85.skip.length = true := by decide +kernel
theorem span86_points : span86.points (exprelAt 1 12) hardWords (branchF false) 0 span86.skip.length = true := by decide +kernel
theorem span87_points : span87.points (exprelAt 1 12) hardWords (branchF false) 0 span87.skip.length = true := by decide +kernel
theorem span88_points : span88.points (exprelAt 1 12) hardWords (branchF false) 0 span88.skip.length = true := by decide +kernel
theorem span89_points : span89.points (exprelAt 1 12) hardWords (branchF false) 0 span89.skip.length = true := by decide +kernel
theorem span90_points : span90.points (exprelAt 1 12) hardWords (branchF false) 0 span90.skip.length = true := by decide +kernel
theorem span91_points : span91.points (exprelAt 1 12) hardWords (branchF false) 0 span91.skip.length = true := by decide +kernel
theorem span92_points : span92.points (exprelAt 1 12) hardWords (branchF false) 0 span92.skip.length = true := by decide +kernel
theorem span93_points : span93.points (exprelAt 1 12) hardWords (branchF false) 0 span93.skip.length = true := by decide +kernel
theorem span94_points : span94.points (exprelAt 1 12) hardWords (branchF false) 0 span94.skip.length = true := by decide +kernel
theorem span95_points : span95.points (exprelAt 1 12) hardWords (branchF false) 0 span95.skip.length = true := by decide +kernel
theorem span96_points : span96.points (exprelAt 1 12) hardWords (branchF false) 0 span96.skip.length = true := by decide +kernel
theorem span97_points_0 : span97.points (exprelAt 1 12) hardWords (branchF false) 0 27 = true := by decide +kernel
theorem span97_points_1 : span97.points (exprelAt 1 12) hardWords (branchF false) 27 26 = true := by decide +kernel
theorem span97_points : span97.points (exprelAt 1 12) hardWords (branchF false) 0 span97.skip.length = true :=
  pointRange_join span97_points_0 span97_points_1 rfl rfl
theorem span98_points : span98.points (exprelAt 1 12) hardWords (branchF false) 0 span98.skip.length = true := by decide +kernel
theorem span99_points : span99.points (exprelAt 1 12) hardWords (branchF false) 0 span99.skip.length = true := by decide +kernel
theorem span100_points : span100.points (exprelAt 1 12) hardWords (branchF false) 0 span100.skip.length = true := by decide +kernel
theorem span101_points : span101.points (exprelAt 1 12) hardWords (branchF false) 0 span101.skip.length = true := by decide +kernel
theorem span102_points : span102.points (exprelAt 1 12) hardWords (branchF false) 0 span102.skip.length = true := by decide +kernel
theorem span103_points : span103.points (exprelAt 1 12) hardWords (branchF false) 0 span103.skip.length = true := by decide +kernel
theorem span104_points : span104.points (exprelAt 1 12) hardWords (branchF false) 0 span104.skip.length = true := by decide +kernel
theorem span105_points : span105.points (exprelAt 1 12) hardWords (branchF true) 0 span105.skip.length = true := by decide +kernel
theorem span106_points : span106.points (exprelAt 1 12) hardWords (branchF true) 0 span106.skip.length = true := by decide +kernel
theorem span107_points : span107.points (exprelAt 1 12) hardWords (branchF true) 0 span107.skip.length = true := by decide +kernel
theorem span108_points : span108.points (exprelAt 1 12) hardWords (branchF true) 0 span108.skip.length = true := by decide +kernel
theorem span109_points : span109.points (exprelAt 1 12) hardWords (branchF true) 0 span109.skip.length = true := by decide +kernel
theorem span110_points : span110.points (exprelAt 1 12) hardWords (branchF true) 0 span110.skip.length = true := by decide +kernel
theorem span111_points : span111.points (exprelAt 1 12) hardWords (branchF true) 0 span111.skip.length = true := by decide +kernel
theorem span112_points : span112.points (exprelAt 1 12) hardWords (branchF true) 0 span112.skip.length = true := by decide +kernel
theorem span113_points : span113.points (exprelAt 1 12) hardWords (branchF true) 0 span113.skip.length = true := by decide +kernel
theorem span114_points : span114.points (exprelAt 1 12) hardWords (branchF true) 0 span114.skip.length = true := by decide +kernel
theorem span115_points : span115.points (exprelAt 1 12) hardWords (branchF true) 0 span115.skip.length = true := by decide +kernel
theorem span116_points : span116.points (exprelAt 1 12) hardWords (branchF true) 0 span116.skip.length = true := by decide +kernel
theorem span117_points : span117.points (exprelAt 1 12) hardWords (branchF true) 0 span117.skip.length = true := by decide +kernel
theorem span118_points : span118.points (exprelAt 1 12) hardWords (branchF true) 0 span118.skip.length = true := by decide +kernel
theorem span119_points : span119.points (exprelAt 1 12) hardWords (branchF true) 0 span119.skip.length = true := by decide +kernel
theorem span120_points : span120.points (exprelAt 1 12) hardWords (branchF true) 0 span120.skip.length = true := by decide +kernel
theorem span121_points : span121.points (exprelAt 1 12) hardWords (branchF true) 0 span121.skip.length = true := by decide +kernel
theorem span122_points : span122.points (exprelAt 1 12) hardWords (branchF true) 0 span122.skip.length = true := by decide +kernel
theorem span123_points : span123.points (exprelAt 1 12) hardWords (branchF true) 0 span123.skip.length = true := by decide +kernel
theorem span124_points : span124.points (exprelAt 1 12) hardWords (branchF true) 0 span124.skip.length = true := by decide +kernel

end AsIf.Exprel
