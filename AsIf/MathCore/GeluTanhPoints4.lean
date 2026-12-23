import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! The inputs that the sweeps of `gelu_tanhf` skip, part 4: each is computed on its own. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span80_points : span80.points (geluAt true 1 12) hardWords (branchF false true) 0 span80.skip.length = true := by decide +kernel
theorem span81_points : span81.points (geluAt true 1 12) hardWords (branchF false true) 0 span81.skip.length = true := by decide +kernel
theorem span82_points : span82.points (geluAt true 1 12) hardWords (branchF false true) 0 span82.skip.length = true := by decide +kernel
theorem span83_points : span83.points (geluAt true 1 12) hardWords (branchF false true) 0 span83.skip.length = true := by decide +kernel
theorem span84_points : span84.points (geluAt true 1 12) hardWords (branchF false true) 0 span84.skip.length = true := by decide +kernel
theorem span85_points : span85.points (geluAt true 1 12) hardWords (branchF false true) 0 span85.skip.length = true := by decide +kernel
theorem span86_points : span86.points (geluAt true 1 12) hardWords (branchF false true) 0 span86.skip.length = true := by decide +kernel
theorem span87_points : span87.points (geluAt true 1 12) hardWords (branchF false true) 0 span87.skip.length = true := by decide +kernel
theorem span88_points : span88.points (geluAt true 1 12) hardWords (branchF false true) 0 span88.skip.length = true := by decide +kernel
theorem span89_points : span89.points (geluAt true 1 12) hardWords (branchF false true) 0 span89.skip.length = true := by decide +kernel
theorem span90_points : span90.points (geluAt true 1 12) hardWords (branchF false true) 0 span90.skip.length = true := by decide +kernel
theorem span91_points : span91.points (geluAt true 1 12) hardWords (branchF false true) 0 span91.skip.length = true := by decide +kernel
theorem span92_points : span92.points (geluAt true 1 12) hardWords (branchF false true) 0 span92.skip.length = true := by decide +kernel
theorem span93_points : span93.points (geluAt true 1 12) hardWords (branchF false true) 0 span93.skip.length = true := by decide +kernel
theorem span94_points : span94.points (geluAt true 1 12) hardWords (branchF false true) 0 span94.skip.length = true := by decide +kernel
theorem span95_points : span95.points (geluAt true 1 12) hardWords (branchF false true) 0 span95.skip.length = true := by decide +kernel
theorem span96_points : span96.points (geluAt true 1 12) hardWords (branchF false true) 0 span96.skip.length = true := by decide +kernel
theorem span97_points : span97.points (geluAt true 1 12) hardWords (branchF false true) 0 span97.skip.length = true := by decide +kernel
theorem span98_points : span98.points (geluAt true 1 12) hardWords (branchF false true) 0 span98.skip.length = true := by decide +kernel
theorem span99_points : span99.points (geluAt true 1 12) hardWords (branchF false true) 0 span99.skip.length = true := by decide +kernel
theorem span100_points : span100.points (geluAt true 1 12) hardWords (branchF false true) 0 span100.skip.length = true := by decide +kernel
theorem span101_points : span101.points (geluAt true 1 12) hardWords (branchF false true) 0 span101.skip.length = true := by decide +kernel
theorem span102_points : span102.points (geluAt true 1 12) hardWords (branchF false true) 0 span102.skip.length = true := by decide +kernel
theorem span103_points : span103.points (geluAt true 1 12) hardWords (branchF false true) 0 span103.skip.length = true := by decide +kernel
theorem span104_points : span104.points (geluAt true 1 12) hardWords (branchF false true) 0 span104.skip.length = true := by decide +kernel
theorem span105_points : span105.points (geluAt true 1 12) hardWords (branchF false true) 0 span105.skip.length = true := by decide +kernel
theorem span106_points : span106.points (geluAt true 1 12) hardWords (branchF false true) 0 span106.skip.length = true := by decide +kernel
theorem span107_points : span107.points (geluAt true 1 12) hardWords (branchF false true) 0 span107.skip.length = true := by decide +kernel
theorem span108_points : span108.points (geluAt true 1 12) hardWords (branchF false true) 0 span108.skip.length = true := by decide +kernel
theorem span109_points : span109.points (geluAt true 1 12) hardWords (branchF false true) 0 span109.skip.length = true := by decide +kernel
theorem span110_points : span110.points (geluAt true 1 12) hardWords (branchF false true) 0 span110.skip.length = true := by decide +kernel
theorem span111_points : span111.points (geluAt true 1 12) hardWords (branchF false true) 0 span111.skip.length = true := by decide +kernel
theorem span112_points : span112.points (geluAt true 1 12) hardWords (branchF false true) 0 span112.skip.length = true := by decide +kernel
theorem span113_points : span113.points (geluAt true 1 12) hardWords (branchF false true) 0 span113.skip.length = true := by decide +kernel
theorem span114_points : span114.points (geluAt true 1 12) hardWords (branchF false true) 0 span114.skip.length = true := by decide +kernel
theorem span115_points : span115.points (geluAt true 1 12) hardWords (branchF false true) 0 span115.skip.length = true := by decide +kernel
theorem span116_points : span116.points (geluAt true 1 12) hardWords (branchF false true) 0 span116.skip.length = true := by decide +kernel
theorem span117_points : span117.points (geluAt true 1 12) hardWords (branchF false true) 0 span117.skip.length = true := by decide +kernel
theorem span118_points : span118.points (geluAt true 1 12) hardWords (branchF false true) 0 span118.skip.length = true := by decide +kernel
theorem span119_points_0 : span119.points (geluAt true 1 12) hardWords (branchF true true) 0 26 = true := by decide +kernel
theorem span119_points_1 : span119.points (geluAt true 1 12) hardWords (branchF true true) 26 25 = true := by decide +kernel
theorem span119_points : span119.points (geluAt true 1 12) hardWords (branchF true true) 0 span119.skip.length = true :=
  pointRange_join span119_points_0 span119_points_1 rfl rfl
theorem span120_points : span120.points (geluAt true 1 12) hardWords (branchF true true) 0 span120.skip.length = true := by decide +kernel
theorem span121_points : span121.points (geluAt true 1 12) hardWords (branchF true true) 0 span121.skip.length = true := by decide +kernel
theorem span122_points : span122.points (geluAt true 1 12) hardWords (branchF true true) 0 span122.skip.length = true := by decide +kernel
theorem span123_points : span123.points (geluAt true 1 12) hardWords (branchF true true) 0 span123.skip.length = true := by decide +kernel
theorem span124_points : span124.points (geluAt true 1 12) hardWords (branchF true true) 0 span124.skip.length = true := by decide +kernel
theorem span125_points : span125.points (geluAt true 1 12) hardWords (branchF true true) 0 span125.skip.length = true := by decide +kernel
theorem span126_points : span126.points (geluAt true 1 12) hardWords (branchF true true) 0 span126.skip.length = true := by decide +kernel
theorem span127_points : span127.points (geluAt true 1 12) hardWords (branchF true true) 0 span127.skip.length = true := by decide +kernel
theorem span128_points : span128.points (geluAt true 1 12) hardWords (branchF true true) 0 span128.skip.length = true := by decide +kernel
theorem span129_points : span129.points (geluAt true 1 12) hardWords (branchF true true) 0 span129.skip.length = true := by decide +kernel
theorem span130_points : span130.points (geluAt true 1 12) hardWords (branchF true true) 0 span130.skip.length = true := by decide +kernel
theorem span131_points : span131.points (geluAt true 1 12) hardWords (branchF true true) 0 span131.skip.length = true := by decide +kernel
theorem span132_points : span132.points (geluAt true 1 12) hardWords (branchF true true) 0 span132.skip.length = true := by decide +kernel
theorem span133_points : span133.points (geluAt true 1 12) hardWords (branchF true true) 0 span133.skip.length = true := by decide +kernel
theorem span134_points : span134.points (geluAt true 1 12) hardWords (branchF true true) 0 span134.skip.length = true := by decide +kernel
theorem span135_points : span135.points (geluAt true 1 12) hardWords (branchF true true) 0 span135.skip.length = true := by decide +kernel
theorem span136_points : span136.points (geluAt true 1 12) hardWords (branchF true true) 0 span136.skip.length = true := by decide +kernel
theorem span137_points : span137.points (geluAt true 1 12) hardWords (branchF true true) 0 span137.skip.length = true := by decide +kernel
theorem span138_points : span138.points (geluAt true 1 12) hardWords (branchF true true) 0 span138.skip.length = true := by decide +kernel
theorem span139_points : span139.points (geluAt true 1 12) hardWords (branchF true true) 0 span139.skip.length = true := by decide +kernel
theorem span140_points : span140.points (geluAt false 1 12) hardWords (branchF false false) 0 span140.skip.length = true := by decide +kernel
theorem span141_points : span141.points (geluAt false 1 12) hardWords (branchF false false) 0 span141.skip.length = true := by decide +kernel
theorem span142_points : span142.points (geluAt false 1 12) hardWords (branchF false false) 0 span142.skip.length = true := by decide +kernel

end AsIf.GeluTanh
