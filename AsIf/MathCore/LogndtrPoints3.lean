import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! The inputs that the sweeps of `logndtrf` skip, part 3: each is computed on its own. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span77_points_0 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span77_points_1 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span77_points_2 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span77_points_3 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span77_points_4 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 10 = true := by decide +kernel
theorem span77_points_5 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 50 10 = true := by decide +kernel
theorem span77_points_6 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 60 10 = true := by decide +kernel
theorem span77_points_7 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 70 10 = true := by decide +kernel
theorem span77_points_8 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 80 8 = true := by decide +kernel
theorem span77_points_upto_1 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span77_points_0 span77_points_1 rfl rfl
theorem span77_points_upto_2 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span77_points_upto_1 span77_points_2 rfl rfl
theorem span77_points_upto_3 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span77_points_upto_2 span77_points_3 rfl rfl
theorem span77_points_upto_4 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 50 = true :=
  pointRange_join span77_points_upto_3 span77_points_4 rfl rfl
theorem span77_points_upto_5 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 60 = true :=
  pointRange_join span77_points_upto_4 span77_points_5 rfl rfl
theorem span77_points_upto_6 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 70 = true :=
  pointRange_join span77_points_upto_5 span77_points_6 rfl rfl
theorem span77_points_upto_7 : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 80 = true :=
  pointRange_join span77_points_upto_6 span77_points_7 rfl rfl
theorem span77_points : span77.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span77.skip.length = true :=
  pointRange_join span77_points_upto_7 span77_points_8 rfl rfl
theorem span78_points_0 : span78.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span78_points_1 : span78.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 5 = true := by decide +kernel
theorem span78_points : span78.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span78.skip.length = true :=
  pointRange_join span78_points_0 span78_points_1 rfl rfl
theorem span79_points : span79.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span79.skip.length = true := by decide +kernel
theorem span80_points_0 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span80_points_1 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span80_points_2 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span80_points_3 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span80_points_4 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 10 = true := by decide +kernel
theorem span80_points_5 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 50 10 = true := by decide +kernel
theorem span80_points_upto_1 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span80_points_0 span80_points_1 rfl rfl
theorem span80_points_upto_2 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span80_points_upto_1 span80_points_2 rfl rfl
theorem span80_points_upto_3 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span80_points_upto_2 span80_points_3 rfl rfl
theorem span80_points_upto_4 : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 50 = true :=
  pointRange_join span80_points_upto_3 span80_points_4 rfl rfl
theorem span80_points : span80.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span80.skip.length = true :=
  pointRange_join span80_points_upto_4 span80_points_5 rfl rfl
theorem span81_points : span81.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span81.skip.length = true := by decide +kernel
theorem span82_points : span82.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span82.skip.length = true := by decide +kernel
theorem span83_points : span83.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span83.skip.length = true := by decide +kernel
theorem span84_points_0 : span84.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span84_points_1 : span84.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span84_points : span84.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span84.skip.length = true :=
  pointRange_join span84_points_0 span84_points_1 rfl rfl
theorem span85_points_0 : span85.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span85_points_1 : span85.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span85_points_2 : span85.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 1 = true := by decide +kernel
theorem span85_points_upto_1 : span85.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span85_points_0 span85_points_1 rfl rfl
theorem span85_points : span85.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span85.skip.length = true :=
  pointRange_join span85_points_upto_1 span85_points_2 rfl rfl
theorem span86_points_0 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span86_points_1 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span86_points_2 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span86_points_3 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span86_points_4 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 3 = true := by decide +kernel
theorem span86_points_upto_1 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span86_points_0 span86_points_1 rfl rfl
theorem span86_points_upto_2 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span86_points_upto_1 span86_points_2 rfl rfl
theorem span86_points_upto_3 : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span86_points_upto_2 span86_points_3 rfl rfl
theorem span86_points : span86.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span86.skip.length = true :=
  pointRange_join span86_points_upto_3 span86_points_4 rfl rfl
theorem span87_points_0 : span87.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span87_points_1 : span87.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span87_points_2 : span87.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span87_points_3 : span87.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 6 = true := by decide +kernel
theorem span87_points_upto_1 : span87.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span87_points_0 span87_points_1 rfl rfl
theorem span87_points_upto_2 : span87.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span87_points_upto_1 span87_points_2 rfl rfl
theorem span87_points : span87.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span87.skip.length = true :=
  pointRange_join span87_points_upto_2 span87_points_3 rfl rfl
theorem span88_points_0 : span88.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span88_points_1 : span88.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span88_points_2 : span88.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 2 = true := by decide +kernel
theorem span88_points_upto_1 : span88.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span88_points_0 span88_points_1 rfl rfl
theorem span88_points : span88.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span88.skip.length = true :=
  pointRange_join span88_points_upto_1 span88_points_2 rfl rfl
theorem span89_points : span89.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span89.skip.length = true := by decide +kernel
theorem span90_points : span90.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span90.skip.length = true := by decide +kernel
theorem span91_points : span91.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span91.skip.length = true := by decide +kernel
theorem span92_points : span92.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span92.skip.length = true := by decide +kernel
theorem span93_points : span93.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span93.skip.length = true := by decide +kernel
theorem span94_points_0 : span94.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span94_points_1 : span94.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span94_points_2 : span94.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span94_points_3 : span94.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 8 = true := by decide +kernel
theorem span94_points_upto_1 : span94.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span94_points_0 span94_points_1 rfl rfl
theorem span94_points_upto_2 : span94.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span94_points_upto_1 span94_points_2 rfl rfl
theorem span94_points : span94.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span94.skip.length = true :=
  pointRange_join span94_points_upto_2 span94_points_3 rfl rfl
theorem span95_points : span95.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span95.skip.length = true := by decide +kernel
theorem span96_points_0 : span96.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span96_points_1 : span96.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span96_points : span96.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span96.skip.length = true :=
  pointRange_join span96_points_0 span96_points_1 rfl rfl
theorem span97_points_0 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span97_points_1 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span97_points_2 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span97_points_3 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span97_points_4 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 3 = true := by decide +kernel
theorem span97_points_upto_1 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span97_points_0 span97_points_1 rfl rfl
theorem span97_points_upto_2 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span97_points_upto_1 span97_points_2 rfl rfl
theorem span97_points_upto_3 : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span97_points_upto_2 span97_points_3 rfl rfl
theorem span97_points : span97.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span97.skip.length = true :=
  pointRange_join span97_points_upto_3 span97_points_4 rfl rfl
theorem span98_points : span98.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span98.skip.length = true := by decide +kernel
theorem span99_points : span99.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span99.skip.length = true := by decide +kernel
theorem span100_points : span100.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span100.skip.length = true := by decide +kernel
theorem span101_points : span101.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span101.skip.length = true := by decide +kernel
theorem span102_points : span102.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span102.skip.length = true := by decide +kernel
theorem span103_points : span103.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span103.skip.length = true := by decide +kernel
theorem span104_points : span104.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span104.skip.length = true := by decide +kernel
theorem span105_points_0 : span105.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span105_points_1 : span105.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span105_points_2 : span105.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 1 = true := by decide +kernel
theorem span105_points_upto_1 : span105.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span105_points_0 span105_points_1 rfl rfl
theorem span105_points : span105.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span105.skip.length = true :=
  pointRange_join span105_points_upto_1 span105_points_2 rfl rfl
theorem span106_points : span106.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span106.skip.length = true := by decide +kernel
theorem span107_points : span107.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span107.skip.length = true := by decide +kernel
theorem span108_points : span108.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span108.skip.length = true := by decide +kernel
theorem span109_points : span109.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span109.skip.length = true := by decide +kernel
theorem span110_points : span110.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span110.skip.length = true := by decide +kernel
theorem span111_points : span111.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span111.skip.length = true := by decide +kernel
theorem span112_points : span112.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span112.skip.length = true := by decide +kernel
theorem span113_points : span113.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span113.skip.length = true := by decide +kernel
theorem span114_points : span114.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span114.skip.length = true := by decide +kernel
theorem span115_points : span115.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span115.skip.length = true := by decide +kernel
theorem span116_points_0 : span116.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span116_points_1 : span116.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span116_points_2 : span116.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span116_points_3 : span116.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 5 = true := by decide +kernel
theorem span116_points_upto_1 : span116.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span116_points_0 span116_points_1 rfl rfl
theorem span116_points_upto_2 : span116.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span116_points_upto_1 span116_points_2 rfl rfl
theorem span116_points : span116.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span116.skip.length = true :=
  pointRange_join span116_points_upto_2 span116_points_3 rfl rfl
theorem span117_points : span117.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span117.skip.length = true := by decide +kernel
theorem span118_points : span118.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span118.skip.length = true := by decide +kernel
theorem span119_points : span119.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span119.skip.length = true := by decide +kernel
theorem span120_points : span120.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span120.skip.length = true := by decide +kernel
theorem span121_points : span121.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span121.skip.length = true := by decide +kernel
theorem span122_points : span122.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span122.skip.length = true := by decide +kernel
theorem span123_points : span123.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span123.skip.length = true := by decide +kernel
theorem span124_points_0 : span124.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span124_points_1 : span124.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 2 = true := by decide +kernel
theorem span124_points : span124.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span124.skip.length = true :=
  pointRange_join span124_points_0 span124_points_1 rfl rfl
theorem span125_points : span125.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span125.skip.length = true := by decide +kernel
theorem span126_points : span126.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span126.skip.length = true := by decide +kernel
theorem span127_points : span127.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span127.skip.length = true := by decide +kernel
theorem span128_points : span128.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span128.skip.length = true := by decide +kernel
theorem span129_points : span129.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span129.skip.length = true := by decide +kernel
theorem span130_points_0 : span130.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span130_points_1 : span130.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span130_points_2 : span130.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 3 = true := by decide +kernel
theorem span130_points_upto_1 : span130.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span130_points_0 span130_points_1 rfl rfl
theorem span130_points : span130.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span130.skip.length = true :=
  pointRange_join span130_points_upto_1 span130_points_2 rfl rfl
theorem span131_points : span131.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span131.skip.length = true := by decide +kernel
theorem span132_points : span132.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span132.skip.length = true := by decide +kernel
theorem span133_points : span133.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span133.skip.length = true := by decide +kernel
theorem span134_points : span134.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span134.skip.length = true := by decide +kernel
theorem span135_points : span135.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span135.skip.length = true := by decide +kernel
theorem span136_points : span136.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span136.skip.length = true := by decide +kernel
theorem span137_points : span137.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span137.skip.length = true := by decide +kernel
theorem span138_points : span138.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span138.skip.length = true := by decide +kernel
theorem span139_points_0 : span139.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span139_points_1 : span139.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span139_points : span139.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span139.skip.length = true :=
  pointRange_join span139_points_0 span139_points_1 rfl rfl
theorem span140_points : span140.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span140.skip.length = true := by decide +kernel
theorem span141_points_0 : span141.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span141_points_1 : span141.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span141_points_2 : span141.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 6 = true := by decide +kernel
theorem span141_points_upto_1 : span141.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span141_points_0 span141_points_1 rfl rfl
theorem span141_points : span141.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span141.skip.length = true :=
  pointRange_join span141_points_upto_1 span141_points_2 rfl rfl
theorem span142_points_0 : span142.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span142_points_1 : span142.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span142_points_2 : span142.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 8 = true := by decide +kernel
theorem span142_points_upto_1 : span142.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span142_points_0 span142_points_1 rfl rfl
theorem span142_points : span142.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span142.skip.length = true :=
  pointRange_join span142_points_upto_1 span142_points_2 rfl rfl
theorem span143_points : span143.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span143.skip.length = true := by decide +kernel
theorem span144_points : span144.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span144.skip.length = true := by decide +kernel
theorem span145_points : span145.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span145.skip.length = true := by decide +kernel
theorem span146_points : span146.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span146.skip.length = true := by decide +kernel
theorem span147_points_0 : span147.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span147_points_1 : span147.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span147_points_2 : span147.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 8 = true := by decide +kernel
theorem span147_points_upto_1 : span147.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span147_points_0 span147_points_1 rfl rfl
theorem span147_points : span147.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span147.skip.length = true :=
  pointRange_join span147_points_upto_1 span147_points_2 rfl rfl
theorem span148_points : span148.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span148.skip.length = true := by decide +kernel
theorem span149_points_0 : span149.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span149_points_1 : span149.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 5 = true := by decide +kernel
theorem span149_points : span149.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span149.skip.length = true :=
  pointRange_join span149_points_0 span149_points_1 rfl rfl
theorem span150_points : span150.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span150.skip.length = true := by decide +kernel
theorem span151_points_0 : span151.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span151_points_1 : span151.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span151_points : span151.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span151.skip.length = true :=
  pointRange_join span151_points_0 span151_points_1 rfl rfl

end AsIf.Logndtr
