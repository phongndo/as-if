import AsIf.MathCore.I1eSweep1
import AsIf.MathCore.I1eSweep2
import AsIf.MathCore.I1eSweep3
import AsIf.MathCore.I1eSweep4
import AsIf.MathCore.I1eSweep5
import AsIf.MathCore.I1eSweep6
import AsIf.MathCore.I1eSweep7
import AsIf.MathCore.I1eSweep8
import AsIf.MathCore.I1eSweep9
import AsIf.MathCore.I1eSweep10
import AsIf.MathCore.I1eSweep11
import AsIf.MathCore.I1eSweep12
import AsIf.MathCore.I1eSweep13
import AsIf.MathCore.I1eSweep14
import AsIf.MathCore.I1eSweep15
import AsIf.MathCore.I1eSweep16
import AsIf.MathCore.I1eSweep17
import AsIf.MathCore.I1ePoints1
import AsIf.MathCore.I1ePoints2
import AsIf.MathCore.I1ePoints3
import AsIf.MathCore.I1ePoints4
import AsIf.MathCore.I1ePoints5
import AsIf.MathCore.I1ePoints6
import AsIf.MathCore.I1ePoints7
import AsIf.MathCore.I1ePoints8
import AsIf.MathCore.I1ePoints9
import AsIf.MathCore.I1ePoints10
import AsIf.MathCore.I1ePoints11
import AsIf.MathCore.I1ePoints12
import AsIf.MathCore.I1ePoints13
import AsIf.MathCore.I1ePoints14
import AsIf.MathCore.I1ePoints15
import AsIf.MathCore.I1ePoints16
import AsIf.MathCore.I1ePoints17
import AsIf.MathCore.I1ePoints18
import AsIf.MathCore.I1ePoints19
import AsIf.MathCore.I1ePoints20

/-! The checks of the sweeps and of the listed inputs, for all binades and cells. -/

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
attribute [local irreducible] smallPieces widePieces

theorem small_clear100 : smallClears 100 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice100_0) (smallGood_of small_slice100_1)) (smallGood_of small_slice100_2)) (smallGood_of small_slice100_3)) (smallGood_of small_slice100_4)) (smallGood_of small_slice100_5)) (smallGood_of small_slice100_6)) (smallGood_of small_slice100_7)) (smallGood_of small_slice100_8)) (by decide +kernel)
theorem small_run100 : smallRun 100 := smallRuns_of (a := 9) (small_part100_0) (by decide +kernel)
theorem small_clear101 : smallClears 101 := smallClear_of (a := 10) (join (a := 8) (b := 2) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice101_0) (smallGood_of small_slice101_1)) (smallGood_of small_slice101_2)) (smallGood_of small_slice101_3)) (smallGood_of small_slice101_4)) (smallGood_of small_slice101_5)) (smallGood_of small_slice101_6)) (smallGood_of small_slice101_7)) (smallGood_of small_slice101_8)) (by decide +kernel)
theorem small_run101 : smallRun 101 := smallRuns_of (a := 10) (smallRuns_add (a := 9) (b := 1) (small_part101_0) small_part101_1) (by decide +kernel)
theorem small_clear102 : smallClears 102 := smallClear_of (a := 12) (join (a := 11) (b := 1) (join (a := 10) (b := 1) (join (a := 9) (b := 1) (join (a := 7) (b := 2) (join (a := 3) (b := 4) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice102_0) (smallGood_of small_slice102_1)) (smallGood_of small_slice102_2)) (smallGood_of small_slice102_3)) (smallGood_of small_slice102_4)) (smallGood_of small_slice102_5)) (smallGood_of small_slice102_6)) (smallGood_of small_slice102_7)) (by decide +kernel)
theorem small_run102 : smallRun 102 := smallRuns_of (a := 12) (smallRuns_add (a := 7) (b := 5) (smallRuns_add (a := 6) (b := 1) (smallRuns_add (a := 5) (b := 1) (small_part102_0) small_part102_1) small_part102_2) small_part102_3) (by decide +kernel)
theorem small_clear103 : smallClears 103 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice103_0) (smallGood_of small_slice103_1)) (smallGood_of small_slice103_2)) (smallGood_of small_slice103_3)) (smallGood_of small_slice103_4)) (smallGood_of small_slice103_5)) (smallGood_of small_slice103_6)) (smallGood_of small_slice103_7)) (smallGood_of small_slice103_8)) (by decide +kernel)
theorem small_run103 : smallRun 103 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part103_0) small_part103_1) (by decide +kernel)
theorem small_clear104 : smallClears 104 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice104_0) (smallGood_of small_slice104_1)) (smallGood_of small_slice104_2)) (smallGood_of small_slice104_3)) (smallGood_of small_slice104_4)) (smallGood_of small_slice104_5)) (smallGood_of small_slice104_6)) (smallGood_of small_slice104_7)) (smallGood_of small_slice104_8)) (by decide +kernel)
theorem small_run104 : smallRun 104 := smallRuns_of (a := 9) (smallRuns_add (a := 5) (b := 4) (small_part104_0) small_part104_1) (by decide +kernel)
theorem small_clear105 : smallClears 105 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice105_0) (smallGood_of small_slice105_1)) (smallGood_of small_slice105_2)) (smallGood_of small_slice105_3)) (smallGood_of small_slice105_4)) (smallGood_of small_slice105_5)) (smallGood_of small_slice105_6)) (smallGood_of small_slice105_7)) (smallGood_of small_slice105_8)) (by decide +kernel)
theorem small_run105 : smallRun 105 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part105_0) small_part105_1) (by decide +kernel)
theorem small_clear106 : smallClears 106 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice106_0) (smallGood_of small_slice106_1)) (smallGood_of small_slice106_2)) (smallGood_of small_slice106_3)) (smallGood_of small_slice106_4)) (smallGood_of small_slice106_5)) (smallGood_of small_slice106_6)) (smallGood_of small_slice106_7)) (smallGood_of small_slice106_8)) (by decide +kernel)
theorem small_run106 : smallRun 106 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part106_0) small_part106_1) (by decide +kernel)
theorem small_clear107 : smallClears 107 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice107_0) (smallGood_of small_slice107_1)) (smallGood_of small_slice107_2)) (smallGood_of small_slice107_3)) (smallGood_of small_slice107_4)) (smallGood_of small_slice107_5)) (smallGood_of small_slice107_6)) (smallGood_of small_slice107_7)) (smallGood_of small_slice107_8)) (by decide +kernel)
theorem small_run107 : smallRun 107 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part107_0) small_part107_1) (by decide +kernel)
theorem small_clear108 : smallClears 108 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice108_0) (smallGood_of small_slice108_1)) (smallGood_of small_slice108_2)) (smallGood_of small_slice108_3)) (smallGood_of small_slice108_4)) (smallGood_of small_slice108_5)) (smallGood_of small_slice108_6)) (smallGood_of small_slice108_7)) (smallGood_of small_slice108_8)) (by decide +kernel)
theorem small_run108 : smallRun 108 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part108_0) small_part108_1) (by decide +kernel)
theorem small_clear109 : smallClears 109 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice109_0) (smallGood_of small_slice109_1)) (smallGood_of small_slice109_2)) (smallGood_of small_slice109_3)) (smallGood_of small_slice109_4)) (smallGood_of small_slice109_5)) (smallGood_of small_slice109_6)) (smallGood_of small_slice109_7)) (smallGood_of small_slice109_8)) (by decide +kernel)
theorem small_run109 : smallRun 109 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part109_0) small_part109_1) (by decide +kernel)
theorem small_clear110 : smallClears 110 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice110_0) (smallGood_of small_slice110_1)) (smallGood_of small_slice110_2)) (smallGood_of small_slice110_3)) (smallGood_of small_slice110_4)) (smallGood_of small_slice110_5)) (smallGood_of small_slice110_6)) (smallGood_of small_slice110_7)) (smallGood_of small_slice110_8)) (by decide +kernel)
theorem small_run110 : smallRun 110 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part110_0) small_part110_1) (by decide +kernel)
theorem small_clear111 : smallClears 111 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice111_0) (smallGood_of small_slice111_1)) (smallGood_of small_slice111_2)) (smallGood_of small_slice111_3)) (smallGood_of small_slice111_4)) (smallGood_of small_slice111_5)) (smallGood_of small_slice111_6)) (smallGood_of small_slice111_7)) (smallGood_of small_slice111_8)) (by decide +kernel)
theorem small_run111 : smallRun 111 := smallRuns_of (a := 9) (smallRuns_add (a := 7) (b := 2) (small_part111_0) small_part111_1) (by decide +kernel)
theorem small_clear112 : smallClears 112 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice112_0) (smallGood_of small_slice112_1)) (smallGood_of small_slice112_2)) (smallGood_of small_slice112_3)) (smallGood_of small_slice112_4)) (smallGood_of small_slice112_5)) (smallGood_of small_slice112_6)) (smallGood_of small_slice112_7)) (smallGood_of small_slice112_8)) (by decide +kernel)
theorem small_run112 : smallRun 112 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part112_0) small_part112_1) (by decide +kernel)
theorem small_clear113 : smallClears 113 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice113_0) (smallGood_of small_slice113_1)) (smallGood_of small_slice113_2)) (smallGood_of small_slice113_3)) (smallGood_of small_slice113_4)) (smallGood_of small_slice113_5)) (smallGood_of small_slice113_6)) (smallGood_of small_slice113_7)) (smallGood_of small_slice113_8)) (by decide +kernel)
theorem small_run113 : smallRun 113 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part113_0) small_part113_1) (by decide +kernel)
theorem small_clear114 : smallClears 114 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice114_0) (smallGood_of small_slice114_1)) (smallGood_of small_slice114_2)) (smallGood_of small_slice114_3)) (smallGood_of small_slice114_4)) (smallGood_of small_slice114_5)) (smallGood_of small_slice114_6)) (smallGood_of small_slice114_7)) (smallGood_of small_slice114_8)) (by decide +kernel)
theorem small_run114 : smallRun 114 := smallRuns_of (a := 9) (smallRuns_add (a := 7) (b := 2) (small_part114_0) small_part114_1) (by decide +kernel)
theorem small_clear115 : smallClears 115 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice115_0) (smallGood_of small_slice115_1)) (smallGood_of small_slice115_2)) (smallGood_of small_slice115_3)) (smallGood_of small_slice115_4)) (smallGood_of small_slice115_5)) (smallGood_of small_slice115_6)) (smallGood_of small_slice115_7)) (smallGood_of small_slice115_8)) (by decide +kernel)
theorem small_run115 : smallRun 115 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part115_0) small_part115_1) (by decide +kernel)
theorem small_clear116 : smallClears 116 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice116_0) (smallGood_of small_slice116_1)) (smallGood_of small_slice116_2)) (smallGood_of small_slice116_3)) (smallGood_of small_slice116_4)) (smallGood_of small_slice116_5)) (smallGood_of small_slice116_6)) (smallGood_of small_slice116_7)) (smallGood_of small_slice116_8)) (by decide +kernel)
theorem small_run116 : smallRun 116 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part116_0) small_part116_1) (by decide +kernel)
theorem small_clear117 : smallClears 117 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice117_0) (smallGood_of small_slice117_1)) (smallGood_of small_slice117_2)) (smallGood_of small_slice117_3)) (smallGood_of small_slice117_4)) (smallGood_of small_slice117_5)) (smallGood_of small_slice117_6)) (smallGood_of small_slice117_7)) (smallGood_of small_slice117_8)) (by decide +kernel)
theorem small_run117 : smallRun 117 := smallRuns_of (a := 9) (smallRuns_add (a := 7) (b := 2) (small_part117_0) small_part117_1) (by decide +kernel)
theorem small_clear118 : smallClears 118 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice118_0) (smallGood_of small_slice118_1)) (smallGood_of small_slice118_2)) (smallGood_of small_slice118_3)) (smallGood_of small_slice118_4)) (smallGood_of small_slice118_5)) (smallGood_of small_slice118_6)) (smallGood_of small_slice118_7)) (smallGood_of small_slice118_8)) (by decide +kernel)
theorem small_run118 : smallRun 118 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part118_0) small_part118_1) (by decide +kernel)
theorem small_clear119 : smallClears 119 := smallClear_of (a := 9) (join (a := 7) (b := 2) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice119_0) (smallGood_of small_slice119_1)) (smallGood_of small_slice119_2)) (smallGood_of small_slice119_3)) (smallGood_of small_slice119_4)) (smallGood_of small_slice119_5)) (smallGood_of small_slice119_6)) (smallGood_of small_slice119_7)) (by decide +kernel)
theorem small_run119 : smallRun 119 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part119_0) small_part119_1) (by decide +kernel)
theorem small_clear120 : smallClears 120 := smallClear_of (a := 9) (join (a := 7) (b := 2) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice120_0) (smallGood_of small_slice120_1)) (smallGood_of small_slice120_2)) (smallGood_of small_slice120_3)) (smallGood_of small_slice120_4)) (smallGood_of small_slice120_5)) (smallGood_of small_slice120_6)) (smallGood_of small_slice120_7)) (by decide +kernel)
theorem small_run120 : smallRun 120 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part120_0) small_part120_1) (by decide +kernel)
theorem small_clear121 : smallClears 121 := smallClear_of (a := 9) (join (a := 7) (b := 2) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (smallGood_of small_slice121_0) (smallGood_of small_slice121_1)) (smallGood_of small_slice121_2)) (smallGood_of small_slice121_3)) (smallGood_of small_slice121_4)) (smallGood_of small_slice121_5)) (smallGood_of small_slice121_6)) (by decide +kernel)
theorem small_run121 : smallRun 121 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part121_0) small_part121_1) (by decide +kernel)
theorem small_clear122 : smallClears 122 := smallClear_of (a := 9) (join (a := 7) (b := 2) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (smallGood_of small_slice122_0) (smallGood_of small_slice122_1)) (smallGood_of small_slice122_2)) (smallGood_of small_slice122_3)) (smallGood_of small_slice122_4)) (smallGood_of small_slice122_5)) (smallGood_of small_slice122_6)) (by decide +kernel)
theorem small_run122 : smallRun 122 := smallRuns_of (a := 9) (smallRuns_add (a := 6) (b := 3) (small_part122_0) small_part122_1) (by decide +kernel)
theorem small_clear123 : smallClears 123 := smallClear_of (a := 9) (join (a := 7) (b := 2) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (smallGood_of small_slice123_0) (smallGood_of small_slice123_1)) (smallGood_of small_slice123_2)) (smallGood_of small_slice123_3)) (smallGood_of small_slice123_4)) (smallGood_of small_slice123_5)) (smallGood_of small_slice123_6)) (by decide +kernel)
theorem small_run123 : smallRun 123 := smallRuns_of (a := 9) (smallRuns_add (a := 5) (b := 4) (small_part123_0) small_part123_1) (by decide +kernel)
theorem small_clear124 : smallClears 124 := smallClear_of (a := 9) (join (a := 7) (b := 2) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (smallGood_of small_slice124_0) (smallGood_of small_slice124_1)) (smallGood_of small_slice124_2)) (smallGood_of small_slice124_3)) (smallGood_of small_slice124_4)) (smallGood_of small_slice124_5)) (smallGood_of small_slice124_6)) (by decide +kernel)
theorem small_run124 : smallRun 124 := smallRuns_of (a := 9) (smallRuns_add (a := 8) (b := 1) (smallRuns_add (a := 4) (b := 4) (small_part124_0) small_part124_1) small_part124_2) (by decide +kernel)
theorem small_clear125 : smallClears 125 := smallClear_of (a := 9) (join (a := 8) (b := 1) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 2) (b := 2) (join (a := 1) (b := 1) (smallGood_of small_slice125_0) (smallGood_of small_slice125_1)) (smallGood_of small_slice125_2)) (smallGood_of small_slice125_3)) (smallGood_of small_slice125_4)) (smallGood_of small_slice125_5)) (smallGood_of small_slice125_6)) (smallGood_of small_slice125_7)) (by decide +kernel)
theorem small_run125 : smallRun 125 := smallRuns_of (a := 9) (smallRuns_add (a := 7) (b := 2) (smallRuns_add (a := 2) (b := 5) (small_part125_0) small_part125_1) small_part125_2) (by decide +kernel)
theorem small_clear126 : smallClears 126 := smallClear_of (a := 8) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice126_0) (smallGood_of small_slice126_1)) (smallGood_of small_slice126_2)) (smallGood_of small_slice126_3)) (smallGood_of small_slice126_4)) (smallGood_of small_slice126_5)) (smallGood_of small_slice126_6)) (smallGood_of small_slice126_7)) (by decide +kernel)
theorem small_run126 : smallRun 126 := smallRuns_of (a := 8) (smallRuns_add (a := 7) (b := 1) (smallRuns_add (a := 4) (b := 3) (small_part126_0) small_part126_1) small_part126_2) (by decide +kernel)
theorem small_clear127 : smallClears 127 := smallClear_of (a := 8) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice127_0) (smallGood_of small_slice127_1)) (smallGood_of small_slice127_2)) (smallGood_of small_slice127_3)) (smallGood_of small_slice127_4)) (smallGood_of small_slice127_5)) (smallGood_of small_slice127_6)) (smallGood_of small_slice127_7)) (by decide +kernel)
theorem small_run127 : smallRun 127 := smallRuns_of (a := 8) (smallRuns_add (a := 6) (b := 2) (smallRuns_add (a := 4) (b := 2) (smallRuns_add (a := 2) (b := 2) (small_part127_0) small_part127_1) small_part127_2) small_part127_3) (by decide +kernel)
theorem small_clear128 : smallClears 128 := smallClear_of (a := 8) (join (a := 7) (b := 1) (join (a := 6) (b := 1) (join (a := 5) (b := 1) (join (a := 4) (b := 1) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice128_0) (smallGood_of small_slice128_1)) (smallGood_of small_slice128_2)) (smallGood_of small_slice128_3)) (smallGood_of small_slice128_4)) (smallGood_of small_slice128_5)) (smallGood_of small_slice128_6)) (smallGood_of small_slice128_7)) (by decide +kernel)
theorem small_run128 : smallRun 128 := smallRuns_of (a := 8) (smallRuns_add (a := 7) (b := 1) (smallRuns_add (a := 6) (b := 1) (smallRuns_add (a := 5) (b := 1) (smallRuns_add (a := 4) (b := 1) (smallRuns_add (a := 3) (b := 1) (smallRuns_add (a := 2) (b := 1) (small_part128_0) small_part128_1) small_part128_2) small_part128_3) small_part128_4) small_part128_5) small_part128_6) (by decide +kernel)
theorem small_clear129 : smallClears 129 := smallClear_of (a := 4) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice129_0) (smallGood_of small_slice129_1)) (smallGood_of small_slice129_2)) (smallGood_of small_slice129_3)) (by decide +kernel)
theorem small_run129 : smallRun 129 := smallRuns_of (a := 4) (smallRuns_add (a := 3) (b := 1) (smallRuns_add (a := 1) (b := 2) (small_part129_0) small_part129_1) small_part129_2) (by decide +kernel)
theorem small_clear130 : smallClears 130 := smallClear_of (a := 4) (join (a := 3) (b := 1) (join (a := 2) (b := 1) (join (a := 1) (b := 1) (smallGood_of small_slice130_0) (smallGood_of small_slice130_1)) (smallGood_of small_slice130_2)) (smallGood_of small_slice130_3)) (by decide +kernel)
theorem small_run130 : smallRun 130 := smallRuns_of (a := 4) (smallRuns_add (a := 3) (b := 1) (smallRuns_add (a := 2) (b := 1) (smallRuns_add (a := 1) (b := 1) (small_part130_0) small_part130_1) small_part130_2) small_part130_3) (by decide +kernel)
theorem wide_cell0 : WideClear 1 0 (widePieces 0) := wideClear_of (a := 1) (wideGood_of wide_slice0_0) (by decide +kernel)
theorem wide_cell1 : WideClear 1 1 (widePieces 1) := wideClear_of (a := 2) (wideGood_of wide_slice1_0) (by decide +kernel)
theorem wide_cell2 : WideClear 1 2 (widePieces 2) := wideClear_of (a := 1) (wideGood_of wide_slice2_0) (by decide +kernel)
theorem wide_cell3 : WideClear 1 3 (widePieces 3) := wideClear_of (a := 1) (wideGood_of wide_slice3_0) (by decide +kernel)
theorem wide_cell4 : WideClear 1 4 (widePieces 4) := wideClear_of (a := 1) (wideGood_of wide_slice4_0) (by decide +kernel)
theorem wide_cell5 : WideClear 1 5 (widePieces 5) := wideClear_of (a := 1) (wideGood_of wide_slice5_0) (by decide +kernel)
theorem wide_cell6 : WideClear 1 6 (widePieces 6) := wideClear_of (a := 1) (wideGood_of wide_slice6_0) (by decide +kernel)
theorem wide_cell7 : WideClear 1 7 (widePieces 7) := wideClear_of (a := 1) (wideGood_of wide_slice7_0) (by decide +kernel)
theorem wide_cell8 : WideClear 1 8 (widePieces 8) := wideClear_of (a := 1) (wideGood_of wide_slice8_0) (by decide +kernel)
theorem wide_cell9 : WideClear 1 9 (widePieces 9) := wideClear_of (a := 1) (wideGood_of wide_slice9_0) (by decide +kernel)
theorem wide_cell10 : WideClear 1 10 (widePieces 10) := wideClear_of (a := 1) (wideGood_of wide_slice10_0) (by decide +kernel)
theorem wide_cell11 : WideClear 1 11 (widePieces 11) := wideClear_of (a := 1) (wideGood_of wide_slice11_0) (by decide +kernel)
theorem wide_cell12 : WideClear 1 12 (widePieces 12) := wideClear_of (a := 1) (wideGood_of wide_slice12_0) (by decide +kernel)
theorem wide_cell13 : WideClear 1 13 (widePieces 13) := wideClear_of (a := 1) (wideGood_of wide_slice13_0) (by decide +kernel)
theorem wide_cell14 : WideClear 1 14 (widePieces 14) := wideClear_of (a := 1) (wideGood_of wide_slice14_0) (by decide +kernel)
theorem wide_cell15 : WideClear 1 15 (widePieces 15) := wideClear_of (a := 1) (wideGood_of wide_slice15_0) (by decide +kernel)
theorem wide_cell16 : WideClear 1 16 (widePieces 16) := wideClear_of (a := 1) (wideGood_of wide_slice16_0) (by decide +kernel)
theorem wide_cell17 : WideClear 1 17 (widePieces 17) := wideClear_of (a := 2) (wideGood_of wide_slice17_0) (by decide +kernel)
theorem wide_cell18 : WideClear 1 18 (widePieces 18) := wideClear_of (a := 1) (wideGood_of wide_slice18_0) (by decide +kernel)
theorem wide_cell19 : WideClear 1 19 (widePieces 19) := wideClear_of (a := 1) (wideGood_of wide_slice19_0) (by decide +kernel)
theorem wide_cell20 : WideClear 1 20 (widePieces 20) := wideClear_of (a := 1) (wideGood_of wide_slice20_0) (by decide +kernel)
theorem wide_cell21 : WideClear 1 21 (widePieces 21) := wideClear_of (a := 1) (wideGood_of wide_slice21_0) (by decide +kernel)
theorem wide_cell22 : WideClear 1 22 (widePieces 22) := wideClear_of (a := 1) (wideGood_of wide_slice22_0) (by decide +kernel)
theorem wide_cell23 : WideClear 1 23 (widePieces 23) := wideClear_of (a := 1) (wideGood_of wide_slice23_0) (by decide +kernel)
theorem wide_cell24 : WideClear 1 24 (widePieces 24) := wideClear_of (a := 1) (wideGood_of wide_slice24_0) (by decide +kernel)
theorem wide_cell25 : WideClear 1 25 (widePieces 25) := wideClear_of (a := 1) (wideGood_of wide_slice25_0) (by decide +kernel)
theorem wide_cell26 : WideClear 1 26 (widePieces 26) := wideClear_of (a := 1) (wideGood_of wide_slice26_0) (by decide +kernel)
theorem wide_cell27 : WideClear 1 27 (widePieces 27) := wideClear_of (a := 1) (wideGood_of wide_slice27_0) (by decide +kernel)
theorem wide_cell28 : WideClear 1 28 (widePieces 28) := wideClear_of (a := 1) (wideGood_of wide_slice28_0) (by decide +kernel)
theorem wide_cell29 : WideClear 1 29 (widePieces 29) := wideClear_of (a := 1) (wideGood_of wide_slice29_0) (by decide +kernel)
theorem wide_cell30 : WideClear 1 30 (widePieces 30) := wideClear_of (a := 1) (wideGood_of wide_slice30_0) (by decide +kernel)
theorem wide_cell31 : WideClear 1 31 (widePieces 31) := wideClear_of (a := 1) (wideGood_of wide_slice31_0) (by decide +kernel)
theorem wide_cell32 : WideClear 1 32 (widePieces 32) := wideClear_of (a := 1) (wideGood_of wide_slice32_0) (by decide +kernel)
theorem wide_cell33 : WideClear 1 33 (widePieces 33) := wideClear_of (a := 1) (wideGood_of wide_slice33_0) (by decide +kernel)
theorem wide_cell34 : WideClear 1 34 (widePieces 34) := wideClear_of (a := 2) (wideGood_of wide_slice34_0) (by decide +kernel)
theorem wide_cell35 : WideClear 1 35 (widePieces 35) := wideClear_of (a := 1) (wideGood_of wide_slice35_0) (by decide +kernel)
theorem wide_cell36 : WideClear 1 36 (widePieces 36) := wideClear_of (a := 1) (wideGood_of wide_slice36_0) (by decide +kernel)
theorem wide_cell37 : WideClear 1 37 (widePieces 37) := wideClear_of (a := 1) (wideGood_of wide_slice37_0) (by decide +kernel)
theorem wide_cell38 : WideClear 1 38 (widePieces 38) := wideClear_of (a := 1) (wideGood_of wide_slice38_0) (by decide +kernel)
theorem wide_cell39 : WideClear 1 39 (widePieces 39) := wideClear_of (a := 1) (wideGood_of wide_slice39_0) (by decide +kernel)
theorem wide_cell40 : WideClear 1 40 (widePieces 40) := wideClear_of (a := 1) (wideGood_of wide_slice40_0) (by decide +kernel)
theorem wide_cell41 : WideClear 1 41 (widePieces 41) := wideClear_of (a := 1) (wideGood_of wide_slice41_0) (by decide +kernel)
theorem wide_cell42 : WideClear 1 42 (widePieces 42) := wideClear_of (a := 1) (wideGood_of wide_slice42_0) (by decide +kernel)
theorem wide_cell43 : WideClear 1 43 (widePieces 43) := wideClear_of (a := 1) (wideGood_of wide_slice43_0) (by decide +kernel)
theorem wide_cell44 : WideClear 1 44 (widePieces 44) := wideClear_of (a := 1) (wideGood_of wide_slice44_0) (by decide +kernel)
theorem wide_cell45 : WideClear 1 45 (widePieces 45) := wideClear_of (a := 1) (wideGood_of wide_slice45_0) (by decide +kernel)
theorem wide_cell46 : WideClear 1 46 (widePieces 46) := wideClear_of (a := 1) (wideGood_of wide_slice46_0) (by decide +kernel)
theorem wide_cell47 : WideClear 1 47 (widePieces 47) := wideClear_of (a := 1) (wideGood_of wide_slice47_0) (by decide +kernel)
theorem wide_cell48 : WideClear 1 48 (widePieces 48) := wideClear_of (a := 1) (wideGood_of wide_slice48_0) (by decide +kernel)
theorem wide_cell49 : WideClear 1 49 (widePieces 49) := wideClear_of (a := 1) (wideGood_of wide_slice49_0) (by decide +kernel)
theorem wide_cell50 : WideClear 1 50 (widePieces 50) := wideClear_of (a := 2) (wideGood_of wide_slice50_0) (by decide +kernel)
theorem wide_cell51 : WideClear 1 51 (widePieces 51) := wideClear_of (a := 1) (wideGood_of wide_slice51_0) (by decide +kernel)
theorem wide_cell52 : WideClear 1 52 (widePieces 52) := wideClear_of (a := 1) (wideGood_of wide_slice52_0) (by decide +kernel)
theorem wide_cell53 : WideClear 1 53 (widePieces 53) := wideClear_of (a := 1) (wideGood_of wide_slice53_0) (by decide +kernel)
theorem wide_cell54 : WideClear 1 54 (widePieces 54) := wideClear_of (a := 1) (wideGood_of wide_slice54_0) (by decide +kernel)
theorem wide_cell55 : WideClear 1 55 (widePieces 55) := wideClear_of (a := 1) (wideGood_of wide_slice55_0) (by decide +kernel)
theorem wide_cell56 : WideClear 1 56 (widePieces 56) := wideClear_of (a := 1) (wideGood_of wide_slice56_0) (by decide +kernel)
theorem wide_cell57 : WideClear 1 57 (widePieces 57) := wideClear_of (a := 1) (wideGood_of wide_slice57_0) (by decide +kernel)
theorem wide_cell58 : WideClear 1 58 (widePieces 58) := wideClear_of (a := 1) (wideGood_of wide_slice58_0) (by decide +kernel)
theorem wide_cell59 : WideClear 1 59 (widePieces 59) := wideClear_of (a := 1) (wideGood_of wide_slice59_0) (by decide +kernel)
theorem wide_cell60 : WideClear 1 60 (widePieces 60) := wideClear_of (a := 1) (wideGood_of wide_slice60_0) (by decide +kernel)
theorem wide_cell61 : WideClear 1 61 (widePieces 61) := wideClear_of (a := 1) (wideGood_of wide_slice61_0) (by decide +kernel)
theorem wide_cell62 : WideClear 1 62 (widePieces 62) := wideClear_of (a := 1) (wideGood_of wide_slice62_0) (by decide +kernel)
theorem wide_cell63 : WideClear 1 63 (widePieces 63) := wideClear_of (a := 1) (wideGood_of wide_slice63_0) (by decide +kernel)
theorem wide_cell64 : WideClear 1 64 (widePieces 64) := wideClear_of (a := 1) (wideGood_of wide_slice64_0) (by decide +kernel)
theorem wide_cell65 : WideClear 1 65 (widePieces 65) := wideClear_of (a := 1) (wideGood_of wide_slice65_0) (by decide +kernel)
theorem wide_cell66 : WideClear 1 66 (widePieces 66) := wideClear_of (a := 2) (wideGood_of wide_slice66_0) (by decide +kernel)
theorem wide_cell67 : WideClear 1 67 (widePieces 67) := wideClear_of (a := 1) (wideGood_of wide_slice67_0) (by decide +kernel)
theorem wide_cell68 : WideClear 1 68 (widePieces 68) := wideClear_of (a := 1) (wideGood_of wide_slice68_0) (by decide +kernel)
theorem wide_cell69 : WideClear 1 69 (widePieces 69) := wideClear_of (a := 1) (wideGood_of wide_slice69_0) (by decide +kernel)
theorem wide_cell70 : WideClear 1 70 (widePieces 70) := wideClear_of (a := 1) (wideGood_of wide_slice70_0) (by decide +kernel)
theorem wide_cell71 : WideClear 1 71 (widePieces 71) := wideClear_of (a := 1) (wideGood_of wide_slice71_0) (by decide +kernel)
theorem wide_cell72 : WideClear 1 72 (widePieces 72) := wideClear_of (a := 1) (wideGood_of wide_slice72_0) (by decide +kernel)
theorem wide_cell73 : WideClear 1 73 (widePieces 73) := wideClear_of (a := 1) (wideGood_of wide_slice73_0) (by decide +kernel)
theorem wide_cell74 : WideClear 1 74 (widePieces 74) := wideClear_of (a := 1) (wideGood_of wide_slice74_0) (by decide +kernel)
theorem wide_cell75 : WideClear 1 75 (widePieces 75) := wideClear_of (a := 1) (wideGood_of wide_slice75_0) (by decide +kernel)
theorem wide_cell76 : WideClear 1 76 (widePieces 76) := wideClear_of (a := 1) (wideGood_of wide_slice76_0) (by decide +kernel)
theorem wide_cell77 : WideClear 1 77 (widePieces 77) := wideClear_of (a := 1) (wideGood_of wide_slice77_0) (by decide +kernel)
theorem wide_cell78 : WideClear 1 78 (widePieces 78) := wideClear_of (a := 1) (wideGood_of wide_slice78_0) (by decide +kernel)
theorem wide_cell79 : WideClear 1 79 (widePieces 79) := wideClear_of (a := 1) (wideGood_of wide_slice79_0) (by decide +kernel)
theorem wide_cell80 : WideClear 1 80 (widePieces 80) := wideClear_of (a := 1) (wideGood_of wide_slice80_0) (by decide +kernel)
theorem wide_cell81 : WideClear 1 81 (widePieces 81) := wideClear_of (a := 1) (wideGood_of wide_slice81_0) (by decide +kernel)
theorem wide_cell82 : WideClear 1 82 (widePieces 82) := wideClear_of (a := 2) (wideGood_of wide_slice82_0) (by decide +kernel)
theorem wide_cell83 : WideClear 1 83 (widePieces 83) := wideClear_of (a := 1) (wideGood_of wide_slice83_0) (by decide +kernel)
theorem wide_cell84 : WideClear 1 84 (widePieces 84) := wideClear_of (a := 1) (wideGood_of wide_slice84_0) (by decide +kernel)
theorem wide_cell85 : WideClear 1 85 (widePieces 85) := wideClear_of (a := 1) (wideGood_of wide_slice85_0) (by decide +kernel)
theorem wide_cell86 : WideClear 1 86 (widePieces 86) := wideClear_of (a := 1) (wideGood_of wide_slice86_0) (by decide +kernel)
theorem wide_cell87 : WideClear 1 87 (widePieces 87) := wideClear_of (a := 1) (wideGood_of wide_slice87_0) (by decide +kernel)
theorem wide_cell88 : WideClear 1 88 (widePieces 88) := wideClear_of (a := 1) (wideGood_of wide_slice88_0) (by decide +kernel)
theorem wide_cell89 : WideClear 1 89 (widePieces 89) := wideClear_of (a := 1) (wideGood_of wide_slice89_0) (by decide +kernel)
theorem wide_cell90 : WideClear 1 90 (widePieces 90) := wideClear_of (a := 1) (wideGood_of wide_slice90_0) (by decide +kernel)
theorem wide_cell91 : WideClear 1 91 (widePieces 91) := wideClear_of (a := 1) (wideGood_of wide_slice91_0) (by decide +kernel)
theorem wide_cell92 : WideClear 1 92 (widePieces 92) := wideClear_of (a := 1) (wideGood_of wide_slice92_0) (by decide +kernel)
theorem wide_cell93 : WideClear 1 93 (widePieces 93) := wideClear_of (a := 1) (wideGood_of wide_slice93_0) (by decide +kernel)
theorem wide_cell94 : WideClear 1 94 (widePieces 94) := wideClear_of (a := 1) (wideGood_of wide_slice94_0) (by decide +kernel)
theorem wide_cell95 : WideClear 1 95 (widePieces 95) := wideClear_of (a := 1) (wideGood_of wide_slice95_0) (by decide +kernel)
theorem wide_cell96 : WideClear 1 96 (widePieces 96) := wideClear_of (a := 1) (wideGood_of wide_slice96_0) (by decide +kernel)
theorem wide_cell97 : WideClear 1 97 (widePieces 97) := wideClear_of (a := 1) (wideGood_of wide_slice97_0) (by decide +kernel)
theorem wide_cell98 : WideClear 1 98 (widePieces 98) := wideClear_of (a := 2) (wideGood_of wide_slice98_0) (by decide +kernel)
theorem wide_cell99 : WideClear 1 99 (widePieces 99) := wideClear_of (a := 1) (wideGood_of wide_slice99_0) (by decide +kernel)
theorem wide_cell100 : WideClear 1 100 (widePieces 100) := wideClear_of (a := 1) (wideGood_of wide_slice100_0) (by decide +kernel)
theorem wide_cell101 : WideClear 1 101 (widePieces 101) := wideClear_of (a := 1) (wideGood_of wide_slice101_0) (by decide +kernel)
theorem wide_cell102 : WideClear 1 102 (widePieces 102) := wideClear_of (a := 1) (wideGood_of wide_slice102_0) (by decide +kernel)
theorem wide_cell103 : WideClear 1 103 (widePieces 103) := wideClear_of (a := 1) (wideGood_of wide_slice103_0) (by decide +kernel)
theorem wide_cell104 : WideClear 1 104 (widePieces 104) := wideClear_of (a := 1) (wideGood_of wide_slice104_0) (by decide +kernel)
theorem wide_cell105 : WideClear 1 105 (widePieces 105) := wideClear_of (a := 1) (wideGood_of wide_slice105_0) (by decide +kernel)
theorem wide_cell106 : WideClear 1 106 (widePieces 106) := wideClear_of (a := 1) (wideGood_of wide_slice106_0) (by decide +kernel)
theorem wide_cell107 : WideClear 1 107 (widePieces 107) := wideClear_of (a := 1) (wideGood_of wide_slice107_0) (by decide +kernel)
theorem wide_cell108 : WideClear 1 108 (widePieces 108) := wideClear_of (a := 1) (wideGood_of wide_slice108_0) (by decide +kernel)
theorem wide_cell109 : WideClear 1 109 (widePieces 109) := wideClear_of (a := 1) (wideGood_of wide_slice109_0) (by decide +kernel)
theorem wide_cell110 : WideClear 1 110 (widePieces 110) := wideClear_of (a := 1) (wideGood_of wide_slice110_0) (by decide +kernel)
theorem wide_cell111 : WideClear 1 111 (widePieces 111) := wideClear_of (a := 1) (wideGood_of wide_slice111_0) (by decide +kernel)
theorem wide_cell112 : WideClear 1 112 (widePieces 112) := wideClear_of (a := 1) (wideGood_of wide_slice112_0) (by decide +kernel)
theorem wide_cell113 : WideClear 1 113 (widePieces 113) := wideClear_of (a := 1) (wideGood_of wide_slice113_0) (by decide +kernel)
theorem wide_cell114 : WideClear 1 114 (widePieces 114) := wideClear_of (a := 2) (wideGood_of wide_slice114_0) (by decide +kernel)
theorem wide_cell115 : WideClear 1 115 (widePieces 115) := wideClear_of (a := 1) (wideGood_of wide_slice115_0) (by decide +kernel)
theorem wide_cell116 : WideClear 1 116 (widePieces 116) := wideClear_of (a := 1) (wideGood_of wide_slice116_0) (by decide +kernel)
theorem wide_cell117 : WideClear 1 117 (widePieces 117) := wideClear_of (a := 1) (wideGood_of wide_slice117_0) (by decide +kernel)
theorem wide_cell118 : WideClear 1 118 (widePieces 118) := wideClear_of (a := 1) (wideGood_of wide_slice118_0) (by decide +kernel)
theorem wide_cell119 : WideClear 1 119 (widePieces 119) := wideClear_of (a := 1) (wideGood_of wide_slice119_0) (by decide +kernel)
theorem wide_cell120 : WideClear 1 120 (widePieces 120) := wideClear_of (a := 1) (wideGood_of wide_slice120_0) (by decide +kernel)
theorem wide_cell121 : WideClear 1 121 (widePieces 121) := wideClear_of (a := 1) (wideGood_of wide_slice121_0) (by decide +kernel)
theorem wide_cell122 : WideClear 1 122 (widePieces 122) := wideClear_of (a := 1) (wideGood_of wide_slice122_0) (by decide +kernel)
theorem wide_cell123 : WideClear 1 123 (widePieces 123) := wideClear_of (a := 1) (wideGood_of wide_slice123_0) (by decide +kernel)
theorem wide_cell124 : WideClear 1 124 (widePieces 124) := wideClear_of (a := 1) (wideGood_of wide_slice124_0) (by decide +kernel)
theorem wide_cell125 : WideClear 1 125 (widePieces 125) := wideClear_of (a := 1) (wideGood_of wide_slice125_0) (by decide +kernel)
theorem wide_cell126 : WideClear 1 126 (widePieces 126) := wideClear_of (a := 1) (wideGood_of wide_slice126_0) (by decide +kernel)
theorem wide_cell127 : WideClear 1 127 (widePieces 127) := wideClear_of (a := 1) (wideGood_of wide_slice127_0) (by decide +kernel)
theorem wide_cell128 : WideClear 1 128 (widePieces 128) := wideClear_of (a := 1) (wideGood_of wide_slice128_0) (by decide +kernel)
theorem wide_cell129 : WideClear 1 129 (widePieces 129) := wideClear_of (a := 1) (wideGood_of wide_slice129_0) (by decide +kernel)
theorem wide_cell130 : WideClear 1 130 (widePieces 130) := wideClear_of (a := 2) (wideGood_of wide_slice130_0) (by decide +kernel)
theorem wide_cell131 : WideClear 1 131 (widePieces 131) := wideClear_of (a := 1) (wideGood_of wide_slice131_0) (by decide +kernel)
theorem wide_cell132 : WideClear 1 132 (widePieces 132) := wideClear_of (a := 1) (wideGood_of wide_slice132_0) (by decide +kernel)
theorem wide_cell133 : WideClear 1 133 (widePieces 133) := wideClear_of (a := 1) (wideGood_of wide_slice133_0) (by decide +kernel)
theorem wide_cell134 : WideClear 1 134 (widePieces 134) := wideClear_of (a := 1) (wideGood_of wide_slice134_0) (by decide +kernel)
theorem wide_cell135 : WideClear 1 135 (widePieces 135) := wideClear_of (a := 1) (wideGood_of wide_slice135_0) (by decide +kernel)
theorem wide_cell136 : WideClear 1 136 (widePieces 136) := wideClear_of (a := 1) (wideGood_of wide_slice136_0) (by decide +kernel)
theorem wide_cell137 : WideClear 1 137 (widePieces 137) := wideClear_of (a := 1) (wideGood_of wide_slice137_0) (by decide +kernel)
theorem wide_cell138 : WideClear 1 138 (widePieces 138) := wideClear_of (a := 1) (wideGood_of wide_slice138_0) (by decide +kernel)
theorem wide_cell139 : WideClear 1 139 (widePieces 139) := wideClear_of (a := 1) (wideGood_of wide_slice139_0) (by decide +kernel)
theorem wide_cell140 : WideClear 1 140 (widePieces 140) := wideClear_of (a := 1) (wideGood_of wide_slice140_0) (by decide +kernel)
theorem wide_cell141 : WideClear 1 141 (widePieces 141) := wideClear_of (a := 1) (wideGood_of wide_slice141_0) (by decide +kernel)
theorem wide_cell142 : WideClear 1 142 (widePieces 142) := wideClear_of (a := 1) (wideGood_of wide_slice142_0) (by decide +kernel)
theorem wide_cell143 : WideClear 1 143 (widePieces 143) := wideClear_of (a := 1) (wideGood_of wide_slice143_0) (by decide +kernel)
theorem wide_cell144 : WideClear 1 144 (widePieces 144) := wideClear_of (a := 1) (wideGood_of wide_slice144_0) (by decide +kernel)
theorem wide_cell145 : WideClear 1 145 (widePieces 145) := wideClear_of (a := 1) (wideGood_of wide_slice145_0) (by decide +kernel)
theorem wide_cell146 : WideClear 1 146 (widePieces 146) := wideClear_of (a := 2) (wideGood_of wide_slice146_0) (by decide +kernel)
theorem wide_cell147 : WideClear 1 147 (widePieces 147) := wideClear_of (a := 1) (wideGood_of wide_slice147_0) (by decide +kernel)
theorem wide_cell148 : WideClear 1 148 (widePieces 148) := wideClear_of (a := 1) (wideGood_of wide_slice148_0) (by decide +kernel)
theorem wide_cell149 : WideClear 1 149 (widePieces 149) := wideClear_of (a := 1) (wideGood_of wide_slice149_0) (by decide +kernel)
theorem wide_cell150 : WideClear 1 150 (widePieces 150) := wideClear_of (a := 1) (wideGood_of wide_slice150_0) (by decide +kernel)
theorem wide_cell151 : WideClear 1 151 (widePieces 151) := wideClear_of (a := 1) (wideGood_of wide_slice151_0) (by decide +kernel)
theorem wide_cell152 : WideClear 1 152 (widePieces 152) := wideClear_of (a := 1) (wideGood_of wide_slice152_0) (by decide +kernel)
theorem wide_cell153 : WideClear 1 153 (widePieces 153) := wideClear_of (a := 1) (wideGood_of wide_slice153_0) (by decide +kernel)
theorem wide_cell154 : WideClear 1 154 (widePieces 154) := wideClear_of (a := 1) (wideGood_of wide_slice154_0) (by decide +kernel)
theorem wide_cell155 : WideClear 1 155 (widePieces 155) := wideClear_of (a := 1) (wideGood_of wide_slice155_0) (by decide +kernel)
theorem wide_cell156 : WideClear 1 156 (widePieces 156) := wideClear_of (a := 1) (wideGood_of wide_slice156_0) (by decide +kernel)
theorem wide_cell157 : WideClear 1 157 (widePieces 157) := wideClear_of (a := 1) (wideGood_of wide_slice157_0) (by decide +kernel)
theorem wide_cell158 : WideClear 1 158 (widePieces 158) := wideClear_of (a := 1) (wideGood_of wide_slice158_0) (by decide +kernel)
theorem wide_cell159 : WideClear 1 159 (widePieces 159) := wideClear_of (a := 1) (wideGood_of wide_slice159_0) (by decide +kernel)
theorem wide_cell160 : WideClear 1 160 (widePieces 160) := wideClear_of (a := 1) (wideGood_of wide_slice160_0) (by decide +kernel)
theorem wide_cell161 : WideClear 1 161 (widePieces 161) := wideClear_of (a := 1) (wideGood_of wide_slice161_0) (by decide +kernel)
theorem wide_cell162 : WideClear 1 162 (widePieces 162) := wideClear_of (a := 2) (wideGood_of wide_slice162_0) (by decide +kernel)
theorem wide_cell163 : WideClear 1 163 (widePieces 163) := wideClear_of (a := 1) (wideGood_of wide_slice163_0) (by decide +kernel)
theorem wide_cell164 : WideClear 1 164 (widePieces 164) := wideClear_of (a := 1) (wideGood_of wide_slice164_0) (by decide +kernel)
theorem wide_cell165 : WideClear 1 165 (widePieces 165) := wideClear_of (a := 1) (wideGood_of wide_slice165_0) (by decide +kernel)
theorem wide_cell166 : WideClear 1 166 (widePieces 166) := wideClear_of (a := 1) (wideGood_of wide_slice166_0) (by decide +kernel)
theorem wide_cell167 : WideClear 1 167 (widePieces 167) := wideClear_of (a := 1) (wideGood_of wide_slice167_0) (by decide +kernel)
theorem wide_cell168 : WideClear 1 168 (widePieces 168) := wideClear_of (a := 1) (wideGood_of wide_slice168_0) (by decide +kernel)
theorem wide_cell169 : WideClear 1 169 (widePieces 169) := wideClear_of (a := 1) (wideGood_of wide_slice169_0) (by decide +kernel)
theorem wide_cell170 : WideClear 1 170 (widePieces 170) := wideClear_of (a := 1) (wideGood_of wide_slice170_0) (by decide +kernel)
theorem wide_cell171 : WideClear 1 171 (widePieces 171) := wideClear_of (a := 1) (wideGood_of wide_slice171_0) (by decide +kernel)
theorem wide_cell172 : WideClear 1 172 (widePieces 172) := wideClear_of (a := 1) (wideGood_of wide_slice172_0) (by decide +kernel)
theorem wide_cell173 : WideClear 1 173 (widePieces 173) := wideClear_of (a := 1) (wideGood_of wide_slice173_0) (by decide +kernel)
theorem wide_cell174 : WideClear 1 174 (widePieces 174) := wideClear_of (a := 1) (wideGood_of wide_slice174_0) (by decide +kernel)
theorem wide_cell175 : WideClear 1 175 (widePieces 175) := wideClear_of (a := 1) (wideGood_of wide_slice175_0) (by decide +kernel)
theorem wide_cell176 : WideClear 1 176 (widePieces 176) := wideClear_of (a := 1) (wideGood_of wide_slice176_0) (by decide +kernel)
theorem wide_cell177 : WideClear 1 177 (widePieces 177) := wideClear_of (a := 1) (wideGood_of wide_slice177_0) (by decide +kernel)
theorem wide_cell178 : WideClear 1 178 (widePieces 178) := wideClear_of (a := 2) (wideGood_of wide_slice178_0) (by decide +kernel)
theorem wide_cell179 : WideClear 1 179 (widePieces 179) := wideClear_of (a := 1) (wideGood_of wide_slice179_0) (by decide +kernel)
theorem wide_cell180 : WideClear 1 180 (widePieces 180) := wideClear_of (a := 1) (wideGood_of wide_slice180_0) (by decide +kernel)
theorem wide_cell181 : WideClear 1 181 (widePieces 181) := wideClear_of (a := 1) (wideGood_of wide_slice181_0) (by decide +kernel)
theorem wide_cell182 : WideClear 1 182 (widePieces 182) := wideClear_of (a := 1) (wideGood_of wide_slice182_0) (by decide +kernel)
theorem wide_cell183 : WideClear 1 183 (widePieces 183) := wideClear_of (a := 1) (wideGood_of wide_slice183_0) (by decide +kernel)
theorem wide_cell184 : WideClear 1 184 (widePieces 184) := wideClear_of (a := 1) (wideGood_of wide_slice184_0) (by decide +kernel)
theorem wide_cell185 : WideClear 1 185 (widePieces 185) := wideClear_of (a := 1) (wideGood_of wide_slice185_0) (by decide +kernel)
theorem wide_cell186 : WideClear 1 186 (widePieces 186) := wideClear_of (a := 1) (wideGood_of wide_slice186_0) (by decide +kernel)
theorem wide_cell187 : WideClear 1 187 (widePieces 187) := wideClear_of (a := 1) (wideGood_of wide_slice187_0) (by decide +kernel)
theorem wide_cell188 : WideClear 1 188 (widePieces 188) := wideClear_of (a := 1) (wideGood_of wide_slice188_0) (by decide +kernel)
theorem wide_cell189 : WideClear 1 189 (widePieces 189) := wideClear_of (a := 1) (wideGood_of wide_slice189_0) (by decide +kernel)
theorem wide_cell190 : WideClear 1 190 (widePieces 190) := wideClear_of (a := 1) (wideGood_of wide_slice190_0) (by decide +kernel)
theorem wide_cell191 : WideClear 1 191 (widePieces 191) := wideClear_of (a := 1) (wideGood_of wide_slice191_0) (by decide +kernel)
theorem wide_cell192 : WideClear 1 192 (widePieces 192) := wideClear_of (a := 1) (wideGood_of wide_slice192_0) (by decide +kernel)
theorem wide_cell193 : WideClear 1 193 (widePieces 193) := wideClear_of (a := 1) (wideGood_of wide_slice193_0) (by decide +kernel)
theorem wide_cell194 : WideClear 1 194 (widePieces 194) := wideClear_of (a := 2) (wideGood_of wide_slice194_0) (by decide +kernel)
theorem wide_cell195 : WideClear 1 195 (widePieces 195) := wideClear_of (a := 1) (wideGood_of wide_slice195_0) (by decide +kernel)
theorem wide_cell196 : WideClear 1 196 (widePieces 196) := wideClear_of (a := 1) (wideGood_of wide_slice196_0) (by decide +kernel)
theorem wide_cell197 : WideClear 1 197 (widePieces 197) := wideClear_of (a := 1) (wideGood_of wide_slice197_0) (by decide +kernel)
theorem wide_cell198 : WideClear 1 198 (widePieces 198) := wideClear_of (a := 1) (wideGood_of wide_slice198_0) (by decide +kernel)
theorem wide_cell199 : WideClear 1 199 (widePieces 199) := wideClear_of (a := 1) (wideGood_of wide_slice199_0) (by decide +kernel)
theorem wide_cell200 : WideClear 1 200 (widePieces 200) := wideClear_of (a := 1) (wideGood_of wide_slice200_0) (by decide +kernel)
theorem wide_cell201 : WideClear 1 201 (widePieces 201) := wideClear_of (a := 1) (wideGood_of wide_slice201_0) (by decide +kernel)
theorem wide_cell202 : WideClear 1 202 (widePieces 202) := wideClear_of (a := 1) (wideGood_of wide_slice202_0) (by decide +kernel)
theorem wide_cell203 : WideClear 1 203 (widePieces 203) := wideClear_of (a := 1) (wideGood_of wide_slice203_0) (by decide +kernel)
theorem wide_cell204 : WideClear 1 204 (widePieces 204) := wideClear_of (a := 1) (wideGood_of wide_slice204_0) (by decide +kernel)
theorem wide_cell205 : WideClear 1 205 (widePieces 205) := wideClear_of (a := 1) (wideGood_of wide_slice205_0) (by decide +kernel)
theorem wide_cell206 : WideClear 1 206 (widePieces 206) := wideClear_of (a := 1) (wideGood_of wide_slice206_0) (by decide +kernel)
theorem wide_cell207 : WideClear 1 207 (widePieces 207) := wideClear_of (a := 1) (wideGood_of wide_slice207_0) (by decide +kernel)
theorem wide_cell208 : WideClear 1 208 (widePieces 208) := wideClear_of (a := 1) (wideGood_of wide_slice208_0) (by decide +kernel)
theorem wide_cell209 : WideClear 1 209 (widePieces 209) := wideClear_of (a := 1) (wideGood_of wide_slice209_0) (by decide +kernel)
theorem wide_cell210 : WideClear 1 210 (widePieces 210) := wideClear_of (a := 2) (wideGood_of wide_slice210_0) (by decide +kernel)
theorem wide_cell211 : WideClear 1 211 (widePieces 211) := wideClear_of (a := 1) (wideGood_of wide_slice211_0) (by decide +kernel)
theorem wide_cell212 : WideClear 1 212 (widePieces 212) := wideClear_of (a := 1) (wideGood_of wide_slice212_0) (by decide +kernel)
theorem wide_cell213 : WideClear 1 213 (widePieces 213) := wideClear_of (a := 1) (wideGood_of wide_slice213_0) (by decide +kernel)
theorem wide_cell214 : WideClear 1 214 (widePieces 214) := wideClear_of (a := 1) (wideGood_of wide_slice214_0) (by decide +kernel)
theorem wide_cell215 : WideClear 1 215 (widePieces 215) := wideClear_of (a := 1) (wideGood_of wide_slice215_0) (by decide +kernel)
theorem wide_cell216 : WideClear 1 216 (widePieces 216) := wideClear_of (a := 1) (wideGood_of wide_slice216_0) (by decide +kernel)
theorem wide_cell217 : WideClear 1 217 (widePieces 217) := wideClear_of (a := 1) (wideGood_of wide_slice217_0) (by decide +kernel)
theorem wide_cell218 : WideClear 1 218 (widePieces 218) := wideClear_of (a := 1) (wideGood_of wide_slice218_0) (by decide +kernel)
theorem wide_cell219 : WideClear 1 219 (widePieces 219) := wideClear_of (a := 1) (wideGood_of wide_slice219_0) (by decide +kernel)
theorem wide_cell220 : WideClear 1 220 (widePieces 220) := wideClear_of (a := 1) (wideGood_of wide_slice220_0) (by decide +kernel)
theorem wide_cell221 : WideClear 1 221 (widePieces 221) := wideClear_of (a := 1) (wideGood_of wide_slice221_0) (by decide +kernel)
theorem wide_cell222 : WideClear 1 222 (widePieces 222) := wideClear_of (a := 1) (wideGood_of wide_slice222_0) (by decide +kernel)
theorem wide_cell223 : WideClear 1 223 (widePieces 223) := wideClear_of (a := 1) (wideGood_of wide_slice223_0) (by decide +kernel)
theorem wide_cell224 : WideClear 1 224 (widePieces 224) := wideClear_of (a := 1) (wideGood_of wide_slice224_0) (by decide +kernel)
theorem wide_cell225 : WideClear 1 225 (widePieces 225) := wideClear_of (a := 1) (wideGood_of wide_slice225_0) (by decide +kernel)
theorem wide_cell226 : WideClear 1 226 (widePieces 226) := wideClear_of (a := 2) (wideGood_of wide_slice226_0) (by decide +kernel)
theorem wide_cell227 : WideClear 1 227 (widePieces 227) := wideClear_of (a := 1) (wideGood_of wide_slice227_0) (by decide +kernel)
theorem wide_cell228 : WideClear 1 228 (widePieces 228) := wideClear_of (a := 1) (wideGood_of wide_slice228_0) (by decide +kernel)
theorem wide_cell229 : WideClear 1 229 (widePieces 229) := wideClear_of (a := 1) (wideGood_of wide_slice229_0) (by decide +kernel)
theorem wide_cell230 : WideClear 1 230 (widePieces 230) := wideClear_of (a := 1) (wideGood_of wide_slice230_0) (by decide +kernel)
theorem wide_cell231 : WideClear 1 231 (widePieces 231) := wideClear_of (a := 1) (wideGood_of wide_slice231_0) (by decide +kernel)
theorem wide_cell232 : WideClear 1 232 (widePieces 232) := wideClear_of (a := 1) (wideGood_of wide_slice232_0) (by decide +kernel)
theorem wide_cell233 : WideClear 1 233 (widePieces 233) := wideClear_of (a := 1) (wideGood_of wide_slice233_0) (by decide +kernel)
theorem wide_cell234 : WideClear 1 234 (widePieces 234) := wideClear_of (a := 1) (wideGood_of wide_slice234_0) (by decide +kernel)
theorem wide_cell235 : WideClear 1 235 (widePieces 235) := wideClear_of (a := 1) (wideGood_of wide_slice235_0) (by decide +kernel)
theorem wide_cell236 : WideClear 1 236 (widePieces 236) := wideClear_of (a := 1) (wideGood_of wide_slice236_0) (by decide +kernel)
theorem wide_cell237 : WideClear 1 237 (widePieces 237) := wideClear_of (a := 1) (wideGood_of wide_slice237_0) (by decide +kernel)
theorem wide_cell238 : WideClear 1 238 (widePieces 238) := wideClear_of (a := 1) (wideGood_of wide_slice238_0) (by decide +kernel)
theorem wide_cell239 : WideClear 1 239 (widePieces 239) := wideClear_of (a := 1) (wideGood_of wide_slice239_0) (by decide +kernel)
theorem wide_cell240 : WideClear 1 240 (widePieces 240) := wideClear_of (a := 1) (wideGood_of wide_slice240_0) (by decide +kernel)
theorem wide_cell241 : WideClear 1 241 (widePieces 241) := wideClear_of (a := 1) (wideGood_of wide_slice241_0) (by decide +kernel)
theorem wide_cell242 : WideClear 1 242 (widePieces 242) := wideClear_of (a := 2) (wideGood_of wide_slice242_0) (by decide +kernel)
theorem wide_cell243 : WideClear 1 243 (widePieces 243) := wideClear_of (a := 1) (wideGood_of wide_slice243_0) (by decide +kernel)
theorem wide_cell244 : WideClear 1 244 (widePieces 244) := wideClear_of (a := 1) (wideGood_of wide_slice244_0) (by decide +kernel)
theorem wide_cell245 : WideClear 1 245 (widePieces 245) := wideClear_of (a := 1) (wideGood_of wide_slice245_0) (by decide +kernel)
theorem wide_cell246 : WideClear 1 246 (widePieces 246) := wideClear_of (a := 1) (wideGood_of wide_slice246_0) (by decide +kernel)
theorem wide_cell247 : WideClear 1 247 (widePieces 247) := wideClear_of (a := 1) (wideGood_of wide_slice247_0) (by decide +kernel)
theorem wide_cell248 : WideClear 1 248 (widePieces 248) := wideClear_of (a := 1) (wideGood_of wide_slice248_0) (by decide +kernel)
theorem wide_cell249 : WideClear 1 249 (widePieces 249) := wideClear_of (a := 1) (wideGood_of wide_slice249_0) (by decide +kernel)
theorem wide_cell250 : WideClear 1 250 (widePieces 250) := wideClear_of (a := 1) (wideGood_of wide_slice250_0) (by decide +kernel)
theorem wide_cell251 : WideClear 1 251 (widePieces 251) := wideClear_of (a := 1) (wideGood_of wide_slice251_0) (by decide +kernel)
theorem wide_cell252 : WideClear 1 252 (widePieces 252) := wideClear_of (a := 1) (wideGood_of wide_slice252_0) (by decide +kernel)
theorem wide_cell253 : WideClear 1 253 (widePieces 253) := wideClear_of (a := 1) (wideGood_of wide_slice253_0) (by decide +kernel)
theorem wide_cell254 : WideClear 1 254 (widePieces 254) := wideClear_of (a := 1) (wideGood_of wide_slice254_0) (by decide +kernel)
theorem wide_cell255 : WideClear 1 255 (widePieces 255) := wideClear_of (a := 1) (wideGood_of wide_slice255_0) (by decide +kernel)
theorem wide_cell256 : WideClear 1 256 (widePieces 256) := wideClear_of (a := 1) (wideGood_of wide_slice256_0) (by decide +kernel)
theorem wide_cell257 : WideClear 1 257 (widePieces 257) := wideClear_of (a := 1) (wideGood_of wide_slice257_0) (by decide +kernel)
theorem wide_cell258 : WideClear 1 258 (widePieces 258) := wideClear_of (a := 2) (wideGood_of wide_slice258_0) (by decide +kernel)
theorem wide_cell259 : WideClear 1 259 (widePieces 259) := wideClear_of (a := 1) (wideGood_of wide_slice259_0) (by decide +kernel)
theorem wide_cell260 : WideClear 1 260 (widePieces 260) := wideClear_of (a := 1) (wideGood_of wide_slice260_0) (by decide +kernel)
theorem wide_cell261 : WideClear 1 261 (widePieces 261) := wideClear_of (a := 1) (wideGood_of wide_slice261_0) (by decide +kernel)
theorem wide_cell262 : WideClear 1 262 (widePieces 262) := wideClear_of (a := 1) (wideGood_of wide_slice262_0) (by decide +kernel)
theorem wide_cell263 : WideClear 1 263 (widePieces 263) := wideClear_of (a := 1) (wideGood_of wide_slice263_0) (by decide +kernel)
theorem wide_cell264 : WideClear 1 264 (widePieces 264) := wideClear_of (a := 1) (wideGood_of wide_slice264_0) (by decide +kernel)
theorem wide_cell265 : WideClear 1 265 (widePieces 265) := wideClear_of (a := 1) (wideGood_of wide_slice265_0) (by decide +kernel)
theorem wide_cell266 : WideClear 1 266 (widePieces 266) := wideClear_of (a := 1) (wideGood_of wide_slice266_0) (by decide +kernel)
theorem wide_cell267 : WideClear 1 267 (widePieces 267) := wideClear_of (a := 1) (wideGood_of wide_slice267_0) (by decide +kernel)
theorem wide_cell268 : WideClear 1 268 (widePieces 268) := wideClear_of (a := 1) (wideGood_of wide_slice268_0) (by decide +kernel)
theorem wide_cell269 : WideClear 1 269 (widePieces 269) := wideClear_of (a := 1) (wideGood_of wide_slice269_0) (by decide +kernel)
theorem wide_cell270 : WideClear 1 270 (widePieces 270) := wideClear_of (a := 1) (wideGood_of wide_slice270_0) (by decide +kernel)
theorem wide_cell271 : WideClear 1 271 (widePieces 271) := wideClear_of (a := 1) (wideGood_of wide_slice271_0) (by decide +kernel)
theorem wide_cell272 : WideClear 1 272 (widePieces 272) := wideClear_of (a := 1) (wideGood_of wide_slice272_0) (by decide +kernel)
theorem wide_cell273 : WideClear 1 273 (widePieces 273) := wideClear_of (a := 1) (wideGood_of wide_slice273_0) (by decide +kernel)
theorem wide_cell274 : WideClear 1 274 (widePieces 274) := wideClear_of (a := 2) (wideGood_of wide_slice274_0) (by decide +kernel)
theorem wide_cell275 : WideClear 1 275 (widePieces 275) := wideClear_of (a := 1) (wideGood_of wide_slice275_0) (by decide +kernel)
theorem wide_cell276 : WideClear 1 276 (widePieces 276) := wideClear_of (a := 1) (wideGood_of wide_slice276_0) (by decide +kernel)
theorem wide_cell277 : WideClear 1 277 (widePieces 277) := wideClear_of (a := 1) (wideGood_of wide_slice277_0) (by decide +kernel)
theorem wide_cell278 : WideClear 1 278 (widePieces 278) := wideClear_of (a := 1) (wideGood_of wide_slice278_0) (by decide +kernel)
theorem wide_cell279 : WideClear 1 279 (widePieces 279) := wideClear_of (a := 1) (wideGood_of wide_slice279_0) (by decide +kernel)
theorem wide_cell280 : WideClear 1 280 (widePieces 280) := wideClear_of (a := 1) (wideGood_of wide_slice280_0) (by decide +kernel)
theorem wide_cell281 : WideClear 1 281 (widePieces 281) := wideClear_of (a := 1) (wideGood_of wide_slice281_0) (by decide +kernel)
theorem wide_cell282 : WideClear 1 282 (widePieces 282) := wideClear_of (a := 1) (wideGood_of wide_slice282_0) (by decide +kernel)
theorem wide_cell283 : WideClear 1 283 (widePieces 283) := wideClear_of (a := 1) (wideGood_of wide_slice283_0) (by decide +kernel)
theorem wide_cell284 : WideClear 1 284 (widePieces 284) := wideClear_of (a := 1) (wideGood_of wide_slice284_0) (by decide +kernel)
theorem wide_cell285 : WideClear 1 285 (widePieces 285) := wideClear_of (a := 1) (wideGood_of wide_slice285_0) (by decide +kernel)
theorem wide_cell286 : WideClear 1 286 (widePieces 286) := wideClear_of (a := 1) (wideGood_of wide_slice286_0) (by decide +kernel)
theorem wide_cell287 : WideClear 1 287 (widePieces 287) := wideClear_of (a := 1) (wideGood_of wide_slice287_0) (by decide +kernel)
theorem wide_cell288 : WideClear 1 288 (widePieces 288) := wideClear_of (a := 1) (wideGood_of wide_slice288_0) (by decide +kernel)
theorem wide_cell289 : WideClear 1 289 (widePieces 289) := wideClear_of (a := 1) (wideGood_of wide_slice289_0) (by decide +kernel)
theorem wide_cell290 : WideClear 1 290 (widePieces 290) := wideClear_of (a := 2) (wideGood_of wide_slice290_0) (by decide +kernel)
theorem wide_cell291 : WideClear 1 291 (widePieces 291) := wideClear_of (a := 1) (wideGood_of wide_slice291_0) (by decide +kernel)
theorem wide_cell292 : WideClear 1 292 (widePieces 292) := wideClear_of (a := 1) (wideGood_of wide_slice292_0) (by decide +kernel)
theorem wide_cell293 : WideClear 1 293 (widePieces 293) := wideClear_of (a := 1) (wideGood_of wide_slice293_0) (by decide +kernel)
theorem wide_cell294 : WideClear 1 294 (widePieces 294) := wideClear_of (a := 1) (wideGood_of wide_slice294_0) (by decide +kernel)
theorem wide_cell295 : WideClear 1 295 (widePieces 295) := wideClear_of (a := 1) (wideGood_of wide_slice295_0) (by decide +kernel)
theorem wide_cell296 : WideClear 1 296 (widePieces 296) := wideClear_of (a := 1) (wideGood_of wide_slice296_0) (by decide +kernel)
theorem wide_cell297 : WideClear 1 297 (widePieces 297) := wideClear_of (a := 1) (wideGood_of wide_slice297_0) (by decide +kernel)
theorem wide_cell298 : WideClear 1 298 (widePieces 298) := wideClear_of (a := 1) (wideGood_of wide_slice298_0) (by decide +kernel)
theorem wide_cell299 : WideClear 1 299 (widePieces 299) := wideClear_of (a := 1) (wideGood_of wide_slice299_0) (by decide +kernel)
theorem wide_cell300 : WideClear 1 300 (widePieces 300) := wideClear_of (a := 1) (wideGood_of wide_slice300_0) (by decide +kernel)
theorem wide_cell301 : WideClear 1 301 (widePieces 301) := wideClear_of (a := 1) (wideGood_of wide_slice301_0) (by decide +kernel)
theorem wide_cell302 : WideClear 1 302 (widePieces 302) := wideClear_of (a := 1) (wideGood_of wide_slice302_0) (by decide +kernel)
theorem wide_cell303 : WideClear 1 303 (widePieces 303) := wideClear_of (a := 1) (wideGood_of wide_slice303_0) (by decide +kernel)
theorem wide_cell304 : WideClear 1 304 (widePieces 304) := wideClear_of (a := 1) (wideGood_of wide_slice304_0) (by decide +kernel)
theorem wide_cell305 : WideClear 1 305 (widePieces 305) := wideClear_of (a := 1) (wideGood_of wide_slice305_0) (by decide +kernel)
theorem wide_cell306 : WideClear 1 306 (widePieces 306) := wideClear_of (a := 2) (wideGood_of wide_slice306_0) (by decide +kernel)
theorem wide_cell307 : WideClear 1 307 (widePieces 307) := wideClear_of (a := 1) (wideGood_of wide_slice307_0) (by decide +kernel)
theorem wide_cell308 : WideClear 1 308 (widePieces 308) := wideClear_of (a := 1) (wideGood_of wide_slice308_0) (by decide +kernel)
theorem wide_cell309 : WideClear 1 309 (widePieces 309) := wideClear_of (a := 1) (wideGood_of wide_slice309_0) (by decide +kernel)
theorem wide_cell310 : WideClear 1 310 (widePieces 310) := wideClear_of (a := 1) (wideGood_of wide_slice310_0) (by decide +kernel)
theorem wide_cell311 : WideClear 1 311 (widePieces 311) := wideClear_of (a := 1) (wideGood_of wide_slice311_0) (by decide +kernel)
theorem wide_cell312 : WideClear 1 312 (widePieces 312) := wideClear_of (a := 1) (wideGood_of wide_slice312_0) (by decide +kernel)
theorem wide_cell313 : WideClear 1 313 (widePieces 313) := wideClear_of (a := 1) (wideGood_of wide_slice313_0) (by decide +kernel)
theorem wide_cell314 : WideClear 1 314 (widePieces 314) := wideClear_of (a := 1) (wideGood_of wide_slice314_0) (by decide +kernel)
theorem wide_cell315 : WideClear 1 315 (widePieces 315) := wideClear_of (a := 1) (wideGood_of wide_slice315_0) (by decide +kernel)
theorem wide_cell316 : WideClear 1 316 (widePieces 316) := wideClear_of (a := 1) (wideGood_of wide_slice316_0) (by decide +kernel)
theorem wide_cell317 : WideClear 1 317 (widePieces 317) := wideClear_of (a := 1) (wideGood_of wide_slice317_0) (by decide +kernel)
theorem wide_cell318 : WideClear 1 318 (widePieces 318) := wideClear_of (a := 1) (wideGood_of wide_slice318_0) (by decide +kernel)
theorem wide_cell319 : WideClear 1 319 (widePieces 319) := wideClear_of (a := 1) (wideGood_of wide_slice319_0) (by decide +kernel)
theorem wide_cell320 : WideClear 1 320 (widePieces 320) := wideClear_of (a := 1) (wideGood_of wide_slice320_0) (by decide +kernel)
theorem wide_cell321 : WideClear 1 321 (widePieces 321) := wideClear_of (a := 1) (wideGood_of wide_slice321_0) (by decide +kernel)
theorem wide_cell322 : WideClear 1 322 (widePieces 322) := wideClear_of (a := 2) (wideGood_of wide_slice322_0) (by decide +kernel)
theorem wide_cell323 : WideClear 1 323 (widePieces 323) := wideClear_of (a := 1) (wideGood_of wide_slice323_0) (by decide +kernel)
theorem wide_cell324 : WideClear 1 324 (widePieces 324) := wideClear_of (a := 1) (wideGood_of wide_slice324_0) (by decide +kernel)
theorem wide_cell325 : WideClear 1 325 (widePieces 325) := wideClear_of (a := 1) (wideGood_of wide_slice325_0) (by decide +kernel)
theorem wide_cell326 : WideClear 1 326 (widePieces 326) := wideClear_of (a := 1) (wideGood_of wide_slice326_0) (by decide +kernel)
theorem wide_cell327 : WideClear 1 327 (widePieces 327) := wideClear_of (a := 1) (wideGood_of wide_slice327_0) (by decide +kernel)
theorem wide_cell328 : WideClear 1 328 (widePieces 328) := wideClear_of (a := 1) (wideGood_of wide_slice328_0) (by decide +kernel)
theorem wide_cell329 : WideClear 1 329 (widePieces 329) := wideClear_of (a := 1) (wideGood_of wide_slice329_0) (by decide +kernel)
theorem wide_cell330 : WideClear 1 330 (widePieces 330) := wideClear_of (a := 1) (wideGood_of wide_slice330_0) (by decide +kernel)
theorem wide_cell331 : WideClear 1 331 (widePieces 331) := wideClear_of (a := 1) (wideGood_of wide_slice331_0) (by decide +kernel)
theorem wide_cell332 : WideClear 1 332 (widePieces 332) := wideClear_of (a := 1) (wideGood_of wide_slice332_0) (by decide +kernel)
theorem wide_cell333 : WideClear 1 333 (widePieces 333) := wideClear_of (a := 1) (wideGood_of wide_slice333_0) (by decide +kernel)
theorem wide_cell334 : WideClear 1 334 (widePieces 334) := wideClear_of (a := 1) (wideGood_of wide_slice334_0) (by decide +kernel)
theorem wide_cell335 : WideClear 1 335 (widePieces 335) := wideClear_of (a := 1) (wideGood_of wide_slice335_0) (by decide +kernel)
theorem wide_cell336 : WideClear 1 336 (widePieces 336) := wideClear_of (a := 1) (wideGood_of wide_slice336_0) (by decide +kernel)
theorem wide_cell337 : WideClear 1 337 (widePieces 337) := wideClear_of (a := 1) (wideGood_of wide_slice337_0) (by decide +kernel)
theorem wide_cell338 : WideClear 1 338 (widePieces 338) := wideClear_of (a := 2) (wideGood_of wide_slice338_0) (by decide +kernel)
theorem wide_cell339 : WideClear 1 339 (widePieces 339) := wideClear_of (a := 1) (wideGood_of wide_slice339_0) (by decide +kernel)
theorem wide_cell340 : WideClear 1 340 (widePieces 340) := wideClear_of (a := 1) (wideGood_of wide_slice340_0) (by decide +kernel)
theorem wide_cell341 : WideClear 1 341 (widePieces 341) := wideClear_of (a := 1) (wideGood_of wide_slice341_0) (by decide +kernel)
theorem wide_cell342 : WideClear 1 342 (widePieces 342) := wideClear_of (a := 1) (wideGood_of wide_slice342_0) (by decide +kernel)
theorem wide_cell343 : WideClear 1 343 (widePieces 343) := wideClear_of (a := 1) (wideGood_of wide_slice343_0) (by decide +kernel)
theorem wide_cell344 : WideClear 1 344 (widePieces 344) := wideClear_of (a := 1) (wideGood_of wide_slice344_0) (by decide +kernel)
theorem wide_cell345 : WideClear 1 345 (widePieces 345) := wideClear_of (a := 1) (wideGood_of wide_slice345_0) (by decide +kernel)
theorem wide_cell346 : WideClear 1 346 (widePieces 346) := wideClear_of (a := 1) (wideGood_of wide_slice346_0) (by decide +kernel)
theorem wide_cell347 : WideClear 1 347 (widePieces 347) := wideClear_of (a := 1) (wideGood_of wide_slice347_0) (by decide +kernel)
theorem wide_cell348 : WideClear 1 348 (widePieces 348) := wideClear_of (a := 1) (wideGood_of wide_slice348_0) (by decide +kernel)
theorem wide_cell349 : WideClear 1 349 (widePieces 349) := wideClear_of (a := 1) (wideGood_of wide_slice349_0) (by decide +kernel)
theorem wide_cell350 : WideClear 1 350 (widePieces 350) := wideClear_of (a := 1) (wideGood_of wide_slice350_0) (by decide +kernel)
theorem wide_cell351 : WideClear 1 351 (widePieces 351) := wideClear_of (a := 1) (wideGood_of wide_slice351_0) (by decide +kernel)
theorem wide_cell352 : WideClear 1 352 (widePieces 352) := wideClear_of (a := 1) (wideGood_of wide_slice352_0) (by decide +kernel)
theorem wide_cell353 : WideClear 1 353 (widePieces 353) := wideClear_of (a := 1) (wideGood_of wide_slice353_0) (by decide +kernel)
theorem wide_cell354 : WideClear 1 354 (widePieces 354) := wideClear_of (a := 2) (wideGood_of wide_slice354_0) (by decide +kernel)
theorem wide_cell355 : WideClear 1 355 (widePieces 355) := wideClear_of (a := 1) (wideGood_of wide_slice355_0) (by decide +kernel)
theorem wide_cell356 : WideClear 1 356 (widePieces 356) := wideClear_of (a := 1) (wideGood_of wide_slice356_0) (by decide +kernel)
theorem wide_cell357 : WideClear 1 357 (widePieces 357) := wideClear_of (a := 1) (wideGood_of wide_slice357_0) (by decide +kernel)
theorem wide_cell358 : WideClear 1 358 (widePieces 358) := wideClear_of (a := 1) (wideGood_of wide_slice358_0) (by decide +kernel)
theorem wide_cell359 : WideClear 1 359 (widePieces 359) := wideClear_of (a := 1) (wideGood_of wide_slice359_0) (by decide +kernel)
theorem wide_cell360 : WideClear 1 360 (widePieces 360) := wideClear_of (a := 1) (wideGood_of wide_slice360_0) (by decide +kernel)
theorem wide_cell361 : WideClear 1 361 (widePieces 361) := wideClear_of (a := 1) (wideGood_of wide_slice361_0) (by decide +kernel)
theorem wide_cell362 : WideClear 1 362 (widePieces 362) := wideClear_of (a := 1) (wideGood_of wide_slice362_0) (by decide +kernel)
theorem wide_cell363 : WideClear 1 363 (widePieces 363) := wideClear_of (a := 1) (wideGood_of wide_slice363_0) (by decide +kernel)
theorem wide_cell364 : WideClear 1 364 (widePieces 364) := wideClear_of (a := 1) (wideGood_of wide_slice364_0) (by decide +kernel)
theorem wide_cell365 : WideClear 1 365 (widePieces 365) := wideClear_of (a := 1) (wideGood_of wide_slice365_0) (by decide +kernel)
theorem wide_cell366 : WideClear 1 366 (widePieces 366) := wideClear_of (a := 1) (wideGood_of wide_slice366_0) (by decide +kernel)
theorem wide_cell367 : WideClear 1 367 (widePieces 367) := wideClear_of (a := 1) (wideGood_of wide_slice367_0) (by decide +kernel)
theorem wide_cell368 : WideClear 1 368 (widePieces 368) := wideClear_of (a := 1) (wideGood_of wide_slice368_0) (by decide +kernel)
theorem wide_cell369 : WideClear 1 369 (widePieces 369) := wideClear_of (a := 1) (wideGood_of wide_slice369_0) (by decide +kernel)
theorem wide_cell370 : WideClear 1 370 (widePieces 370) := wideClear_of (a := 2) (wideGood_of wide_slice370_0) (by decide +kernel)
theorem wide_cell371 : WideClear 1 371 (widePieces 371) := wideClear_of (a := 1) (wideGood_of wide_slice371_0) (by decide +kernel)
theorem wide_cell372 : WideClear 1 372 (widePieces 372) := wideClear_of (a := 1) (wideGood_of wide_slice372_0) (by decide +kernel)
theorem wide_cell373 : WideClear 1 373 (widePieces 373) := wideClear_of (a := 1) (wideGood_of wide_slice373_0) (by decide +kernel)
theorem wide_cell374 : WideClear 1 374 (widePieces 374) := wideClear_of (a := 1) (wideGood_of wide_slice374_0) (by decide +kernel)
theorem wide_cell375 : WideClear 1 375 (widePieces 375) := wideClear_of (a := 1) (wideGood_of wide_slice375_0) (by decide +kernel)
theorem wide_cell376 : WideClear 1 376 (widePieces 376) := wideClear_of (a := 1) (wideGood_of wide_slice376_0) (by decide +kernel)
theorem wide_cell377 : WideClear 1 377 (widePieces 377) := wideClear_of (a := 1) (wideGood_of wide_slice377_0) (by decide +kernel)
theorem wide_cell378 : WideClear 1 378 (widePieces 378) := wideClear_of (a := 1) (wideGood_of wide_slice378_0) (by decide +kernel)
theorem wide_cell379 : WideClear 1 379 (widePieces 379) := wideClear_of (a := 1) (wideGood_of wide_slice379_0) (by decide +kernel)
theorem wide_cell380 : WideClear 1 380 (widePieces 380) := wideClear_of (a := 1) (wideGood_of wide_slice380_0) (by decide +kernel)
theorem wide_cell381 : WideClear 1 381 (widePieces 381) := wideClear_of (a := 1) (wideGood_of wide_slice381_0) (by decide +kernel)
theorem wide_cell382 : WideClear 1 382 (widePieces 382) := wideClear_of (a := 1) (wideGood_of wide_slice382_0) (by decide +kernel)
theorem wide_cell383 : WideClear 1 383 (widePieces 383) := wideClear_of (a := 1) (wideGood_of wide_slice383_0) (by decide +kernel)
theorem wide_cell384 : WideClear 1 384 (widePieces 384) := wideClear_of (a := 1) (wideGood_of wide_slice384_0) (by decide +kernel)
theorem wide_cell385 : WideClear 1 385 (widePieces 385) := wideClear_of (a := 1) (wideGood_of wide_slice385_0) (by decide +kernel)
theorem wide_cell386 : WideClear 1 386 (widePieces 386) := wideClear_of (a := 2) (wideGood_of wide_slice386_0) (by decide +kernel)
theorem wide_cell387 : WideClear 1 387 (widePieces 387) := wideClear_of (a := 1) (wideGood_of wide_slice387_0) (by decide +kernel)
theorem wide_cell388 : WideClear 1 388 (widePieces 388) := wideClear_of (a := 1) (wideGood_of wide_slice388_0) (by decide +kernel)
theorem wide_cell389 : WideClear 1 389 (widePieces 389) := wideClear_of (a := 1) (wideGood_of wide_slice389_0) (by decide +kernel)
theorem wide_cell390 : WideClear 1 390 (widePieces 390) := wideClear_of (a := 1) (wideGood_of wide_slice390_0) (by decide +kernel)
theorem wide_cell391 : WideClear 1 391 (widePieces 391) := wideClear_of (a := 1) (wideGood_of wide_slice391_0) (by decide +kernel)
theorem wide_clear0 : wideClears 0 := all_eight wide_cell0 wide_cell1 wide_cell2 wide_cell3 wide_cell4 wide_cell5 wide_cell6 wide_cell7
theorem wide_run0 : wideRun 0 := all_eight wide_part0 wide_part1 wide_part2 wide_part3 wide_part4 wide_part5 wide_part6 wide_part7
theorem wide_clear1 : wideClears 1 := all_eight wide_cell8 wide_cell9 wide_cell10 wide_cell11 wide_cell12 wide_cell13 wide_cell14 wide_cell15
theorem wide_run1 : wideRun 1 := all_eight wide_part8 wide_part9 wide_part10 wide_part11 wide_part12 wide_part13 wide_part14 wide_part15
theorem wide_clear2 : wideClears 2 := all_eight wide_cell16 wide_cell17 wide_cell18 wide_cell19 wide_cell20 wide_cell21 wide_cell22 wide_cell23
theorem wide_run2 : wideRun 2 := all_eight wide_part16 wide_part17 wide_part18 wide_part19 wide_part20 wide_part21 wide_part22 wide_part23
theorem wide_clear3 : wideClears 3 := all_eight wide_cell24 wide_cell25 wide_cell26 wide_cell27 wide_cell28 wide_cell29 wide_cell30 wide_cell31
theorem wide_run3 : wideRun 3 := all_eight wide_part24 wide_part25 wide_part26 wide_part27 wide_part28 wide_part29 wide_part30 wide_part31
theorem wide_clear4 : wideClears 4 := all_eight wide_cell32 wide_cell33 wide_cell34 wide_cell35 wide_cell36 wide_cell37 wide_cell38 wide_cell39
theorem wide_run4 : wideRun 4 := all_eight wide_part32 wide_part33 wide_part34 wide_part35 wide_part36 wide_part37 wide_part38 wide_part39
theorem wide_clear5 : wideClears 5 := all_eight wide_cell40 wide_cell41 wide_cell42 wide_cell43 wide_cell44 wide_cell45 wide_cell46 wide_cell47
theorem wide_run5 : wideRun 5 := all_eight wide_part40 wide_part41 wide_part42 wide_part43 wide_part44 wide_part45 wide_part46 wide_part47
theorem wide_clear6 : wideClears 6 := all_eight wide_cell48 wide_cell49 wide_cell50 wide_cell51 wide_cell52 wide_cell53 wide_cell54 wide_cell55
theorem wide_run6 : wideRun 6 := all_eight wide_part48 wide_part49 wide_part50 wide_part51 wide_part52 wide_part53 wide_part54 wide_part55
theorem wide_clear7 : wideClears 7 := all_eight wide_cell56 wide_cell57 wide_cell58 wide_cell59 wide_cell60 wide_cell61 wide_cell62 wide_cell63
theorem wide_run7 : wideRun 7 := all_eight wide_part56 wide_part57 wide_part58 wide_part59 wide_part60 wide_part61 wide_part62 wide_part63
theorem wide_clear8 : wideClears 8 := all_eight wide_cell64 wide_cell65 wide_cell66 wide_cell67 wide_cell68 wide_cell69 wide_cell70 wide_cell71
theorem wide_run8 : wideRun 8 := all_eight wide_part64 wide_part65 wide_part66 wide_part67 wide_part68 wide_part69 wide_part70 wide_part71
theorem wide_clear9 : wideClears 9 := all_eight wide_cell72 wide_cell73 wide_cell74 wide_cell75 wide_cell76 wide_cell77 wide_cell78 wide_cell79
theorem wide_run9 : wideRun 9 := all_eight wide_part72 wide_part73 wide_part74 wide_part75 wide_part76 wide_part77 wide_part78 wide_part79
theorem wide_clear10 : wideClears 10 := all_eight wide_cell80 wide_cell81 wide_cell82 wide_cell83 wide_cell84 wide_cell85 wide_cell86 wide_cell87
theorem wide_run10 : wideRun 10 := all_eight wide_part80 wide_part81 wide_part82 wide_part83 wide_part84 wide_part85 wide_part86 wide_part87
theorem wide_clear11 : wideClears 11 := all_eight wide_cell88 wide_cell89 wide_cell90 wide_cell91 wide_cell92 wide_cell93 wide_cell94 wide_cell95
theorem wide_run11 : wideRun 11 := all_eight wide_part88 wide_part89 wide_part90 wide_part91 wide_part92 wide_part93 wide_part94 wide_part95
theorem wide_clear12 : wideClears 12 := all_eight wide_cell96 wide_cell97 wide_cell98 wide_cell99 wide_cell100 wide_cell101 wide_cell102 wide_cell103
theorem wide_run12 : wideRun 12 := all_eight wide_part96 wide_part97 wide_part98 wide_part99 wide_part100 wide_part101 wide_part102 wide_part103
theorem wide_clear13 : wideClears 13 := all_eight wide_cell104 wide_cell105 wide_cell106 wide_cell107 wide_cell108 wide_cell109 wide_cell110 wide_cell111
theorem wide_run13 : wideRun 13 := all_eight wide_part104 wide_part105 wide_part106 wide_part107 wide_part108 wide_part109 wide_part110 wide_part111
theorem wide_clear14 : wideClears 14 := all_eight wide_cell112 wide_cell113 wide_cell114 wide_cell115 wide_cell116 wide_cell117 wide_cell118 wide_cell119
theorem wide_run14 : wideRun 14 := all_eight wide_part112 wide_part113 wide_part114 wide_part115 wide_part116 wide_part117 wide_part118 wide_part119
theorem wide_clear15 : wideClears 15 := all_eight wide_cell120 wide_cell121 wide_cell122 wide_cell123 wide_cell124 wide_cell125 wide_cell126 wide_cell127
theorem wide_run15 : wideRun 15 := all_eight wide_part120 wide_part121 wide_part122 wide_part123 wide_part124 wide_part125 wide_part126 wide_part127
theorem wide_clear16 : wideClears 16 := all_eight wide_cell128 wide_cell129 wide_cell130 wide_cell131 wide_cell132 wide_cell133 wide_cell134 wide_cell135
theorem wide_run16 : wideRun 16 := all_eight wide_part128 wide_part129 wide_part130 wide_part131 wide_part132 wide_part133 wide_part134 wide_part135
theorem wide_clear17 : wideClears 17 := all_eight wide_cell136 wide_cell137 wide_cell138 wide_cell139 wide_cell140 wide_cell141 wide_cell142 wide_cell143
theorem wide_run17 : wideRun 17 := all_eight wide_part136 wide_part137 wide_part138 wide_part139 wide_part140 wide_part141 wide_part142 wide_part143
theorem wide_clear18 : wideClears 18 := all_eight wide_cell144 wide_cell145 wide_cell146 wide_cell147 wide_cell148 wide_cell149 wide_cell150 wide_cell151
theorem wide_run18 : wideRun 18 := all_eight wide_part144 wide_part145 wide_part146 wide_part147 wide_part148 wide_part149 wide_part150 wide_part151
theorem wide_clear19 : wideClears 19 := all_eight wide_cell152 wide_cell153 wide_cell154 wide_cell155 wide_cell156 wide_cell157 wide_cell158 wide_cell159
theorem wide_run19 : wideRun 19 := all_eight wide_part152 wide_part153 wide_part154 wide_part155 wide_part156 wide_part157 wide_part158 wide_part159
theorem wide_clear20 : wideClears 20 := all_eight wide_cell160 wide_cell161 wide_cell162 wide_cell163 wide_cell164 wide_cell165 wide_cell166 wide_cell167
theorem wide_run20 : wideRun 20 := all_eight wide_part160 wide_part161 wide_part162 wide_part163 wide_part164 wide_part165 wide_part166 wide_part167
theorem wide_clear21 : wideClears 21 := all_eight wide_cell168 wide_cell169 wide_cell170 wide_cell171 wide_cell172 wide_cell173 wide_cell174 wide_cell175
theorem wide_run21 : wideRun 21 := all_eight wide_part168 wide_part169 wide_part170 wide_part171 wide_part172 wide_part173 wide_part174 wide_part175
theorem wide_clear22 : wideClears 22 := all_eight wide_cell176 wide_cell177 wide_cell178 wide_cell179 wide_cell180 wide_cell181 wide_cell182 wide_cell183
theorem wide_run22 : wideRun 22 := all_eight wide_part176 wide_part177 wide_part178 wide_part179 wide_part180 wide_part181 wide_part182 wide_part183
theorem wide_clear23 : wideClears 23 := all_eight wide_cell184 wide_cell185 wide_cell186 wide_cell187 wide_cell188 wide_cell189 wide_cell190 wide_cell191
theorem wide_run23 : wideRun 23 := all_eight wide_part184 wide_part185 wide_part186 wide_part187 wide_part188 wide_part189 wide_part190 wide_part191
theorem wide_clear24 : wideClears 24 := all_eight wide_cell192 wide_cell193 wide_cell194 wide_cell195 wide_cell196 wide_cell197 wide_cell198 wide_cell199
theorem wide_run24 : wideRun 24 := all_eight wide_part192 wide_part193 wide_part194 wide_part195 wide_part196 wide_part197 wide_part198 wide_part199
theorem wide_clear25 : wideClears 25 := all_eight wide_cell200 wide_cell201 wide_cell202 wide_cell203 wide_cell204 wide_cell205 wide_cell206 wide_cell207
theorem wide_run25 : wideRun 25 := all_eight wide_part200 wide_part201 wide_part202 wide_part203 wide_part204 wide_part205 wide_part206 wide_part207
theorem wide_clear26 : wideClears 26 := all_eight wide_cell208 wide_cell209 wide_cell210 wide_cell211 wide_cell212 wide_cell213 wide_cell214 wide_cell215
theorem wide_run26 : wideRun 26 := all_eight wide_part208 wide_part209 wide_part210 wide_part211 wide_part212 wide_part213 wide_part214 wide_part215
theorem wide_clear27 : wideClears 27 := all_eight wide_cell216 wide_cell217 wide_cell218 wide_cell219 wide_cell220 wide_cell221 wide_cell222 wide_cell223
theorem wide_run27 : wideRun 27 := all_eight wide_part216 wide_part217 wide_part218 wide_part219 wide_part220 wide_part221 wide_part222 wide_part223
theorem wide_clear28 : wideClears 28 := all_eight wide_cell224 wide_cell225 wide_cell226 wide_cell227 wide_cell228 wide_cell229 wide_cell230 wide_cell231
theorem wide_run28 : wideRun 28 := all_eight wide_part224 wide_part225 wide_part226 wide_part227 wide_part228 wide_part229 wide_part230 wide_part231
theorem wide_clear29 : wideClears 29 := all_eight wide_cell232 wide_cell233 wide_cell234 wide_cell235 wide_cell236 wide_cell237 wide_cell238 wide_cell239
theorem wide_run29 : wideRun 29 := all_eight wide_part232 wide_part233 wide_part234 wide_part235 wide_part236 wide_part237 wide_part238 wide_part239
theorem wide_clear30 : wideClears 30 := all_eight wide_cell240 wide_cell241 wide_cell242 wide_cell243 wide_cell244 wide_cell245 wide_cell246 wide_cell247
theorem wide_run30 : wideRun 30 := all_eight wide_part240 wide_part241 wide_part242 wide_part243 wide_part244 wide_part245 wide_part246 wide_part247
theorem wide_clear31 : wideClears 31 := all_eight wide_cell248 wide_cell249 wide_cell250 wide_cell251 wide_cell252 wide_cell253 wide_cell254 wide_cell255
theorem wide_run31 : wideRun 31 := all_eight wide_part248 wide_part249 wide_part250 wide_part251 wide_part252 wide_part253 wide_part254 wide_part255
theorem wide_clear32 : wideClears 32 := all_eight wide_cell256 wide_cell257 wide_cell258 wide_cell259 wide_cell260 wide_cell261 wide_cell262 wide_cell263
theorem wide_run32 : wideRun 32 := all_eight wide_part256 wide_part257 wide_part258 wide_part259 wide_part260 wide_part261 wide_part262 wide_part263
theorem wide_clear33 : wideClears 33 := all_eight wide_cell264 wide_cell265 wide_cell266 wide_cell267 wide_cell268 wide_cell269 wide_cell270 wide_cell271
theorem wide_run33 : wideRun 33 := all_eight wide_part264 wide_part265 wide_part266 wide_part267 wide_part268 wide_part269 wide_part270 wide_part271
theorem wide_clear34 : wideClears 34 := all_eight wide_cell272 wide_cell273 wide_cell274 wide_cell275 wide_cell276 wide_cell277 wide_cell278 wide_cell279
theorem wide_run34 : wideRun 34 := all_eight wide_part272 wide_part273 wide_part274 wide_part275 wide_part276 wide_part277 wide_part278 wide_part279
theorem wide_clear35 : wideClears 35 := all_eight wide_cell280 wide_cell281 wide_cell282 wide_cell283 wide_cell284 wide_cell285 wide_cell286 wide_cell287
theorem wide_run35 : wideRun 35 := all_eight wide_part280 wide_part281 wide_part282 wide_part283 wide_part284 wide_part285 wide_part286 wide_part287
theorem wide_clear36 : wideClears 36 := all_eight wide_cell288 wide_cell289 wide_cell290 wide_cell291 wide_cell292 wide_cell293 wide_cell294 wide_cell295
theorem wide_run36 : wideRun 36 := all_eight wide_part288 wide_part289 wide_part290 wide_part291 wide_part292 wide_part293 wide_part294 wide_part295
theorem wide_clear37 : wideClears 37 := all_eight wide_cell296 wide_cell297 wide_cell298 wide_cell299 wide_cell300 wide_cell301 wide_cell302 wide_cell303
theorem wide_run37 : wideRun 37 := all_eight wide_part296 wide_part297 wide_part298 wide_part299 wide_part300 wide_part301 wide_part302 wide_part303
theorem wide_clear38 : wideClears 38 := all_eight wide_cell304 wide_cell305 wide_cell306 wide_cell307 wide_cell308 wide_cell309 wide_cell310 wide_cell311
theorem wide_run38 : wideRun 38 := all_eight wide_part304 wide_part305 wide_part306 wide_part307 wide_part308 wide_part309 wide_part310 wide_part311
theorem wide_clear39 : wideClears 39 := all_eight wide_cell312 wide_cell313 wide_cell314 wide_cell315 wide_cell316 wide_cell317 wide_cell318 wide_cell319
theorem wide_run39 : wideRun 39 := all_eight wide_part312 wide_part313 wide_part314 wide_part315 wide_part316 wide_part317 wide_part318 wide_part319
theorem wide_clear40 : wideClears 40 := all_eight wide_cell320 wide_cell321 wide_cell322 wide_cell323 wide_cell324 wide_cell325 wide_cell326 wide_cell327
theorem wide_run40 : wideRun 40 := all_eight wide_part320 wide_part321 wide_part322 wide_part323 wide_part324 wide_part325 wide_part326 wide_part327
theorem wide_clear41 : wideClears 41 := all_eight wide_cell328 wide_cell329 wide_cell330 wide_cell331 wide_cell332 wide_cell333 wide_cell334 wide_cell335
theorem wide_run41 : wideRun 41 := all_eight wide_part328 wide_part329 wide_part330 wide_part331 wide_part332 wide_part333 wide_part334 wide_part335
theorem wide_clear42 : wideClears 42 := all_eight wide_cell336 wide_cell337 wide_cell338 wide_cell339 wide_cell340 wide_cell341 wide_cell342 wide_cell343
theorem wide_run42 : wideRun 42 := all_eight wide_part336 wide_part337 wide_part338 wide_part339 wide_part340 wide_part341 wide_part342 wide_part343
theorem wide_clear43 : wideClears 43 := all_eight wide_cell344 wide_cell345 wide_cell346 wide_cell347 wide_cell348 wide_cell349 wide_cell350 wide_cell351
theorem wide_run43 : wideRun 43 := all_eight wide_part344 wide_part345 wide_part346 wide_part347 wide_part348 wide_part349 wide_part350 wide_part351
theorem wide_clear44 : wideClears 44 := all_eight wide_cell352 wide_cell353 wide_cell354 wide_cell355 wide_cell356 wide_cell357 wide_cell358 wide_cell359
theorem wide_run44 : wideRun 44 := all_eight wide_part352 wide_part353 wide_part354 wide_part355 wide_part356 wide_part357 wide_part358 wide_part359
theorem wide_clear45 : wideClears 45 := all_eight wide_cell360 wide_cell361 wide_cell362 wide_cell363 wide_cell364 wide_cell365 wide_cell366 wide_cell367
theorem wide_run45 : wideRun 45 := all_eight wide_part360 wide_part361 wide_part362 wide_part363 wide_part364 wide_part365 wide_part366 wide_part367
theorem wide_clear46 : wideClears 46 := all_eight wide_cell368 wide_cell369 wide_cell370 wide_cell371 wide_cell372 wide_cell373 wide_cell374 wide_cell375
theorem wide_run46 : wideRun 46 := all_eight wide_part368 wide_part369 wide_part370 wide_part371 wide_part372 wide_part373 wide_part374 wide_part375
theorem wide_clear47 : wideClears 47 := all_eight wide_cell376 wide_cell377 wide_cell378 wide_cell379 wide_cell380 wide_cell381 wide_cell382 wide_cell383
theorem wide_run47 : wideRun 47 := all_eight wide_part376 wide_part377 wide_part378 wide_part379 wide_part380 wide_part381 wide_part382 wide_part383
theorem tail_run47 : tailRun 47 := all_eight tail_part376 tail_part377 tail_part378 tail_part379 tail_part380 tail_part381 tail_part382 tail_part383
theorem wide_clear48 : wideClears 48 := all_eight wide_cell384 wide_cell385 wide_cell386 wide_cell387 wide_cell388 wide_cell389 wide_cell390 wide_cell391
theorem wide_run48 : wideRun 48 := all_eight wide_part384 wide_part385 wide_part386 wide_part387 wide_part388 wide_part389 wide_part390 wide_part391
theorem tail_run48 : tailRun 48 := all_eight tail_part384 tail_part385 tail_part386 tail_part387 tail_part388 tail_part389 tail_part390 tail_part391

theorem small_clears : ∀ k ∈ (List.range' 100 31), smallClears k := by
  have h : ∀ k ∈ ([100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
      120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] : List Nat), smallClears k := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨small_clear100, small_clear101, small_clear102, small_clear103, small_clear104, small_clear105,
      small_clear106, small_clear107, small_clear108, small_clear109, small_clear110,
      small_clear111, small_clear112, small_clear113, small_clear114, small_clear115,
      small_clear116, small_clear117, small_clear118, small_clear119, small_clear120,
      small_clear121, small_clear122, small_clear123, small_clear124, small_clear125,
      small_clear126, small_clear127, small_clear128, small_clear129, small_clear130⟩
  exact h

theorem small_runs : ∀ k ∈ (List.range' 100 31), smallRun k := by
  have h : ∀ k ∈ ([100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119,
      120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] : List Nat), smallRun k := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨small_run100, small_run101, small_run102, small_run103, small_run104, small_run105, small_run106,
      small_run107, small_run108, small_run109, small_run110, small_run111, small_run112,
      small_run113, small_run114, small_run115, small_run116, small_run117, small_run118,
      small_run119, small_run120, small_run121, small_run122, small_run123, small_run124,
      small_run125, small_run126, small_run127, small_run128, small_run129, small_run130⟩
  exact h

theorem wide_clears : ∀ k ∈ (List.range 49), wideClears k := by
  have h : ∀ k ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
      27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] : List Nat), wideClears k := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨wide_clear0, wide_clear1, wide_clear2, wide_clear3, wide_clear4, wide_clear5, wide_clear6,
      wide_clear7, wide_clear8, wide_clear9, wide_clear10, wide_clear11, wide_clear12, wide_clear13,
      wide_clear14, wide_clear15, wide_clear16, wide_clear17, wide_clear18, wide_clear19,
      wide_clear20, wide_clear21, wide_clear22, wide_clear23, wide_clear24, wide_clear25,
      wide_clear26, wide_clear27, wide_clear28, wide_clear29, wide_clear30, wide_clear31,
      wide_clear32, wide_clear33, wide_clear34, wide_clear35, wide_clear36, wide_clear37,
      wide_clear38, wide_clear39, wide_clear40, wide_clear41, wide_clear42, wide_clear43,
      wide_clear44, wide_clear45, wide_clear46, wide_clear47, wide_clear48⟩
  exact h

theorem wide_runs : ∀ k ∈ (List.range 49), wideRun k := by
  have h : ∀ k ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
      27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48] : List Nat), wideRun k := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨wide_run0, wide_run1, wide_run2, wide_run3, wide_run4, wide_run5, wide_run6, wide_run7, wide_run8,
      wide_run9, wide_run10, wide_run11, wide_run12, wide_run13, wide_run14, wide_run15, wide_run16,
      wide_run17, wide_run18, wide_run19, wide_run20, wide_run21, wide_run22, wide_run23,
      wide_run24, wide_run25, wide_run26, wide_run27, wide_run28, wide_run29, wide_run30,
      wide_run31, wide_run32, wide_run33, wide_run34, wide_run35, wide_run36, wide_run37,
      wide_run38, wide_run39, wide_run40, wide_run41, wide_run42, wide_run43, wide_run44,
      wide_run45, wide_run46, wide_run47, wide_run48⟩
  exact h

theorem tail_runs : ∀ k ∈ (List.range' 47 2), tailRun k := by
  have h : ∀ k ∈ ([47, 48] : List Nat), tailRun k := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨tail_run47, tail_run48⟩
  exact h

end AsIf.I1e
