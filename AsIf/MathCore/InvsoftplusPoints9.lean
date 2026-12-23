import AsIf.MathCore.InvsoftplusRuns
import AsIf.MathCore.InvsoftplusPoint

/-! The inputs that the sweeps of `invsoftplusf` skip, part 9: each is computed on its own. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct97_points : direct97.r.points (sizeOne direct97.up direct97.c) hardWords (magF direct97.up) 0 direct97.r.skip.length = true := by decide +kernel
theorem direct98_points : direct98.r.points (sizeOne direct98.up direct98.c) hardWords (magF direct98.up) 0 direct98.r.skip.length = true := by decide +kernel
theorem direct99_points : direct99.r.points (sizeOne direct99.up direct99.c) hardWords (magF direct99.up) 0 direct99.r.skip.length = true := by decide +kernel
theorem direct100_points : direct100.r.points (sizeOne direct100.up direct100.c) hardWords (magF direct100.up) 0 direct100.r.skip.length = true := by decide +kernel
theorem direct101_points : direct101.r.points (sizeOne direct101.up direct101.c) hardWords (magF direct101.up) 0 direct101.r.skip.length = true := by decide +kernel
theorem direct102_points : direct102.r.points (sizeOne direct102.up direct102.c) hardWords (magF direct102.up) 0 direct102.r.skip.length = true := by decide +kernel
theorem direct103_points : direct103.r.points (sizeOne direct103.up direct103.c) hardWords (magF direct103.up) 0 direct103.r.skip.length = true := by decide +kernel
theorem direct104_points : direct104.r.points (sizeOne direct104.up direct104.c) hardWords (magF direct104.up) 0 direct104.r.skip.length = true := by decide +kernel
theorem direct105_points : direct105.r.points (sizeOne direct105.up direct105.c) hardWords (magF direct105.up) 0 direct105.r.skip.length = true := by decide +kernel
theorem direct106_points : direct106.r.points (sizeOne direct106.up direct106.c) hardWords (magF direct106.up) 0 direct106.r.skip.length = true := by decide +kernel
theorem direct107_points : direct107.r.points (sizeOne direct107.up direct107.c) hardWords (magF direct107.up) 0 direct107.r.skip.length = true := by decide +kernel
theorem direct108_points : direct108.r.points (sizeOne direct108.up direct108.c) hardWords (magF direct108.up) 0 direct108.r.skip.length = true := by decide +kernel
theorem direct109_points : direct109.r.points (sizeOne direct109.up direct109.c) hardWords (magF direct109.up) 0 direct109.r.skip.length = true := by decide +kernel
theorem close_below_0 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 0 37 = true := by decide +kernel
theorem close_below_1 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 37 37 = true := by decide +kernel
theorem close_below_2 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 74 37 = true := by decide +kernel
theorem close_below_3 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 111 37 = true := by decide +kernel
theorem close_below_4 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 148 37 = true := by decide +kernel
theorem close_below_5 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 185 37 = true := by decide +kernel
theorem close_below_6 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 222 34 = true := by decide +kernel
theorem close_below_01 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 0 74 = true :=
  pointRange_join close_below_0 close_below_1 rfl rfl
theorem close_below_02 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 0 111 = true :=
  pointRange_join close_below_01 close_below_2 rfl rfl
theorem close_below_03 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 0 148 = true :=
  pointRange_join close_below_02 close_below_3 rfl rfl
theorem close_below_04 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 0 185 = true :=
  pointRange_join close_below_03 close_below_4 rfl rfl
theorem close_below_05 : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 0 222 = true :=
  pointRange_join close_below_04 close_below_5 rfl rfl
theorem close_below : pointRange (sizeOne false 1) hardWords (magF false) 24 (closeLow : Int) 11629080 (List.range (11629080 - closeLow)) 0 (List.range (11629080 - closeLow)).length = true :=
  pointRange_join close_below_05 close_below_6 rfl rfl

end AsIf.Invsoftplus
