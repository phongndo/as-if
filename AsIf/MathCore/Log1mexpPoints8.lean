import AsIf.MathCore.Log1mexpRuns

/-! The inputs that the sweeps skip, part 8: each is computed on its own. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct50_points : direct50.r.points (sizeOne direct50.c) hardWords magF 0 direct50.r.skip.length = true := by decide +kernel
theorem direct51_points : direct51.r.points (sizeOne direct51.c) hardWords magF 0 direct51.r.skip.length = true := by decide +kernel
theorem direct52_points : direct52.r.points (sizeOne direct52.c) hardWords magF 0 direct52.r.skip.length = true := by decide +kernel
theorem direct53_points : direct53.r.points (sizeOne direct53.c) hardWords magF 0 direct53.r.skip.length = true := by decide +kernel
theorem direct54_points : direct54.r.points (sizeOne direct54.c) hardWords magF 0 direct54.r.skip.length = true := by decide +kernel
theorem direct55_points : direct55.r.points (sizeOne direct55.c) hardWords magF 0 direct55.r.skip.length = true := by decide +kernel
theorem direct56_points : direct56.r.points (sizeOne direct56.c) hardWords magF 0 direct56.r.skip.length = true := by decide +kernel
theorem direct57_points : direct57.r.points (sizeOne direct57.c) hardWords magF 0 direct57.r.skip.length = true := by decide +kernel
theorem direct58_points : direct58.r.points (sizeOne direct58.c) hardWords magF 0 direct58.r.skip.length = true := by decide +kernel
theorem direct59_points : direct59.r.points (sizeOne direct59.c) hardWords magF 0 direct59.r.skip.length = true := by decide +kernel
theorem direct60_points : direct60.r.points (sizeOne direct60.c) hardWords magF 0 direct60.r.skip.length = true := by decide +kernel
theorem direct61_points : direct61.r.points (sizeOne direct61.c) hardWords magF 0 direct61.r.skip.length = true := by decide +kernel
theorem direct62_points : direct62.r.points (sizeOne direct62.c) hardWords magF 0 direct62.r.skip.length = true := by decide +kernel
theorem direct63_points : direct63.r.points (sizeOne direct63.c) hardWords magF 0 direct63.r.skip.length = true := by decide +kernel
theorem direct64_points : direct64.r.points (sizeOne direct64.c) hardWords magF 0 direct64.r.skip.length = true := by decide +kernel
theorem direct65_points : direct65.r.points (sizeOne direct65.c) hardWords magF 0 direct65.r.skip.length = true := by decide +kernel
theorem direct66_points : direct66.r.points (sizeOne direct66.c) hardWords magF 0 direct66.r.skip.length = true := by decide +kernel
theorem direct67_points : direct67.r.points (sizeOne direct67.c) hardWords magF 0 direct67.r.skip.length = true := by decide +kernel
theorem direct68_points : direct68.r.points (sizeOne direct68.c) hardWords magF 0 direct68.r.skip.length = true := by decide +kernel
theorem direct69_points : direct69.r.points (sizeOne direct69.c) hardWords magF 0 direct69.r.skip.length = true := by decide +kernel
theorem direct70_points : direct70.r.points (sizeOne direct70.c) hardWords magF 0 direct70.r.skip.length = true := by decide +kernel
theorem direct71_points : direct71.r.points (sizeOne direct71.c) hardWords magF 0 direct71.r.skip.length = true := by decide +kernel
theorem direct72_points : direct72.r.points (sizeOne direct72.c) hardWords magF 0 direct72.r.skip.length = true := by decide +kernel
theorem direct73_points : direct73.r.points (sizeOne direct73.c) hardWords magF 0 direct73.r.skip.length = true := by decide +kernel
theorem direct74_points : direct74.r.points (sizeOne direct74.c) hardWords magF 0 direct74.r.skip.length = true := by decide +kernel
theorem direct75_points : direct75.r.points (sizeOne direct75.c) hardWords magF 0 direct75.r.skip.length = true := by decide +kernel
theorem direct76_points : direct76.r.points (sizeOne direct76.c) hardWords magF 0 direct76.r.skip.length = true := by decide +kernel
theorem direct77_points : direct77.r.points (sizeOne direct77.c) hardWords magF 0 direct77.r.skip.length = true := by decide +kernel
theorem direct78_points : direct78.r.points (sizeOne direct78.c) hardWords magF 0 direct78.r.skip.length = true := by decide +kernel
theorem direct79_points : direct79.r.points (sizeOne direct79.c) hardWords magF 0 direct79.r.skip.length = true := by decide +kernel
theorem direct80_points : direct80.r.points (sizeOne direct80.c) hardWords magF 0 direct80.r.skip.length = true := by decide +kernel
theorem direct81_points : direct81.r.points (sizeOne direct81.c) hardWords magF 0 direct81.r.skip.length = true := by decide +kernel
theorem direct82_points : direct82.r.points (sizeOne direct82.c) hardWords magF 0 direct82.r.skip.length = true := by decide +kernel
theorem direct83_points : direct83.r.points (sizeOne direct83.c) hardWords magF 0 direct83.r.skip.length = true := by decide +kernel
theorem direct84_points : direct84.r.points (sizeOne direct84.c) hardWords magF 0 direct84.r.skip.length = true := by decide +kernel
theorem direct85_points : direct85.r.points (sizeOne direct85.c) hardWords magF 0 direct85.r.skip.length = true := by decide +kernel
theorem direct86_points : direct86.r.points (sizeOne direct86.c) hardWords magF 0 direct86.r.skip.length = true := by decide +kernel
theorem direct87_points : direct87.r.points (sizeOne direct87.c) hardWords magF 0 direct87.r.skip.length = true := by decide +kernel
theorem direct88_points : direct88.r.points (sizeOne direct88.c) hardWords magF 0 direct88.r.skip.length = true := by decide +kernel
theorem direct89_points : direct89.r.points (sizeOne direct89.c) hardWords magF 0 direct89.r.skip.length = true := by decide +kernel
theorem direct90_points : direct90.r.points (sizeOne direct90.c) hardWords magF 0 direct90.r.skip.length = true := by decide +kernel
theorem direct91_points : direct91.r.points (sizeOne direct91.c) hardWords magF 0 direct91.r.skip.length = true := by decide +kernel
theorem direct92_points : direct92.r.points (sizeOne direct92.c) hardWords magF 0 direct92.r.skip.length = true := by decide +kernel
theorem direct93_points : direct93.r.points (sizeOne direct93.c) hardWords magF 0 direct93.r.skip.length = true := by decide +kernel

end AsIf.Log1mexp
