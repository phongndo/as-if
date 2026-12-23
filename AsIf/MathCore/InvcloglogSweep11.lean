import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! Sweeps of `invcloglogf`, part 11. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span64_clear_0 : span64.part (cloglogAt span64.n span64.n 8) 0 8 = true := by decide +kernel
theorem span64_clear_1 : span64.part (cloglogAt span64.n span64.n 8) 8 8 = true := by decide +kernel
theorem span64_clear : span64.part (cloglogAt span64.n span64.n 8) 0 span64.count = true :=
  Span.join span64_clear_0 span64_clear_1 rfl rfl
theorem span65_clear_0 : span65.part (cloglogAt span65.n span65.n 8) 0 8 = true := by decide +kernel
theorem span65_clear_1 : span65.part (cloglogAt span65.n span65.n 8) 8 8 = true := by decide +kernel
theorem span65_clear : span65.part (cloglogAt span65.n span65.n 8) 0 span65.count = true :=
  Span.join span65_clear_0 span65_clear_1 rfl rfl
theorem span66_clear_0 : span66.part (cloglogAt span66.n span66.n 8) 0 8 = true := by decide +kernel
theorem span66_clear_1 : span66.part (cloglogAt span66.n span66.n 8) 8 8 = true := by decide +kernel
theorem span66_clear : span66.part (cloglogAt span66.n span66.n 8) 0 span66.count = true :=
  Span.join span66_clear_0 span66_clear_1 rfl rfl
theorem span67_clear_0 : span67.part (cloglogAt span67.n span67.n 8) 0 8 = true := by decide +kernel
theorem span67_clear_1 : span67.part (cloglogAt span67.n span67.n 8) 8 8 = true := by decide +kernel
theorem span67_clear : span67.part (cloglogAt span67.n span67.n 8) 0 span67.count = true :=
  Span.join span67_clear_0 span67_clear_1 rfl rfl
theorem span68_clear_0 : span68.part (cloglogAt span68.n span68.n 8) 0 8 = true := by decide +kernel
theorem span68_clear_1 : span68.part (cloglogAt span68.n span68.n 8) 8 8 = true := by decide +kernel
theorem span68_clear : span68.part (cloglogAt span68.n span68.n 8) 0 span68.count = true :=
  Span.join span68_clear_0 span68_clear_1 rfl rfl
theorem span69_clear_0 : span69.part (cloglogAt span69.n span69.n 8) 0 8 = true := by decide +kernel
theorem span69_clear_1 : span69.part (cloglogAt span69.n span69.n 8) 8 8 = true := by decide +kernel
theorem span69_clear : span69.part (cloglogAt span69.n span69.n 8) 0 span69.count = true :=
  Span.join span69_clear_0 span69_clear_1 rfl rfl
theorem span70_clear_0 : span70.part (cloglogAt span70.n span70.n 8) 0 8 = true := by decide +kernel
theorem span70_clear_1 : span70.part (cloglogAt span70.n span70.n 8) 8 8 = true := by decide +kernel
theorem span70_clear : span70.part (cloglogAt span70.n span70.n 8) 0 span70.count = true :=
  Span.join span70_clear_0 span70_clear_1 rfl rfl
theorem span71_clear_0 : span71.part (cloglogAt span71.n span71.n 8) 0 8 = true := by decide +kernel
theorem span71_clear_1 : span71.part (cloglogAt span71.n span71.n 8) 8 8 = true := by decide +kernel
theorem span71_clear : span71.part (cloglogAt span71.n span71.n 8) 0 span71.count = true :=
  Span.join span71_clear_0 span71_clear_1 rfl rfl
theorem span72_clear_0 : span72.part (cloglogAt span72.n span72.n 8) 0 8 = true := by decide +kernel
theorem span72_clear_1 : span72.part (cloglogAt span72.n span72.n 8) 8 8 = true := by decide +kernel
theorem span72_clear : span72.part (cloglogAt span72.n span72.n 8) 0 span72.count = true :=
  Span.join span72_clear_0 span72_clear_1 rfl rfl
theorem span73_clear_0 : span73.part (cloglogAt span73.n span73.n 8) 0 8 = true := by decide +kernel
theorem span73_clear_1 : span73.part (cloglogAt span73.n span73.n 8) 8 8 = true := by decide +kernel
theorem span73_clear : span73.part (cloglogAt span73.n span73.n 8) 0 span73.count = true :=
  Span.join span73_clear_0 span73_clear_1 rfl rfl
theorem span74_clear_0 : span74.part (cloglogAt span74.n span74.n 8) 0 8 = true := by decide +kernel
theorem span74_clear_1 : span74.part (cloglogAt span74.n span74.n 8) 8 8 = true := by decide +kernel
theorem span74_clear : span74.part (cloglogAt span74.n span74.n 8) 0 span74.count = true :=
  Span.join span74_clear_0 span74_clear_1 rfl rfl

end AsIf.Invcloglog
