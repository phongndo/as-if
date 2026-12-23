import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 3. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span42_clear : span42.part (geluAt true span42.n span42.n) 0 span42.count = true := by decide +kernel
theorem span43_clear : span43.part (geluAt true span43.n span43.n) 0 span43.count = true := by decide +kernel
theorem span44_clear : span44.part (geluAt true span44.n span44.n) 0 span44.count = true := by decide +kernel
theorem span45_clear : span45.part (geluAt true span45.n span45.n) 0 span45.count = true := by decide +kernel
theorem span46_clear : span46.part (geluAt true span46.n span46.n) 0 span46.count = true := by decide +kernel
theorem span47_clear : span47.part (geluAt true span47.n span47.n) 0 span47.count = true := by decide +kernel
theorem span48_clear : span48.part (geluAt true span48.n span48.n) 0 span48.count = true := by decide +kernel
theorem span49_clear : span49.part (geluAt true span49.n span49.n) 0 span49.count = true := by decide +kernel
theorem span50_clear : span50.part (geluAt true span50.n span50.n) 0 span50.count = true := by decide +kernel
theorem span51_clear : span51.part (geluAt true span51.n span51.n) 0 span51.count = true := by decide +kernel
theorem span52_clear : span52.part (geluAt true span52.n span52.n) 0 span52.count = true := by decide +kernel
theorem span53_clear : span53.part (geluAt true span53.n span53.n) 0 span53.count = true := by decide +kernel
theorem span54_clear : span54.part (geluAt true span54.n span54.n) 0 span54.count = true := by decide +kernel
theorem span55_clear_0 : span55.part (geluAt true span55.n span55.n) 0 129 = true := by decide +kernel
theorem span55_clear_1 : span55.part (geluAt true span55.n span55.n) 129 128 = true := by decide +kernel
theorem span55_clear : span55.part (geluAt true span55.n span55.n) 0 span55.count = true :=
  Span.join span55_clear_0 span55_clear_1 rfl rfl
theorem span56_clear : span56.part (geluAt true span56.n span56.n) 0 span56.count = true := by decide +kernel
theorem span57_clear : span57.part (geluAt true span57.n span57.n) 0 span57.count = true := by decide +kernel
theorem span58_clear : span58.part (geluAt true span58.n span58.n) 0 span58.count = true := by decide +kernel
theorem span59_clear : span59.part (geluAt true span59.n span59.n) 0 span59.count = true := by decide +kernel
theorem span60_clear_0 : span60.part (geluAt true span60.n span60.n) 0 129 = true := by decide +kernel
theorem span60_clear_1 : span60.part (geluAt true span60.n span60.n) 129 128 = true := by decide +kernel
theorem span60_clear : span60.part (geluAt true span60.n span60.n) 0 span60.count = true :=
  Span.join span60_clear_0 span60_clear_1 rfl rfl
theorem span61_clear_0 : span61.part (geluAt true span61.n span61.n) 0 129 = true := by decide +kernel
theorem span61_clear_1 : span61.part (geluAt true span61.n span61.n) 129 128 = true := by decide +kernel
theorem span61_clear : span61.part (geluAt true span61.n span61.n) 0 span61.count = true :=
  Span.join span61_clear_0 span61_clear_1 rfl rfl
theorem span62_clear_0 : span62.part (geluAt true span62.n span62.n) 0 129 = true := by decide +kernel
theorem span62_clear_1 : span62.part (geluAt true span62.n span62.n) 129 128 = true := by decide +kernel
theorem span62_clear : span62.part (geluAt true span62.n span62.n) 0 span62.count = true :=
  Span.join span62_clear_0 span62_clear_1 rfl rfl
theorem span63_clear : span63.part (geluAt true span63.n span63.n) 0 span63.count = true := by decide +kernel
theorem span64_clear : span64.part (geluAt true span64.n span64.n) 0 span64.count = true := by decide +kernel
theorem span65_clear : span65.part (geluAt true span65.n span65.n) 0 span65.count = true := by decide +kernel

end AsIf.GeluTanh
