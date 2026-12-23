import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 5. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span43_clear_0 : span43.part (exprelAt span43.n span43.n) 0 9 = true := by decide +kernel
theorem span43_clear_1 : span43.part (exprelAt span43.n span43.n) 9 8 = true := by decide +kernel
theorem span43_clear : span43.part (exprelAt span43.n span43.n) 0 span43.count = true :=
  Span.join span43_clear_0 span43_clear_1 rfl rfl
theorem span44_clear_0 : span44.part (exprelAt span44.n span44.n) 0 9 = true := by decide +kernel
theorem span44_clear_1 : span44.part (exprelAt span44.n span44.n) 9 8 = true := by decide +kernel
theorem span44_clear : span44.part (exprelAt span44.n span44.n) 0 span44.count = true :=
  Span.join span44_clear_0 span44_clear_1 rfl rfl
theorem span45_clear_0 : span45.part (exprelAt span45.n span45.n) 0 9 = true := by decide +kernel
theorem span45_clear_1 : span45.part (exprelAt span45.n span45.n) 9 8 = true := by decide +kernel
theorem span45_clear : span45.part (exprelAt span45.n span45.n) 0 span45.count = true :=
  Span.join span45_clear_0 span45_clear_1 rfl rfl
theorem span46_clear_0 : span46.part (exprelAt span46.n span46.n) 0 9 = true := by decide +kernel
theorem span46_clear_1 : span46.part (exprelAt span46.n span46.n) 9 8 = true := by decide +kernel
theorem span46_clear : span46.part (exprelAt span46.n span46.n) 0 span46.count = true :=
  Span.join span46_clear_0 span46_clear_1 rfl rfl
theorem span47_clear_0 : span47.part (exprelAt span47.n span47.n) 0 9 = true := by decide +kernel
theorem span47_clear_1 : span47.part (exprelAt span47.n span47.n) 9 8 = true := by decide +kernel
theorem span47_clear : span47.part (exprelAt span47.n span47.n) 0 span47.count = true :=
  Span.join span47_clear_0 span47_clear_1 rfl rfl
theorem span48_clear_0 : span48.part (exprelAt span48.n span48.n) 0 9 = true := by decide +kernel
theorem span48_clear_1 : span48.part (exprelAt span48.n span48.n) 9 8 = true := by decide +kernel
theorem span48_clear : span48.part (exprelAt span48.n span48.n) 0 span48.count = true :=
  Span.join span48_clear_0 span48_clear_1 rfl rfl
theorem span49_clear_0 : span49.part (exprelAt span49.n span49.n) 0 9 = true := by decide +kernel
theorem span49_clear_1 : span49.part (exprelAt span49.n span49.n) 9 8 = true := by decide +kernel
theorem span49_clear : span49.part (exprelAt span49.n span49.n) 0 span49.count = true :=
  Span.join span49_clear_0 span49_clear_1 rfl rfl
theorem span50_clear_0 : span50.part (exprelAt span50.n span50.n) 0 9 = true := by decide +kernel
theorem span50_clear_1 : span50.part (exprelAt span50.n span50.n) 9 8 = true := by decide +kernel
theorem span50_clear : span50.part (exprelAt span50.n span50.n) 0 span50.count = true :=
  Span.join span50_clear_0 span50_clear_1 rfl rfl
theorem span51_clear_0 : span51.part (exprelAt span51.n span51.n) 0 9 = true := by decide +kernel
theorem span51_clear_1 : span51.part (exprelAt span51.n span51.n) 9 8 = true := by decide +kernel
theorem span51_clear : span51.part (exprelAt span51.n span51.n) 0 span51.count = true :=
  Span.join span51_clear_0 span51_clear_1 rfl rfl
theorem span52_clear_0 : span52.part (exprelAt span52.n span52.n) 0 9 = true := by decide +kernel
theorem span52_clear_1 : span52.part (exprelAt span52.n span52.n) 9 8 = true := by decide +kernel
theorem span52_clear : span52.part (exprelAt span52.n span52.n) 0 span52.count = true :=
  Span.join span52_clear_0 span52_clear_1 rfl rfl

end AsIf.Exprel
