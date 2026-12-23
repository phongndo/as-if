import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 14. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span118_clear_0 : span118.part (exprelAt span118.n span118.n) 0 8 = true := by decide +kernel
theorem span118_clear_1 : span118.part (exprelAt span118.n span118.n) 8 8 = true := by decide +kernel
theorem span118_clear : span118.part (exprelAt span118.n span118.n) 0 span118.count = true :=
  Span.join span118_clear_0 span118_clear_1 rfl rfl
theorem span119_clear_0 : span119.part (exprelAt span119.n span119.n) 0 8 = true := by decide +kernel
theorem span119_clear_1 : span119.part (exprelAt span119.n span119.n) 8 8 = true := by decide +kernel
theorem span119_clear : span119.part (exprelAt span119.n span119.n) 0 span119.count = true :=
  Span.join span119_clear_0 span119_clear_1 rfl rfl
theorem span120_clear_0 : span120.part (exprelAt span120.n span120.n) 0 8 = true := by decide +kernel
theorem span120_clear_1 : span120.part (exprelAt span120.n span120.n) 8 8 = true := by decide +kernel
theorem span120_clear : span120.part (exprelAt span120.n span120.n) 0 span120.count = true :=
  Span.join span120_clear_0 span120_clear_1 rfl rfl
theorem span121_clear_0 : span121.part (exprelAt span121.n span121.n) 0 8 = true := by decide +kernel
theorem span121_clear_1 : span121.part (exprelAt span121.n span121.n) 8 8 = true := by decide +kernel
theorem span121_clear : span121.part (exprelAt span121.n span121.n) 0 span121.count = true :=
  Span.join span121_clear_0 span121_clear_1 rfl rfl
theorem span122_clear_0 : span122.part (exprelAt span122.n span122.n) 0 8 = true := by decide +kernel
theorem span122_clear_1 : span122.part (exprelAt span122.n span122.n) 8 8 = true := by decide +kernel
theorem span122_clear : span122.part (exprelAt span122.n span122.n) 0 span122.count = true :=
  Span.join span122_clear_0 span122_clear_1 rfl rfl
theorem span123_clear_0 : span123.part (exprelAt span123.n span123.n) 0 8 = true := by decide +kernel
theorem span123_clear_1 : span123.part (exprelAt span123.n span123.n) 8 8 = true := by decide +kernel
theorem span123_clear : span123.part (exprelAt span123.n span123.n) 0 span123.count = true :=
  Span.join span123_clear_0 span123_clear_1 rfl rfl
theorem span124_clear_0 : span124.part (exprelAt span124.n span124.n) 0 8 = true := by decide +kernel
theorem span124_clear_1 : span124.part (exprelAt span124.n span124.n) 8 8 = true := by decide +kernel
theorem span124_clear : span124.part (exprelAt span124.n span124.n) 0 span124.count = true :=
  Span.join span124_clear_0 span124_clear_1 rfl rfl

end AsIf.Exprel
