import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 23. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span115_clear_0 : span115.part (mishAt false span115.n span115.n) 0 16 = true := by decide +kernel
theorem span115_clear_1 : span115.part (mishAt false span115.n span115.n) 16 16 = true := by decide +kernel
theorem span115_clear_2 : span115.part (mishAt false span115.n span115.n) 32 16 = true := by decide +kernel
theorem span115_clear_3 : span115.part (mishAt false span115.n span115.n) 48 16 = true := by decide +kernel
theorem span115_clear_01 : span115.part (mishAt false span115.n span115.n) 0 32 = true :=
  Span.join span115_clear_0 span115_clear_1 rfl rfl
theorem span115_clear_02 : span115.part (mishAt false span115.n span115.n) 0 48 = true :=
  Span.join span115_clear_01 span115_clear_2 rfl rfl
theorem span115_clear : span115.part (mishAt false span115.n span115.n) 0 span115.count = true :=
  Span.join span115_clear_02 span115_clear_3 rfl rfl
theorem span116_clear_0 : span116.part (mishAt false span116.n span116.n) 0 8 = true := by decide +kernel
theorem span116_clear_1 : span116.part (mishAt false span116.n span116.n) 8 8 = true := by decide +kernel
theorem span116_clear_2 : span116.part (mishAt false span116.n span116.n) 16 8 = true := by decide +kernel
theorem span116_clear_3 : span116.part (mishAt false span116.n span116.n) 24 8 = true := by decide +kernel
theorem span116_clear_01 : span116.part (mishAt false span116.n span116.n) 0 16 = true :=
  Span.join span116_clear_0 span116_clear_1 rfl rfl
theorem span116_clear_02 : span116.part (mishAt false span116.n span116.n) 0 24 = true :=
  Span.join span116_clear_01 span116_clear_2 rfl rfl
theorem span116_clear : span116.part (mishAt false span116.n span116.n) 0 span116.count = true :=
  Span.join span116_clear_02 span116_clear_3 rfl rfl
theorem span117_clear : span117.part (mishAt false span117.n span117.n) 0 span117.count = true := by decide +kernel
theorem span118_clear : span118.part (mishAt false span118.n span118.n) 0 span118.count = true := by decide +kernel
theorem span119_clear : span119.part (mishAt false span119.n span119.n) 0 span119.count = true := by decide +kernel
theorem span120_clear_0 : span120.part (mishAt false span120.n span120.n) 0 5 = true := by decide +kernel
theorem span120_clear_1 : span120.part (mishAt false span120.n span120.n) 5 4 = true := by decide +kernel
theorem span120_clear : span120.part (mishAt false span120.n span120.n) 0 span120.count = true :=
  Span.join span120_clear_0 span120_clear_1 rfl rfl
theorem span121_clear : span121.part (mishAt false span121.n span121.n) 0 span121.count = true := by decide +kernel
theorem span122_clear : span122.part (mishAt false span122.n span122.n) 0 span122.count = true := by decide +kernel
theorem span123_clear_0 : span123.part (mishAt false span123.n span123.n) 0 5 = true := by decide +kernel
theorem span123_clear_1 : span123.part (mishAt false span123.n span123.n) 5 4 = true := by decide +kernel
theorem span123_clear : span123.part (mishAt false span123.n span123.n) 0 span123.count = true :=
  Span.join span123_clear_0 span123_clear_1 rfl rfl
theorem span124_clear : span124.part (mishAt false span124.n span124.n) 0 span124.count = true := by decide +kernel
theorem span125_clear : span125.part (mishAt false span125.n span125.n) 0 span125.count = true := by decide +kernel
theorem span126_clear : span126.part (mishAt false span126.n span126.n) 0 span126.count = true := by decide +kernel

end AsIf.Mish
