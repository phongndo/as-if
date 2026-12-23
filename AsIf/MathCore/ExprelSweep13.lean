import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 13. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span107_clear_0 : span107.part (exprelAt span107.n span107.n) 0 8 = true := by decide +kernel
theorem span107_clear_1 : span107.part (exprelAt span107.n span107.n) 8 8 = true := by decide +kernel
theorem span107_clear : span107.part (exprelAt span107.n span107.n) 0 span107.count = true :=
  Span.join span107_clear_0 span107_clear_1 rfl rfl
theorem span108_clear_0 : span108.part (exprelAt span108.n span108.n) 0 8 = true := by decide +kernel
theorem span108_clear_1 : span108.part (exprelAt span108.n span108.n) 8 8 = true := by decide +kernel
theorem span108_clear : span108.part (exprelAt span108.n span108.n) 0 span108.count = true :=
  Span.join span108_clear_0 span108_clear_1 rfl rfl
theorem span109_clear_0 : span109.part (exprelAt span109.n span109.n) 0 8 = true := by decide +kernel
theorem span109_clear_1 : span109.part (exprelAt span109.n span109.n) 8 8 = true := by decide +kernel
theorem span109_clear : span109.part (exprelAt span109.n span109.n) 0 span109.count = true :=
  Span.join span109_clear_0 span109_clear_1 rfl rfl
theorem span110_clear_0 : span110.part (exprelAt span110.n span110.n) 0 8 = true := by decide +kernel
theorem span110_clear_1 : span110.part (exprelAt span110.n span110.n) 8 8 = true := by decide +kernel
theorem span110_clear : span110.part (exprelAt span110.n span110.n) 0 span110.count = true :=
  Span.join span110_clear_0 span110_clear_1 rfl rfl
theorem span111_clear_0 : span111.part (exprelAt span111.n span111.n) 0 8 = true := by decide +kernel
theorem span111_clear_1 : span111.part (exprelAt span111.n span111.n) 8 8 = true := by decide +kernel
theorem span111_clear : span111.part (exprelAt span111.n span111.n) 0 span111.count = true :=
  Span.join span111_clear_0 span111_clear_1 rfl rfl
theorem span112_clear_0 : span112.part (exprelAt span112.n span112.n) 0 8 = true := by decide +kernel
theorem span112_clear_1 : span112.part (exprelAt span112.n span112.n) 8 8 = true := by decide +kernel
theorem span112_clear : span112.part (exprelAt span112.n span112.n) 0 span112.count = true :=
  Span.join span112_clear_0 span112_clear_1 rfl rfl
theorem span113_clear_0 : span113.part (exprelAt span113.n span113.n) 0 8 = true := by decide +kernel
theorem span113_clear_1 : span113.part (exprelAt span113.n span113.n) 8 8 = true := by decide +kernel
theorem span113_clear : span113.part (exprelAt span113.n span113.n) 0 span113.count = true :=
  Span.join span113_clear_0 span113_clear_1 rfl rfl
theorem span114_clear_0 : span114.part (exprelAt span114.n span114.n) 0 8 = true := by decide +kernel
theorem span114_clear_1 : span114.part (exprelAt span114.n span114.n) 8 8 = true := by decide +kernel
theorem span114_clear : span114.part (exprelAt span114.n span114.n) 0 span114.count = true :=
  Span.join span114_clear_0 span114_clear_1 rfl rfl
theorem span115_clear_0 : span115.part (exprelAt span115.n span115.n) 0 8 = true := by decide +kernel
theorem span115_clear_1 : span115.part (exprelAt span115.n span115.n) 8 8 = true := by decide +kernel
theorem span115_clear : span115.part (exprelAt span115.n span115.n) 0 span115.count = true :=
  Span.join span115_clear_0 span115_clear_1 rfl rfl
theorem span116_clear_0 : span116.part (exprelAt span116.n span116.n) 0 8 = true := by decide +kernel
theorem span116_clear_1 : span116.part (exprelAt span116.n span116.n) 8 8 = true := by decide +kernel
theorem span116_clear : span116.part (exprelAt span116.n span116.n) 0 span116.count = true :=
  Span.join span116_clear_0 span116_clear_1 rfl rfl
theorem span117_clear_0 : span117.part (exprelAt span117.n span117.n) 0 8 = true := by decide +kernel
theorem span117_clear_1 : span117.part (exprelAt span117.n span117.n) 8 8 = true := by decide +kernel
theorem span117_clear : span117.part (exprelAt span117.n span117.n) 0 span117.count = true :=
  Span.join span117_clear_0 span117_clear_1 rfl rfl

end AsIf.Exprel
