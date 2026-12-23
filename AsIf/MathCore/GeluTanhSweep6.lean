import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 6. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span100_clear : span100.part (geluAt true span100.n span100.n) 0 span100.count = true := by decide +kernel
theorem span101_clear_0 : span101.part (geluAt true span101.n span101.n) 0 8 = true := by decide +kernel
theorem span101_clear_1 : span101.part (geluAt true span101.n span101.n) 8 7 = true := by decide +kernel
theorem span101_clear : span101.part (geluAt true span101.n span101.n) 0 span101.count = true :=
  Span.join span101_clear_0 span101_clear_1 rfl rfl
theorem span102_clear : span102.part (geluAt true span102.n span102.n) 0 span102.count = true := by decide +kernel
theorem span103_clear : span103.part (geluAt true span103.n span103.n) 0 span103.count = true := by decide +kernel
theorem span104_clear : span104.part (geluAt true span104.n span104.n) 0 span104.count = true := by decide +kernel
theorem span105_clear_0 : span105.part (geluAt true span105.n span105.n) 0 9 = true := by decide +kernel
theorem span105_clear_1 : span105.part (geluAt true span105.n span105.n) 9 8 = true := by decide +kernel
theorem span105_clear : span105.part (geluAt true span105.n span105.n) 0 span105.count = true :=
  Span.join span105_clear_0 span105_clear_1 rfl rfl
theorem span106_clear_0 : span106.part (geluAt true span106.n span106.n) 0 9 = true := by decide +kernel
theorem span106_clear_1 : span106.part (geluAt true span106.n span106.n) 9 8 = true := by decide +kernel
theorem span106_clear : span106.part (geluAt true span106.n span106.n) 0 span106.count = true :=
  Span.join span106_clear_0 span106_clear_1 rfl rfl
theorem span107_clear_0 : span107.part (geluAt true span107.n span107.n) 0 8 = true := by decide +kernel
theorem span107_clear_1 : span107.part (geluAt true span107.n span107.n) 8 7 = true := by decide +kernel
theorem span107_clear : span107.part (geluAt true span107.n span107.n) 0 span107.count = true :=
  Span.join span107_clear_0 span107_clear_1 rfl rfl
theorem span108_clear : span108.part (geluAt true span108.n span108.n) 0 span108.count = true := by decide +kernel
theorem span109_clear : span109.part (geluAt true span109.n span109.n) 0 span109.count = true := by decide +kernel
theorem span110_clear : span110.part (geluAt true span110.n span110.n) 0 span110.count = true := by decide +kernel
theorem span111_clear_0 : span111.part (geluAt true span111.n span111.n) 0 8 = true := by decide +kernel
theorem span111_clear_1 : span111.part (geluAt true span111.n span111.n) 8 7 = true := by decide +kernel
theorem span111_clear : span111.part (geluAt true span111.n span111.n) 0 span111.count = true :=
  Span.join span111_clear_0 span111_clear_1 rfl rfl
theorem span112_clear : span112.part (geluAt true span112.n span112.n) 0 span112.count = true := by decide +kernel
theorem span113_clear : span113.part (geluAt true span113.n span113.n) 0 span113.count = true := by decide +kernel
theorem span114_clear_0 : span114.part (geluAt true span114.n span114.n) 0 8 = true := by decide +kernel
theorem span114_clear_1 : span114.part (geluAt true span114.n span114.n) 8 7 = true := by decide +kernel
theorem span114_clear : span114.part (geluAt true span114.n span114.n) 0 span114.count = true :=
  Span.join span114_clear_0 span114_clear_1 rfl rfl
theorem span115_clear : span115.part (geluAt true span115.n span115.n) 0 span115.count = true := by decide +kernel
theorem span116_clear : span116.part (geluAt true span116.n span116.n) 0 span116.count = true := by decide +kernel
theorem span117_clear : span117.part (geluAt true span117.n span117.n) 0 span117.count = true := by decide +kernel
theorem span118_clear : span118.part (geluAt true span118.n span118.n) 0 span118.count = true := by decide +kernel
theorem span119_clear_0 : span119.part (geluAt true span119.n span119.n) 0 8 = true := by decide +kernel
theorem span119_clear_1 : span119.part (geluAt true span119.n span119.n) 8 7 = true := by decide +kernel
theorem span119_clear : span119.part (geluAt true span119.n span119.n) 0 span119.count = true :=
  Span.join span119_clear_0 span119_clear_1 rfl rfl
theorem span120_clear : span120.part (geluAt true span120.n span120.n) 0 span120.count = true := by decide +kernel
theorem span121_clear : span121.part (geluAt true span121.n span121.n) 0 span121.count = true := by decide +kernel
theorem span122_clear_0 : span122.part (geluAt true span122.n span122.n) 0 8 = true := by decide +kernel
theorem span122_clear_1 : span122.part (geluAt true span122.n span122.n) 8 7 = true := by decide +kernel
theorem span122_clear : span122.part (geluAt true span122.n span122.n) 0 span122.count = true :=
  Span.join span122_clear_0 span122_clear_1 rfl rfl
theorem span123_clear : span123.part (geluAt true span123.n span123.n) 0 span123.count = true := by decide +kernel

end AsIf.GeluTanh
