import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 7. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span124_clear : span124.part (geluAt true span124.n span124.n) 0 span124.count = true := by decide +kernel
theorem span125_clear : span125.part (geluAt true span125.n span125.n) 0 span125.count = true := by decide +kernel
theorem span126_clear : span126.part (geluAt true span126.n span126.n) 0 span126.count = true := by decide +kernel
theorem span127_clear_0 : span127.part (geluAt true span127.n span127.n) 0 9 = true := by decide +kernel
theorem span127_clear_1 : span127.part (geluAt true span127.n span127.n) 9 8 = true := by decide +kernel
theorem span127_clear : span127.part (geluAt true span127.n span127.n) 0 span127.count = true :=
  Span.join span127_clear_0 span127_clear_1 rfl rfl
theorem span128_clear_0 : span128.part (geluAt true span128.n span128.n) 0 9 = true := by decide +kernel
theorem span128_clear_1 : span128.part (geluAt true span128.n span128.n) 9 8 = true := by decide +kernel
theorem span128_clear : span128.part (geluAt true span128.n span128.n) 0 span128.count = true :=
  Span.join span128_clear_0 span128_clear_1 rfl rfl
theorem span129_clear_0 : span129.part (geluAt true span129.n span129.n) 0 8 = true := by decide +kernel
theorem span129_clear_1 : span129.part (geluAt true span129.n span129.n) 8 7 = true := by decide +kernel
theorem span129_clear : span129.part (geluAt true span129.n span129.n) 0 span129.count = true :=
  Span.join span129_clear_0 span129_clear_1 rfl rfl
theorem span130_clear : span130.part (geluAt true span130.n span130.n) 0 span130.count = true := by decide +kernel
theorem span131_clear : span131.part (geluAt true span131.n span131.n) 0 span131.count = true := by decide +kernel
theorem span132_clear : span132.part (geluAt true span132.n span132.n) 0 span132.count = true := by decide +kernel
theorem span133_clear_0 : span133.part (geluAt true span133.n span133.n) 0 9 = true := by decide +kernel
theorem span133_clear_1 : span133.part (geluAt true span133.n span133.n) 9 8 = true := by decide +kernel
theorem span133_clear : span133.part (geluAt true span133.n span133.n) 0 span133.count = true :=
  Span.join span133_clear_0 span133_clear_1 rfl rfl
theorem span134_clear_0 : span134.part (geluAt true span134.n span134.n) 0 9 = true := by decide +kernel
theorem span134_clear_1 : span134.part (geluAt true span134.n span134.n) 9 8 = true := by decide +kernel
theorem span134_clear : span134.part (geluAt true span134.n span134.n) 0 span134.count = true :=
  Span.join span134_clear_0 span134_clear_1 rfl rfl
theorem span135_clear_0 : span135.part (geluAt true span135.n span135.n) 0 9 = true := by decide +kernel
theorem span135_clear_1 : span135.part (geluAt true span135.n span135.n) 9 8 = true := by decide +kernel
theorem span135_clear : span135.part (geluAt true span135.n span135.n) 0 span135.count = true :=
  Span.join span135_clear_0 span135_clear_1 rfl rfl
theorem span136_clear_0 : span136.part (geluAt true span136.n span136.n) 0 9 = true := by decide +kernel
theorem span136_clear_1 : span136.part (geluAt true span136.n span136.n) 9 8 = true := by decide +kernel
theorem span136_clear : span136.part (geluAt true span136.n span136.n) 0 span136.count = true :=
  Span.join span136_clear_0 span136_clear_1 rfl rfl
theorem span137_clear_0 : span137.part (geluAt true span137.n span137.n) 0 9 = true := by decide +kernel
theorem span137_clear_1 : span137.part (geluAt true span137.n span137.n) 9 8 = true := by decide +kernel
theorem span137_clear : span137.part (geluAt true span137.n span137.n) 0 span137.count = true :=
  Span.join span137_clear_0 span137_clear_1 rfl rfl
theorem span138_clear_0 : span138.part (geluAt true span138.n span138.n) 0 9 = true := by decide +kernel
theorem span138_clear_1 : span138.part (geluAt true span138.n span138.n) 9 8 = true := by decide +kernel
theorem span138_clear : span138.part (geluAt true span138.n span138.n) 0 span138.count = true :=
  Span.join span138_clear_0 span138_clear_1 rfl rfl
theorem span139_clear_0 : span139.part (geluAt true span139.n span139.n) 0 9 = true := by decide +kernel
theorem span139_clear_1 : span139.part (geluAt true span139.n span139.n) 9 8 = true := by decide +kernel
theorem span139_clear : span139.part (geluAt true span139.n span139.n) 0 span139.count = true :=
  Span.join span139_clear_0 span139_clear_1 rfl rfl

end AsIf.GeluTanh
