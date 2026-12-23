import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 5. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span109_clear : span109.part (lossAt rootInv span109.n 12) 0 span109.count = true := by decide +kernel
theorem span110_clear : span110.part (lossAt rootInv span110.n 12) 0 span110.count = true := by decide +kernel
theorem span111_clear : span111.part (lossAt rootInv span111.n 12) 0 span111.count = true := by decide +kernel
theorem span112_clear : span112.part (lossAt rootInv span112.n 12) 0 span112.count = true := by decide +kernel
theorem span113_clear : span113.part (lossAt rootInv span113.n 12) 0 span113.count = true := by decide +kernel
theorem span114_clear : span114.part (lossAt rootInv span114.n 12) 0 span114.count = true := by decide +kernel
theorem span115_clear : span115.part (lossAt rootInv span115.n 12) 0 span115.count = true := by decide +kernel
theorem span117_clear : span117.part (lossAt rootInv span117.n 12) 0 span117.count = true := by decide +kernel
theorem span118_clear : span118.part (lossAt rootInv span118.n 12) 0 span118.count = true := by decide +kernel
theorem span119_clear : span119.part (lossAt rootInv span119.n 12) 0 span119.count = true := by decide +kernel
theorem span120_clear : span120.part (lossAt rootInv span120.n 12) 0 span120.count = true := by decide +kernel
theorem span121_clear : span121.part (lossAt rootInv span121.n 12) 0 span121.count = true := by decide +kernel
theorem span122_clear : span122.part (lossAt rootInv span122.n 12) 0 span122.count = true := by decide +kernel
theorem span123_clear : span123.part (lossAt rootInv span123.n 12) 0 span123.count = true := by decide +kernel
theorem span124_clear : span124.part (lossAt rootInv span124.n 12) 0 span124.count = true := by decide +kernel
theorem span125_clear : span125.part (lossAt rootInv span125.n 12) 0 span125.count = true := by decide +kernel
theorem span126_clear : span126.part (lossAt rootInv span126.n 12) 0 span126.count = true := by decide +kernel
theorem span127_clear : span127.part (lossAt rootInv span127.n 12) 0 span127.count = true := by decide +kernel
theorem span129_clear : span129.part (lossAt rootInv span129.n 12) 0 span129.count = true := by decide +kernel
theorem span131_clear : span131.part (lossAt rootInv span131.n 12) 0 span131.count = true := by decide +kernel
theorem span132_clear : span132.part (lossAt rootInv span132.n 12) 0 span132.count = true := by decide +kernel
theorem span133_clear : span133.part (lossAt rootInv span133.n 12) 0 span133.count = true := by decide +kernel
theorem span134_clear : span134.part (lossAt rootInv span134.n 12) 0 span134.count = true := by decide +kernel
theorem span135_clear : span135.part (lossAt rootInv span135.n 12) 0 span135.count = true := by decide +kernel
theorem span136_clear : span136.part (lossAt rootInv span136.n 12) 0 span136.count = true := by decide +kernel
theorem span137_clear : span137.part (lossAt rootInv span137.n 12) 0 span137.count = true := by decide +kernel
theorem span138_clear : span138.part (lossAt rootInv span138.n 12) 0 span138.count = true := by decide +kernel
theorem span139_clear : span139.part (lossAt rootInv span139.n 12) 0 span139.count = true := by decide +kernel
theorem span140_clear : span140.part (lossAt rootInv span140.n 12) 0 span140.count = true := by decide +kernel
theorem span142_clear : span142.part (lossAt rootInv span142.n 12) 0 span142.count = true := by decide +kernel
theorem span143_clear : span143.part (lossAt rootInv span143.n 12) 0 span143.count = true := by decide +kernel
theorem span144_clear : span144.part (lossAt rootInv span144.n 12) 0 span144.count = true := by decide +kernel
theorem span145_clear : span145.part (lossAt rootInv span145.n 12) 0 span145.count = true := by decide +kernel
theorem span146_clear : span146.part (lossAt rootInv span146.n 12) 0 span146.count = true := by decide +kernel
theorem span147_clear : span147.part (lossAt rootInv span147.n 12) 0 span147.count = true := by decide +kernel
theorem span148_clear : span148.part (lossAt rootInv span148.n 12) 0 span148.count = true := by decide +kernel
theorem span116_clear_0 : span116.part (lossAt rootInv span116.n 12) 0 32 = true := by decide +kernel
theorem span116_clear_1 : span116.part (lossAt rootInv span116.n 12) 32 32 = true := by decide +kernel
theorem span116_clear_2 : span116.part (lossAt rootInv span116.n 12) 64 24 = true := by decide +kernel
theorem span116_upto_1 : span116.part (lossAt rootInv span116.n 12) 0 64 = true :=
  Span.join span116_clear_0 span116_clear_1 rfl rfl
theorem span116_clear : span116.part (lossAt rootInv span116.n 12) 0 span116.count = true :=
  Span.join span116_upto_1 span116_clear_2 rfl rfl
theorem span128_clear_0 : span128.part (lossAt rootInv span128.n 12) 0 32 = true := by decide +kernel
theorem span128_clear_1 : span128.part (lossAt rootInv span128.n 12) 32 2 = true := by decide +kernel
theorem span128_clear : span128.part (lossAt rootInv span128.n 12) 0 span128.count = true :=
  Span.join span128_clear_0 span128_clear_1 rfl rfl

end AsIf.Logndtr
