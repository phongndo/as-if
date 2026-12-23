import AsIf.MathCore.SinhOverRuns
import AsIf.MathCore.SinhOverMain

/-! The inputs that the sweeps of `sinhOver` skip, part 4: each is computed on its own. -/

namespace AsIf.SinhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span125_points : span125.points sinhOver hardWords fast 0 span125.skip.length = true := by decide +kernel
theorem span125_ok : span125.ok sinhOver = true := by decide +kernel
theorem span126_points : span126.points sinhOver hardWords fast 0 span126.skip.length = true := by decide +kernel
theorem span126_ok : span126.ok sinhOver = true := by decide +kernel
theorem span127_points : span127.points sinhOver hardWords fast 0 span127.skip.length = true := by decide +kernel
theorem span127_ok : span127.ok sinhOver = true := by decide +kernel
theorem span128_points : span128.points sinhOver hardWords fast 0 span128.skip.length = true := by decide +kernel
theorem span128_ok : span128.ok sinhOver = true := by decide +kernel
theorem span129_points : span129.points sinhOver hardWords fast 0 span129.skip.length = true := by decide +kernel
theorem span129_ok : span129.ok sinhOver = true := by decide +kernel
theorem span130_points : span130.points sinhOver hardWords fast 0 span130.skip.length = true := by decide +kernel
theorem span130_ok : span130.ok sinhOver = true := by decide +kernel
theorem span131_points : span131.points sinhOver hardWords fast 0 span131.skip.length = true := by decide +kernel
theorem span131_ok : span131.ok sinhOver = true := by decide +kernel
theorem span132_points : span132.points sinhOver hardWords fast 0 span132.skip.length = true := by decide +kernel
theorem span132_ok : span132.ok sinhOver = true := by decide +kernel
theorem span133_points : span133.points sinhOver hardWords fast 0 span133.skip.length = true := by decide +kernel
theorem span133_ok : span133.ok sinhOver = true := by decide +kernel
theorem span134_points : span134.points sinhOver hardWords fast 0 span134.skip.length = true := by decide +kernel
theorem span134_ok : span134.ok sinhOver = true := by decide +kernel
theorem span135_points : span135.points sinhOver hardWords fast 0 span135.skip.length = true := by decide +kernel
theorem span135_ok : span135.ok sinhOver = true := by decide +kernel

end AsIf.SinhOver
