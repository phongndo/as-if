import AsIf.MathCore.TanhOverRuns
import AsIf.MathCore.TanhOverMain

/-! The inputs that the sweeps of `tanhOver` skip, part 2: each is computed on its own. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span6_points : span6.points tanhOver hardWords fast 0 span6.skip.length = true := by decide +kernel
theorem span6_ok : span6.ok tanhOver = true := by decide +kernel
theorem span7_points : span7.points tanhOver hardWords fast 0 span7.skip.length = true := by decide +kernel
theorem span7_ok : span7.ok tanhOver = true := by decide +kernel
theorem span8_points : span8.points tanhOver hardWords fast 0 span8.skip.length = true := by decide +kernel
theorem span8_ok : span8.ok tanhOver = true := by decide +kernel
theorem span9_points : span9.points tanhOver hardWords fast 0 span9.skip.length = true := by decide +kernel
theorem span9_ok : span9.ok tanhOver = true := by decide +kernel

end AsIf.TanhOver
