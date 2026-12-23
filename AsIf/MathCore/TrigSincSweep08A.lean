import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 8`, blocks `0` to `63`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_8_0 : run (deepOf 8) 8 (32*0) 32 = true := by decide +kernel
theorem run_8_1 : run (deepOf 8) 8 (32*1) 32 = true := by decide +kernel

end AsIf.TrigSinc
