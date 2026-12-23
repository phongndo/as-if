import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 16`, blocks `192` to `255`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_16_6 : run (deepOf 16) 16 (32*6) 32 = true := by decide +kernel
theorem run_16_7 : run (deepOf 16) 16 (32*7) 32 = true := by decide +kernel

end AsIf.TrigSinc
