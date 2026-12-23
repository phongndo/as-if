import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 25`, blocks `192` to `255`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_25_6 : run (deepOf 25) 25 (32*6) 32 = true := by decide +kernel
theorem run_25_7 : run (deepOf 25) 25 (32*7) 32 = true := by decide +kernel

end AsIf.TrigSinc
