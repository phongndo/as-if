import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 17`, blocks `192` to `255`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_17_6 : run (deepOf 17) 17 (32*6) 32 = true := by decide +kernel
theorem run_17_7 : run (deepOf 17) 17 (32*7) 32 = true := by decide +kernel

end AsIf.TrigSinc
