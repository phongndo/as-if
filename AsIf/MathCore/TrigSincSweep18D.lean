import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 18`, blocks `192` to `255`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_18_6 : run (deepOf 18) 18 (32*6) 32 = true := by decide +kernel
theorem run_18_7 : run (deepOf 18) 18 (32*7) 32 = true := by decide +kernel

end AsIf.TrigSinc
