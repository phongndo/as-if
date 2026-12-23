import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 2`, blocks `192` to `255`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_2_6 : run (deepOf 2) 2 (32*6) 32 = true := by decide +kernel
theorem run_2_7 : run (deepOf 2) 2 (32*7) 32 = true := by decide +kernel

end AsIf.TrigSinc
