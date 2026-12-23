import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 13`, blocks `192` to `255`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_13_6 : run (deepOf 13) 13 (32*6) 32 = true := by decide +kernel
theorem run_13_7 : run (deepOf 13) 13 (32*7) 32 = true := by decide +kernel

end AsIf.TrigSinc
