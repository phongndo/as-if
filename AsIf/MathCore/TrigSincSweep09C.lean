import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 9`, blocks `128` to `191`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_9_4 : run (deepOf 9) 9 (32*4) 32 = true := by decide +kernel
theorem run_9_5 : run (deepOf 9) 9 (32*5) 32 = true := by decide +kernel

end AsIf.TrigSinc
