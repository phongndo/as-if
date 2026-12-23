import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 12`, blocks `128` to `191`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_12_4 : run (deepOf 12) 12 (32*4) 32 = true := by decide +kernel
theorem run_12_5 : run (deepOf 12) 12 (32*5) 32 = true := by decide +kernel

end AsIf.TrigSinc
