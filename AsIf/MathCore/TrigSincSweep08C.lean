import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 8`, blocks `128` to `191`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_8_4 : run (deepOf 8) 8 (32*4) 32 = true := by decide +kernel
theorem run_8_5 : run (deepOf 8) 8 (32*5) 32 = true := by decide +kernel

end AsIf.TrigSinc
