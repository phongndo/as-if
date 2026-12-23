import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 12`, blocks `64` to `127`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_12_2 : run (deepOf 12) 12 (32*2) 32 = true := by decide +kernel
theorem run_12_3 : run (deepOf 12) 12 (32*3) 32 = true := by decide +kernel

end AsIf.TrigSinc
