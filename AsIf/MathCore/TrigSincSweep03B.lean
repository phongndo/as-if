import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 3`, blocks `64` to `127`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_3_2 : run (deepOf 3) 3 (32*2) 32 = true := by decide +kernel
theorem run_3_3 : run (deepOf 3) 3 (32*3) 32 = true := by decide +kernel

end AsIf.TrigSinc
