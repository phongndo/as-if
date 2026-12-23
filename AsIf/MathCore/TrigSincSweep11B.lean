import AsIf.MathCore.TrigSincPack
import AsIf.MathCore.TrigSincTable

/-! The runs of the `sincf` sweep in the binade `t = 11`, blocks `64` to `127`. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem run_11_2 : run (deepOf 11) 11 (32*2) 32 = true := by decide +kernel
theorem run_11_3 : run (deepOf 11) 11 (32*3) 32 = true := by decide +kernel

end AsIf.TrigSinc
