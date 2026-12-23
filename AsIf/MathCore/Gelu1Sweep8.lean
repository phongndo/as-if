import AsIf.MathCore.Gelu1Runs

namespace AsIf.Gelu
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_clear26 : tailClear 26 = true := by decide +kernel

end AsIf.Gelu
