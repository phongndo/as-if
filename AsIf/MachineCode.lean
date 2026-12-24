import AsIf.Machine.Example
import AsIf.AArch64.Math64.CbrtPublic
import AsIf.AArch64.Math64.Div128
import AsIf.AArch64.Math64.Round
import AsIf.AArch64.Math64.Rsqrt
import AsIf.X86.Math64.CbrtPublic
import AsIf.X86.Math64.Div128
import AsIf.X86.Math64.Round
import AsIf.X86.Math64.Rsqrt

/-!
Theorems on the bytes of compiled functions. A function is done when `X86.Machine64` and
`AArch64.Machine64` have a theorem for it, and `real/AsIfReal/Machine` joins that with the
theorem on real numbers.
-/
