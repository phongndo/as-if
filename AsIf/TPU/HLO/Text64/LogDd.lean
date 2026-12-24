import AsIf.Math64.Source.LogDd
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_log_dd(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0xfffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x10000000000000> : !d
  %3 = stablehlo.add %1, %2 : !d
  %4 = stablehlo.constant dense<52> : !d
  %5 = stablehlo.shift_right_logical %arg0, %4 : !d
  %6 = stablehlo.constant dense<51> : !d
  %7 = stablehlo.add %5, %6 : !d
  %8:2 = func.call @asif_m64_ln(%3, %7) : (!d, !d) -> (!d, !d)
  %9 = func.call @soft_div(%arg1, %arg0) : (!d, !d) -> !d
  %10 = func.call @soft_add(%8#1, %9) : (!d, !d) -> !d
  %11:2 = func.call @asif_m64_fast_two_sum(%8#0, %10) : (!d, !d) -> (!d, !d)
  return %11#0, %11#1 : !d, !d
}
"#

end AsIf.TPU.HLO
