import AsIf.Math64.Source.Tan
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.TrigCore

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_tan_guess(%arg0: !d, %arg1: !d, %arg2: !w) -> (!d, !w) {
  %0:2 = func.call @asif_m64_sine_core(%arg0, %arg1, %arg2) : (!d, !d, !w) -> (!d, !d)
  %1:2 = func.call @asif_m64_dd_norm(%0#0, %0#1) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.xor %arg0, %2 : !d
  %4 = stablehlo.xor %arg1, %2 : !d
  %5 = stablehlo.constant dense<256> : !w
  %6 = stablehlo.subtract %5, %arg2 : !w
  %7:2 = func.call @asif_m64_sine_core(%3, %4, %6) : (!d, !d, !w) -> (!d, !d)
  %8:2 = func.call @asif_m64_dd_norm(%7#0, %7#1) : (!d, !d) -> (!d, !d)
  %9:2 = func.call @asif_m64_dd_div(%1#0, %1#1, %8#0, %8#1) : (!d, !d, !d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<65> : !w
  %11:2 = func.call @asif_m64_dd_near(%9#0, %9#1, %10) : (!d, !d, !w) -> (!d, !w)
  return %11#0, %11#1 : !d, !w
}
"#

end AsIf.TPU.HLO
