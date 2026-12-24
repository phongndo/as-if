import AsIf.Math64.Source.DdRound
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Round
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_dd_code(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!d, !w) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  %1:3 = func.call @asif_m64_to_fix(%0#0, %0#1) : (!d, !d) -> (!d, !d, !w)
  %2 = stablehlo.convert %arg3 : (!w) -> !d
  %3:2 = func.call @u128_shr(%1#0, %1#1, %2) : (!d, !d, !d) -> (!d, !d)
  %4:2 = func.call @u128_sub(%1#0, %1#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.add %1#2, %arg2 : !w
  %6 = func.call @asif_m64_nearest(%4#0, %4#1, %5) : (!d, !d, !w) -> !d
  %7:2 = func.call @u128_add(%1#0, %1#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.add %1#2, %arg2 : !w
  %9 = func.call @asif_m64_nearest(%7#0, %7#1, %8) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.constant dense<1> : !w
  %12 = stablehlo.constant dense<0> : !w
  %13 = stablehlo.select %10, %11, %12 : !b, !w
  return %6, %13 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_dd_near(%arg0: !d, %arg1: !d, %arg2: !w) -> (!d, !w) {
  %0 = stablehlo.constant dense<1023> : !w
  %1 = stablehlo.subtract %0, %arg2 : !w
  %2 = stablehlo.convert %1 : (!w) -> !d
  %3 = stablehlo.constant dense<52> : !d
  %4 = stablehlo.shift_left %2, %3 : !d
  %5 = func.call @soft_mul(%arg0, %4) : (!d, !d) -> !d
  %6 = func.call @soft_add(%arg1, %5) : (!d, !d) -> !d
  %7 = func.call @soft_add(%arg0, %6) : (!d, !d) -> !d
  %8 = func.call @soft_sub(%arg1, %5) : (!d, !d) -> !d
  %9 = func.call @soft_add(%arg0, %8) : (!d, !d) -> !d
  %10 = func.call @soft_eq(%7, %9) : (!d, !d) -> !b
  %11 = stablehlo.constant dense<1> : !w
  %12 = stablehlo.constant dense<0> : !w
  %13:2 = func.call @asif_m64_dd_code(%arg0, %arg1, %12, %arg2) : (!d, !d, !w, !w) -> (!d, !w)
  %14 = stablehlo.select %10, %7, %13#0 : !b, !d
  %15 = stablehlo.select %10, %11, %13#1 : !b, !w
  return %14, %15 : !d, !w
}
"#

end AsIf.TPU.HLO
