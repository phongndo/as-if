import AsIf.Math64.Source.Acosh
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.ArcCore
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.LogDd
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_acosh_special(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %4 = stablehlo.compare EQ, %arg0, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %6 = stablehlo.select %4, %arg0, %5 : !b, !d
  %7 = stablehlo.select %1, %2, %6 : !b, !d
  return %7 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_acosh_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1:2 = func.call @asif_m64_two_sum(%arg0, %0) : (!d, !d) -> (!d, !d)
  %2 = func.call @soft_sub(%arg0, %0) : (!d, !d) -> !d
  %3:2 = func.call @asif_m64_dd_mul_d(%1#0, %1#1, %2) : (!d, !d, !d) -> (!d, !d)
  %4 = stablehlo.constant dense<0> : !d
  %5:2 = func.call @asif_m64_dd_sqrt(%3#0, %3#1) : (!d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_dd_add(%arg0, %4, %5#0, %5#1) : (!d, !d, !d, !d) -> (!d, !d)
  %7:2 = func.call @asif_m64_log_dd(%6#0, %6#1) : (!d, !d) -> (!d, !d)
  return %7#0, %7#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_acosh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x3fffffffffffffff> : !d
  %1 = stablehlo.constant dense<0x3ff0000000000001> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_acosh_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x4270000000000000> : !d
  %6 = stablehlo.compare LT, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7:2 = func.call @asif_m64_acosh_core(%arg0) : (!d) -> (!d, !d)
  %8:2 = func.call @asif_m64_ln_twice(%arg0) : (!d) -> (!d, !d)
  %9 = stablehlo.select %6, %7#0, %8#0 : !b, !d
  %10 = stablehlo.select %6, %7#1, %8#1 : !b, !d
  %11 = stablehlo.constant dense<0x3ff2000000000000> : !d
  %12 = stablehlo.compare LT, %arg0, %11, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.constant dense<64> : !w
  %14 = stablehlo.constant dense<70> : !w
  %15 = stablehlo.select %12, %13, %14 : !b, !w
  %16:2 = func.call @asif_m64_dd_near(%9, %10, %15) : (!d, !d, !w) -> (!d, !w)
  %17 = stablehlo.constant dense<0> : !w
  %18 = stablehlo.compare NE, %16#1, %17, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.constant dense<true> : !b
  %20 = stablehlo.constant dense<false> : !b
  %21 = stablehlo.select %18, %19, %20 : !b, !b
  %22 = stablehlo.select %3, %4, %16#0 : !b, !d
  %23 = stablehlo.select %3, %19, %21 : !b, !b
  return %23, %22 : !b, !d
}
"#

end AsIf.TPU.HLO
