import AsIf.Math64.Source.Asinh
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

hlo_lift Text64 r#"func.func private @asif_m64_asinh_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1 = stablehlo.constant dense<0> : !d
  %2:2 = func.call @asif_m64_two_prod(%arg0, %arg0) : (!d, !d) -> (!d, !d)
  %3:2 = func.call @asif_m64_dd_add(%0, %1, %2#0, %2#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4:2 = func.call @asif_m64_dd_sqrt(%3#0, %3#1) : (!d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_add(%arg0, %1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_log_dd(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  return %6#0, %6#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_asinh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e50000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x4270000000000000> : !d
  %8 = stablehlo.compare LT, %1, %7, UNSIGNED : (!d, !d) -> !b
  %9:2 = func.call @asif_m64_asinh_core(%1) : (!d) -> (!d, !d)
  %10:2 = func.call @asif_m64_ln_twice(%1) : (!d) -> (!d, !d)
  %11 = stablehlo.select %8, %9#0, %10#0 : !b, !d
  %12 = stablehlo.select %8, %9#1, %10#1 : !b, !d
  %13 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %14 = stablehlo.compare LT, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<64> : !w
  %16 = stablehlo.constant dense<70> : !w
  %17 = stablehlo.select %14, %15, %16 : !b, !w
  %18:2 = func.call @asif_m64_dd_near(%11, %12, %17) : (!d, !d, !w) -> (!d, !w)
  %19 = stablehlo.constant dense<0> : !w
  %20 = stablehlo.compare NE, %18#1, %19, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.xor %arg0, %1 : !d
  %22 = stablehlo.or %21, %18#0 : !d
  %23 = stablehlo.constant dense<true> : !b
  %24 = stablehlo.constant dense<false> : !b
  %25 = stablehlo.select %20, %23, %24 : !b, !b
  %26 = stablehlo.select %6, %arg0, %22 : !b, !d
  %27 = stablehlo.select %6, %23, %25 : !b, !b
  %28 = stablehlo.select %3, %4, %26 : !b, !d
  %29 = stablehlo.select %3, %23, %27 : !b, !b
  return %29, %28 : !b, !d
}
"#

end AsIf.TPU.HLO
