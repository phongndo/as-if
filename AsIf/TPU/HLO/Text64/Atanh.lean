import AsIf.Math64.Source.Atanh
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.LogDd
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_atanh_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1:2 = func.call @asif_m64_fast_two_sum(%0, %arg0) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.xor %arg0, %2 : !d
  %4:2 = func.call @asif_m64_fast_two_sum(%0, %3) : (!d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_div(%1#0, %1#1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_log_dd(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %8 = func.call @soft_mul(%6#0, %7) : (!d, !d) -> !d
  %9 = func.call @soft_mul(%6#1, %7) : (!d, !d) -> !d
  return %8, %9 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_atanh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<0x4000000000000000> : !d
  %6 = stablehlo.xor %arg0, %5 : !d
  %7 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %8 = stablehlo.select %4, %6, %7 : !b, !d
  %9 = stablehlo.constant dense<0x3e40000000000000> : !d
  %10 = stablehlo.compare LT, %1, %9, UNSIGNED : (!d, !d) -> !b
  %11:2 = func.call @asif_m64_atanh_core(%1) : (!d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %13 = stablehlo.compare LT, %1, %12, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.constant dense<64> : !w
  %15 = stablehlo.constant dense<70> : !w
  %16 = stablehlo.select %13, %14, %15 : !b, !w
  %17:2 = func.call @asif_m64_dd_near(%11#0, %11#1, %16) : (!d, !d, !w) -> (!d, !w)
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare NE, %17#1, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.xor %arg0, %1 : !d
  %21 = stablehlo.or %20, %17#0 : !d
  %22 = stablehlo.constant dense<true> : !b
  %23 = stablehlo.constant dense<false> : !b
  %24 = stablehlo.select %19, %22, %23 : !b, !b
  %25 = stablehlo.select %10, %arg0, %21 : !b, !d
  %26 = stablehlo.select %10, %22, %24 : !b, !b
  %27 = stablehlo.select %3, %8, %25 : !b, !d
  %28 = stablehlo.select %3, %22, %26 : !b, !b
  return %28, %27 : !b, !d
}
"#

end AsIf.TPU.HLO
