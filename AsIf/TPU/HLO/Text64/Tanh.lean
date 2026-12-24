import AsIf.Math64.Source.Tanh
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Expm1Core
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_tanh_dd(%arg0: !d) -> (!d, !d) {
  %0 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %1:2 = func.call @asif_m64_expm1_core(%0) : (!d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x4000000000000000> : !d
  %3 = stablehlo.constant dense<0> : !d
  %4:2 = func.call @asif_m64_dd_add(%2, %3, %1#0, %1#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_div(%1#0, %1#1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  return %5#0, %5#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_tanh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3e40000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x4034000000000000> : !d
  %7 = func.call @soft_lt(%1, %6) : (!d, !d) -> !b
  %8 = stablehlo.not %7 : !b
  %9 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %10 = stablehlo.compare LT, %9, %1, UNSIGNED : (!d, !d) -> !b
  %11 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %12 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %13 = stablehlo.or %3, %12 : !d
  %14 = stablehlo.select %10, %11, %13 : !b, !d
  %15:2 = func.call @asif_m64_tanh_dd(%1) : (!d) -> (!d, !d)
  %16 = stablehlo.constant dense<65> : !w
  %17:2 = func.call @asif_m64_dd_near(%15#0, %15#1, %16) : (!d, !d, !w) -> (!d, !w)
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare NE, %17#1, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.or %3, %17#0 : !d
  %21 = stablehlo.constant dense<true> : !b
  %22 = stablehlo.constant dense<false> : !b
  %23 = stablehlo.select %19, %21, %22 : !b, !b
  %24 = stablehlo.select %8, %14, %20 : !b, !d
  %25 = stablehlo.select %8, %21, %23 : !b, !b
  %26 = stablehlo.select %5, %arg0, %24 : !b, !d
  %27 = stablehlo.select %5, %21, %25 : !b, !b
  return %27, %26 : !b, !d
}
"#

end AsIf.TPU.HLO
