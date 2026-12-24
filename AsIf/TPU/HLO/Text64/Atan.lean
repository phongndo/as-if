import AsIf.Math64.Source.Atan
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_atan_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x4370000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %7 = stablehlo.compare LT, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %9 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %10 = stablehlo.or %3, %9 : !d
  %11 = stablehlo.select %7, %8, %10 : !b, !d
  %12 = stablehlo.constant dense<0x3e40000000000000> : !d
  %13 = stablehlo.compare LT, %1, %12, UNSIGNED : (!d, !d) -> !b
  %14:2 = func.call @asif_m64_atan_word(%1) : (!d) -> (!d, !d)
  %15 = stablehlo.constant dense<67> : !w
  %16:2 = func.call @asif_m64_dd_near(%14#0, %14#1, %15) : (!d, !d, !w) -> (!d, !w)
  %17 = stablehlo.constant dense<0> : !w
  %18 = stablehlo.compare NE, %16#1, %17, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.or %3, %16#0 : !d
  %20 = stablehlo.constant dense<true> : !b
  %21 = stablehlo.constant dense<false> : !b
  %22 = stablehlo.select %18, %20, %21 : !b, !b
  %23 = stablehlo.select %13, %arg0, %19 : !b, !d
  %24 = stablehlo.select %13, %20, %22 : !b, !b
  %25 = stablehlo.select %5, %11, %23 : !b, !d
  %26 = stablehlo.select %5, %20, %24 : !b, !b
  return %26, %25 : !b, !d
}
"#

end AsIf.TPU.HLO
