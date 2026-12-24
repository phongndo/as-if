import AsIf.Math64.Source.Asin
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_asin_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %8 = stablehlo.or %3, %7 : !d
  %9 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %10 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %11 = func.call @soft_div(%9, %10) : (!d, !d) -> !d
  %12 = stablehlo.select %6, %8, %11 : !b, !d
  %13 = stablehlo.constant dense<0x3e50000000000000> : !d
  %14 = stablehlo.compare LT, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0> : !d
  %16:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %17 = stablehlo.constant dense<0> : !w
  %18:2 = func.call @asif_m64_atan_core(%1, %15, %16#0, %16#1, %17) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %19 = stablehlo.constant dense<67> : !w
  %20:2 = func.call @asif_m64_dd_near(%18#0, %18#1, %19) : (!d, !d, !w) -> (!d, !w)
  %21 = stablehlo.compare NE, %20#1, %17, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.or %3, %20#0 : !d
  %23 = stablehlo.constant dense<true> : !b
  %24 = stablehlo.constant dense<false> : !b
  %25 = stablehlo.select %21, %23, %24 : !b, !b
  %26 = stablehlo.select %14, %arg0, %22 : !b, !d
  %27 = stablehlo.select %14, %23, %25 : !b, !b
  %28 = stablehlo.select %5, %12, %26 : !b, !d
  %29 = stablehlo.select %5, %23, %27 : !b, !b
  return %29, %28 : !b, !d
}
"#

end AsIf.TPU.HLO
