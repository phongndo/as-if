import AsIf.Math64.Source.Asinpi
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_asinpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %8 = stablehlo.or %3, %7 : !d
  %9 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %10 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %11 = func.call @soft_div(%9, %10) : (!d, !d) -> !d
  %12 = stablehlo.select %6, %8, %11 : !b, !d
  %13 = stablehlo.constant dense<0> : !d
  %14 = stablehlo.compare EQ, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0x3db0000000000000> : !d
  %16 = stablehlo.compare LT, %1, %15, UNSIGNED : (!d, !d) -> !b
  %17:2 = func.call @asif_m64_atanpi_tiny(%1) : (!d) -> (!d, !w)
  %18:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %19 = stablehlo.constant dense<0> : !w
  %20:2 = func.call @asif_m64_atan_core(%1, %13, %18#0, %18#1, %19) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %21:2 = func.call @asif_m64_atan_half_turns(%20#0, %20#1) : (!d, !d) -> (!d, !d)
  %22 = stablehlo.constant dense<67> : !w
  %23:2 = func.call @asif_m64_dd_near(%21#0, %21#1, %22) : (!d, !d, !w) -> (!d, !w)
  %24 = stablehlo.select %16, %17#0, %23#0 : !b, !d
  %25 = stablehlo.select %16, %17#1, %23#1 : !b, !w
  %26 = stablehlo.compare NE, %25, %19, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.or %3, %24 : !d
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %26, %28, %29 : !b, !b
  %31 = stablehlo.select %14, %arg0, %27 : !b, !d
  %32 = stablehlo.select %14, %28, %30 : !b, !b
  %33 = stablehlo.select %5, %12, %31 : !b, !d
  %34 = stablehlo.select %5, %28, %32 : !b, !b
  return %34, %33 : !b, !d
}
"#

end AsIf.TPU.HLO
