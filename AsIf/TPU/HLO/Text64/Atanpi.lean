import AsIf.Math64.Source.Atanpi
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_atanpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x4370000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %7 = stablehlo.compare LT, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %9 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %10 = stablehlo.or %3, %9 : !d
  %11 = stablehlo.select %7, %8, %10 : !b, !d
  %12 = stablehlo.constant dense<0> : !d
  %13 = stablehlo.compare EQ, %1, %12, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %17 = stablehlo.or %3, %16 : !d
  %18 = stablehlo.constant dense<0x3db0000000000000> : !d
  %19 = stablehlo.compare LT, %1, %18, UNSIGNED : (!d, !d) -> !b
  %20:2 = func.call @asif_m64_atanpi_tiny(%1) : (!d) -> (!d, !w)
  %21:2 = func.call @asif_m64_atan_word(%1) : (!d) -> (!d, !d)
  %22:2 = func.call @asif_m64_atan_half_turns(%21#0, %21#1) : (!d, !d) -> (!d, !d)
  %23 = stablehlo.constant dense<67> : !w
  %24:2 = func.call @asif_m64_dd_near(%22#0, %22#1, %23) : (!d, !d, !w) -> (!d, !w)
  %25 = stablehlo.select %19, %20#0, %24#0 : !b, !d
  %26 = stablehlo.select %19, %20#1, %24#1 : !b, !w
  %27 = stablehlo.constant dense<0> : !w
  %28 = stablehlo.compare NE, %26, %27, UNSIGNED : (!w, !w) -> !b
  %29 = stablehlo.or %3, %25 : !d
  %30 = stablehlo.constant dense<true> : !b
  %31 = stablehlo.constant dense<false> : !b
  %32 = stablehlo.select %28, %30, %31 : !b, !b
  %33 = stablehlo.select %15, %17, %29 : !b, !d
  %34 = stablehlo.select %15, %30, %32 : !b, !b
  %35 = stablehlo.select %13, %arg0, %33 : !b, !d
  %36 = stablehlo.select %13, %30, %34 : !b, !b
  %37 = stablehlo.select %5, %11, %35 : !b, !d
  %38 = stablehlo.select %5, %30, %36 : !b, !b
  return %38, %37 : !b, !d
}
"#

end AsIf.TPU.HLO
