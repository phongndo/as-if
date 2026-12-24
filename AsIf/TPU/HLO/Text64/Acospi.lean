import AsIf.Math64.Source.Acospi
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_acospi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<63> : !d
  %3 = stablehlo.shift_right_logical %arg0, %2 : !d
  %4 = stablehlo.convert %3 : (!d) -> !w
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare LE, %5, %1, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.compare EQ, %1, %5, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare NE, %4, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0> : !d
  %11 = stablehlo.select %9, %5, %10 : !b, !d
  %12 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %13 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %14 = func.call @soft_div(%12, %13) : (!d, !d) -> !d
  %15 = stablehlo.select %7, %11, %14 : !b, !d
  %16 = stablehlo.constant dense<0x3c80000000000000> : !d
  %17 = stablehlo.compare LT, %1, %16, UNSIGNED : (!d, !d) -> !b
  %18 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %19:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %20:2 = func.call @asif_m64_atan_core(%19#0, %19#1, %1, %10, %4) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %21:2 = func.call @asif_m64_atan_half_turns(%20#0, %20#1) : (!d, !d) -> (!d, !d)
  %22 = stablehlo.constant dense<67> : !w
  %23:2 = func.call @asif_m64_dd_near(%21#0, %21#1, %22) : (!d, !d, !w) -> (!d, !w)
  %24 = stablehlo.compare NE, %23#1, %8, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.constant dense<false> : !b
  %27 = stablehlo.select %24, %25, %26 : !b, !b
  %28 = stablehlo.select %17, %18, %23#0 : !b, !d
  %29 = stablehlo.select %17, %25, %27 : !b, !b
  %30 = stablehlo.select %6, %15, %28 : !b, !d
  %31 = stablehlo.select %6, %25, %29 : !b, !b
  return %31, %30 : !b, !d
}
"#

end AsIf.TPU.HLO
