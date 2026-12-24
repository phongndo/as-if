import AsIf.Math64.Source.Acos
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_acos_cr_0(%arg0: !d) -> (!b, !d) {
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
  %10 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %11 = stablehlo.constant dense<0> : !d
  %12 = stablehlo.select %9, %10, %11 : !b, !d
  %13 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %14 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %15 = func.call @soft_div(%13, %14) : (!d, !d) -> !d
  %16 = stablehlo.select %7, %12, %15 : !b, !d
  %17 = stablehlo.compare NE, %4, %8, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.constant dense<0x3c80000000000000> : !d
  %19 = stablehlo.constant dense<0x3ca0000000000000> : !d
  %20 = stablehlo.select %17, %18, %19 : !b, !d
  %21 = stablehlo.compare LT, %1, %20, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %23:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %24:2 = func.call @asif_m64_atan_core(%23#0, %23#1, %1, %11, %4) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %25 = stablehlo.constant dense<67> : !w
  %26:2 = func.call @asif_m64_dd_near(%24#0, %24#1, %25) : (!d, !d, !w) -> (!d, !w)
  %27 = stablehlo.compare NE, %26#1, %8, UNSIGNED : (!w, !w) -> !b
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %27, %28, %29 : !b, !b
  %31 = stablehlo.select %21, %22, %26#0 : !b, !d
  %32 = stablehlo.select %21, %28, %30 : !b, !b
  %33 = stablehlo.select %6, %16, %31 : !b, !d
  %34 = stablehlo.select %6, %28, %32 : !b, !b
  return %34, %33 : !b, !d
}
"#

end AsIf.TPU.HLO
