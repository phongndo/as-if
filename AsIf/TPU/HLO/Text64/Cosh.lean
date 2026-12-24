import AsIf.Math64.Source.Cosh
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Expm1Core
import AsIf.TPU.HLO.Text64.HyperNear
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_cosh_dd(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_exp_dd(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %2 = stablehlo.constant dense<0> : !d
  %3:2 = func.call @asif_m64_dd_div(%1, %2, %0#0, %0#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4:2 = func.call @asif_m64_dd_add(%0#0, %0#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %6 = func.call @soft_mul(%4#0, %5) : (!d, !d) -> !d
  %7 = func.call @soft_mul(%4#1, %5) : (!d, !d) -> !d
  return %6, %7 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_cosh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3e40000000000000> : !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = stablehlo.constant dense<0x408633ce8fb9f87d> : !d
  %6 = stablehlo.compare LT, %5, %1, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %8 = stablehlo.compare LT, %7, %1, UNSIGNED : (!d, !d) -> !b
  %9 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %10 = stablehlo.select %8, %9, %7 : !b, !d
  %11 = stablehlo.constant dense<0x4044000000000000> : !d
  %12 = func.call @soft_lt(%1, %11) : (!d, !d) -> !b
  %13:2 = func.call @asif_m64_cosh_dd(%1) : (!d) -> (!d, !d)
  %14 = stablehlo.constant dense<69> : !w
  %15:2 = func.call @asif_m64_dd_near(%13#0, %13#1, %14) : (!d, !d, !w) -> (!d, !w)
  %16 = stablehlo.constant dense<1> : !w
  %17:2 = func.call @asif_m64_exp_far(%1, %16) : (!d, !w) -> (!d, !w)
  %18 = stablehlo.select %12, %15#0, %17#0 : !b, !d
  %19 = stablehlo.select %12, %15#1, %17#1 : !b, !w
  %20 = stablehlo.constant dense<0> : !w
  %21 = stablehlo.compare NE, %19, %20, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.constant dense<true> : !b
  %23 = stablehlo.constant dense<false> : !b
  %24 = stablehlo.select %21, %22, %23 : !b, !b
  %25 = stablehlo.select %6, %10, %18 : !b, !d
  %26 = stablehlo.select %6, %22, %24 : !b, !b
  %27 = stablehlo.select %3, %4, %25 : !b, !d
  %28 = stablehlo.select %3, %22, %26 : !b, !b
  return %28, %27 : !b, !d
}
"#

end AsIf.TPU.HLO
