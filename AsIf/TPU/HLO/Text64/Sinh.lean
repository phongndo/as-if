import AsIf.Math64.Source.Sinh
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Expm1Core
import AsIf.TPU.HLO.Text64.HyperNear
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_sinh_dd(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_expm1_core(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %2 = stablehlo.constant dense<0> : !d
  %3:2 = func.call @asif_m64_dd_add(%1, %2, %0#0, %0#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4:2 = func.call @asif_m64_dd_div(%0#0, %0#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_add(%0#0, %0#1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  %6 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %7 = func.call @soft_mul(%5#0, %6) : (!d, !d) -> !d
  %8 = func.call @soft_mul(%5#1, %6) : (!d, !d) -> !d
  return %7, %8 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_sinh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3e50000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x408633ce8fb9f87d> : !d
  %7 = stablehlo.compare LT, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %9 = stablehlo.compare LT, %8, %1, UNSIGNED : (!d, !d) -> !b
  %10 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %11 = stablehlo.or %3, %8 : !d
  %12 = stablehlo.select %9, %10, %11 : !b, !d
  %13 = stablehlo.constant dense<0x4044000000000000> : !d
  %14 = func.call @soft_lt(%1, %13) : (!d, !d) -> !b
  %15:2 = func.call @asif_m64_sinh_dd(%1) : (!d) -> (!d, !d)
  %16 = stablehlo.constant dense<65> : !w
  %17:2 = func.call @asif_m64_dd_near(%15#0, %15#1, %16) : (!d, !d, !w) -> (!d, !w)
  %18 = stablehlo.constant dense<1> : !w
  %19:2 = func.call @asif_m64_exp_far(%1, %18) : (!d, !w) -> (!d, !w)
  %20 = stablehlo.select %14, %17#0, %19#0 : !b, !d
  %21 = stablehlo.select %14, %17#1, %19#1 : !b, !w
  %22 = stablehlo.constant dense<0> : !w
  %23 = stablehlo.compare NE, %21, %22, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.or %3, %20 : !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.constant dense<false> : !b
  %27 = stablehlo.select %23, %25, %26 : !b, !b
  %28 = stablehlo.select %7, %12, %24 : !b, !d
  %29 = stablehlo.select %7, %25, %27 : !b, !b
  %30 = stablehlo.select %5, %arg0, %28 : !b, !d
  %31 = stablehlo.select %5, %25, %29 : !b, !b
  return %31, %30 : !b, !d
}
"#

end AsIf.TPU.HLO
