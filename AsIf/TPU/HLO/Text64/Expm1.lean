import AsIf.Math64.Source.Expm1
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Expm1Core
import AsIf.TPU.HLO.Text64.HyperNear
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_expm1_guess(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x4050000000000000> : !d
  %1 = func.call @soft_le(%0, %arg0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !w
  %3:2 = func.call @asif_m64_exp_far(%arg0, %2) : (!d, !w) -> (!d, !w)
  %4:2 = func.call @asif_m64_expm1_core(%arg0) : (!d) -> (!d, !d)
  %5 = stablehlo.constant dense<0> : !d
  %6 = func.call @soft_lt(%arg0, %5) : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x8000000000000000> : !d
  %8 = stablehlo.xor %4#0, %7 : !d
  %9 = stablehlo.select %6, %8, %4#0 : !b, !d
  %10 = func.call @soft_lt(%arg0, %5) : (!d, !d) -> !b
  %11 = stablehlo.xor %4#1, %7 : !d
  %12 = stablehlo.select %10, %11, %4#1 : !b, !d
  %13 = stablehlo.constant dense<65> : !w
  %14:2 = func.call @asif_m64_dd_near(%9, %12, %13) : (!d, !d, !w) -> (!d, !w)
  %15 = stablehlo.select %1, %3#0, %14#0 : !b, !d
  %16 = stablehlo.select %1, %3#1, %14#1 : !b, !w
  return %15, %16 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @as_if_expm1_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3c90000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x4043800000000000> : !d
  %7 = stablehlo.xor %6, %2 : !d
  %8 = func.call @soft_le(%7, %arg0) : (!d, !d) -> !b
  %9 = stablehlo.constant dense<0x40862e42fefa39ef> : !d
  %10 = func.call @soft_le(%arg0, %9) : (!d, !d) -> !b
  %11 = stablehlo.and %8, %10 : !b
  %12 = stablehlo.not %11 : !b
  %13 = stablehlo.constant dense<0> : !d
  %14 = func.call @soft_lt(%13, %arg0) : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %16 = func.call @soft_lt(%arg0, %13) : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %18 = stablehlo.xor %17, %2 : !d
  %19 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %20 = stablehlo.select %16, %18, %19 : !b, !d
  %21 = stablehlo.select %14, %15, %20 : !b, !d
  %22:2 = func.call @asif_m64_expm1_guess(%arg0) : (!d) -> (!d, !w)
  %23 = stablehlo.constant dense<0> : !w
  %24 = stablehlo.compare NE, %22#1, %23, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.or %3, %22#0 : !d
  %26 = stablehlo.constant dense<true> : !b
  %27 = stablehlo.constant dense<false> : !b
  %28 = stablehlo.select %24, %26, %27 : !b, !b
  %29 = stablehlo.select %12, %21, %25 : !b, !d
  %30 = stablehlo.select %12, %26, %28 : !b, !b
  %31 = stablehlo.select %5, %arg0, %29 : !b, !d
  %32 = stablehlo.select %5, %26, %30 : !b, !b
  return %32, %31 : !b, !d
}
"#

end AsIf.TPU.HLO
