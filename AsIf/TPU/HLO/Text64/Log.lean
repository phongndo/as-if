import AsIf.Math64.Source.Log
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.LogRound
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_log_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !d
  %8:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %9:2 = func.call @asif_m64_ln(%8#0, %8#1) : (!d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %11 = stablehlo.and %9#0, %10 : !d
  %12 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %13 = func.call @soft_mul(%11, %12) : (!d, !d) -> !d
  %14 = stablehlo.constant dense<0x3b80000000000000> : !d
  %15 = func.call @soft_lt(%14, %13) : (!d, !d) -> !b
  %16 = stablehlo.select %15, %14, %13 : !b, !d
  %17 = func.call @soft_sub(%9#1, %16) : (!d, !d) -> !d
  %18 = func.call @soft_add(%9#0, %17) : (!d, !d) -> !d
  %19 = func.call @soft_add(%9#1, %16) : (!d, !d) -> !d
  %20 = func.call @soft_add(%9#0, %19) : (!d, !d) -> !d
  %21 = func.call @soft_eq(%18, %20) : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0> : !w
  %23:2 = func.call @asif_m64_log_exact_0(%9#0, %9#1, %8#0, %8#1, %7, %22) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %24 = stablehlo.select %21, %18, %23#1 : !b, !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.select %21, %25, %23#0 : !b, !b
  %27 = stablehlo.select %6, %7, %24 : !b, !d
  %28 = stablehlo.select %6, %25, %26 : !b, !b
  %29 = stablehlo.select %3, %4, %27 : !b, !d
  %30 = stablehlo.select %3, %25, %28 : !b, !b
  return %30, %29 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_log_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !d
  %8:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %9:2 = func.call @asif_m64_ln(%8#0, %8#1) : (!d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %11 = stablehlo.and %9#0, %10 : !d
  %12 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %13 = func.call @soft_mul(%11, %12) : (!d, !d) -> !d
  %14 = stablehlo.constant dense<0x3b80000000000000> : !d
  %15 = func.call @soft_lt(%14, %13) : (!d, !d) -> !b
  %16 = stablehlo.select %15, %14, %13 : !b, !d
  %17 = func.call @soft_sub(%9#1, %16) : (!d, !d) -> !d
  %18 = func.call @soft_add(%9#0, %17) : (!d, !d) -> !d
  %19 = func.call @soft_add(%9#1, %16) : (!d, !d) -> !d
  %20 = func.call @soft_add(%9#0, %19) : (!d, !d) -> !d
  %21 = func.call @soft_eq(%18, %20) : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0> : !w
  %23:2 = func.call @asif_m64_log_exact_1(%9#0, %9#1, %8#0, %8#1, %7, %22) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %24 = stablehlo.select %21, %18, %23#1 : !b, !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.select %21, %25, %23#0 : !b, !b
  %27 = stablehlo.select %6, %7, %24 : !b, !d
  %28 = stablehlo.select %6, %25, %26 : !b, !b
  %29 = stablehlo.select %3, %4, %27 : !b, !d
  %30 = stablehlo.select %3, %25, %28 : !b, !b
  return %30, %29 : !b, !d
}
"#

end AsIf.TPU.HLO
