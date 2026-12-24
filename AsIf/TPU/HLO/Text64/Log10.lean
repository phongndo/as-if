import AsIf.Math64.Source.Log10
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.LogRound
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_log10_cr_0(%arg0: !d) -> (!b, !d) {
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
  %10 = stablehlo.constant dense<0x3fdbcb7b1526e50e> : !d
  %11:2 = func.call @asif_m64_two_prod(%9#0, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3c695355baaafad3> : !d
  %13 = func.call @soft_fma(%9#1, %10, %11#1) : (!d, !d, !d) -> !d
  %14 = func.call @soft_fma(%9#0, %12, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %16 = stablehlo.and %11#0, %15 : !d
  %17 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %18 = func.call @soft_mul(%16, %17) : (!d, !d) -> !d
  %19 = stablehlo.constant dense<0x3b80000000000000> : !d
  %20 = func.call @soft_lt(%19, %18) : (!d, !d) -> !b
  %21 = stablehlo.select %20, %19, %18 : !b, !d
  %22 = func.call @soft_sub(%14, %21) : (!d, !d) -> !d
  %23 = func.call @soft_add(%11#0, %22) : (!d, !d) -> !d
  %24 = func.call @soft_add(%14, %21) : (!d, !d) -> !d
  %25 = func.call @soft_add(%11#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_eq(%23, %25) : (!d, !d) -> !b
  %27 = stablehlo.constant dense<0x280000000000000> : !d
  %28 = stablehlo.constant dense<3> : !w
  %29:2 = func.call @asif_m64_log_exact_0(%11#0, %14, %8#0, %8#1, %27, %28) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %30 = stablehlo.select %26, %23, %29#1 : !b, !d
  %31 = stablehlo.constant dense<true> : !b
  %32 = stablehlo.select %26, %31, %29#0 : !b, !b
  %33 = stablehlo.select %6, %7, %30 : !b, !d
  %34 = stablehlo.select %6, %31, %32 : !b, !b
  %35 = stablehlo.select %3, %4, %33 : !b, !d
  %36 = stablehlo.select %3, %31, %34 : !b, !b
  return %36, %35 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_log10_cr_1(%arg0: !d) -> (!b, !d) {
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
  %10 = stablehlo.constant dense<0x3fdbcb7b1526e50e> : !d
  %11:2 = func.call @asif_m64_two_prod(%9#0, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3c695355baaafad3> : !d
  %13 = func.call @soft_fma(%9#1, %10, %11#1) : (!d, !d, !d) -> !d
  %14 = func.call @soft_fma(%9#0, %12, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %16 = stablehlo.and %11#0, %15 : !d
  %17 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %18 = func.call @soft_mul(%16, %17) : (!d, !d) -> !d
  %19 = stablehlo.constant dense<0x3b80000000000000> : !d
  %20 = func.call @soft_lt(%19, %18) : (!d, !d) -> !b
  %21 = stablehlo.select %20, %19, %18 : !b, !d
  %22 = func.call @soft_sub(%14, %21) : (!d, !d) -> !d
  %23 = func.call @soft_add(%11#0, %22) : (!d, !d) -> !d
  %24 = func.call @soft_add(%14, %21) : (!d, !d) -> !d
  %25 = func.call @soft_add(%11#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_eq(%23, %25) : (!d, !d) -> !b
  %27 = stablehlo.constant dense<0x280000000000000> : !d
  %28 = stablehlo.constant dense<3> : !w
  %29:2 = func.call @asif_m64_log_exact_1(%11#0, %14, %8#0, %8#1, %27, %28) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %30 = stablehlo.select %26, %23, %29#1 : !b, !d
  %31 = stablehlo.constant dense<true> : !b
  %32 = stablehlo.select %26, %31, %29#0 : !b, !b
  %33 = stablehlo.select %6, %7, %30 : !b, !d
  %34 = stablehlo.select %6, %31, %32 : !b, !b
  %35 = stablehlo.select %3, %4, %33 : !b, !d
  %36 = stablehlo.select %3, %31, %34 : !b, !b
  return %36, %35 : !b, !d
}
"#

end AsIf.TPU.HLO
