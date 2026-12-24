import AsIf.Math64.Source.Log2
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.LogRound
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_log2_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0x10000000000000> : !d
  %7 = stablehlo.compare EQ, %5#0, %6, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<1074> : !d
  %9 = stablehlo.subtract %5#1, %8 : !d
  %10 = func.call @soft_of_i64(%9) : (!d) -> !d
  %11:2 = func.call @asif_m64_ln(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3ff71547652b82fe> : !d
  %13:2 = func.call @asif_m64_two_prod(%11#0, %12) : (!d, !d) -> (!d, !d)
  %14 = stablehlo.constant dense<0x3c7777d0ffda0d24> : !d
  %15 = func.call @soft_fma(%11#1, %12, %13#1) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%11#0, %14, %15) : (!d, !d, !d) -> !d
  %17 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %18 = stablehlo.and %13#0, %17 : !d
  %19 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %20 = func.call @soft_mul(%18, %19) : (!d, !d) -> !d
  %21 = stablehlo.constant dense<0x3b90000000000000> : !d
  %22 = func.call @soft_lt(%21, %20) : (!d, !d) -> !b
  %23 = stablehlo.select %22, %21, %20 : !b, !d
  %24 = func.call @soft_sub(%16, %23) : (!d, !d) -> !d
  %25 = func.call @soft_add(%13#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_add(%16, %23) : (!d, !d) -> !d
  %27 = func.call @soft_add(%13#0, %26) : (!d, !d) -> !d
  %28 = func.call @soft_eq(%25, %27) : (!d, !d) -> !b
  %29 = stablehlo.constant dense<0x200000000000000> : !d
  %30 = stablehlo.constant dense<1> : !w
  %31:2 = func.call @asif_m64_log_exact_0(%13#0, %16, %5#0, %5#1, %29, %30) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %32 = stablehlo.select %28, %25, %31#1 : !b, !d
  %33 = stablehlo.constant dense<true> : !b
  %34 = stablehlo.select %28, %33, %31#0 : !b, !b
  %35 = stablehlo.select %7, %10, %32 : !b, !d
  %36 = stablehlo.select %7, %33, %34 : !b, !b
  %37 = stablehlo.select %3, %4, %35 : !b, !d
  %38 = stablehlo.select %3, %33, %36 : !b, !b
  return %38, %37 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_log2_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0x10000000000000> : !d
  %7 = stablehlo.compare EQ, %5#0, %6, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<1074> : !d
  %9 = stablehlo.subtract %5#1, %8 : !d
  %10 = func.call @soft_of_i64(%9) : (!d) -> !d
  %11:2 = func.call @asif_m64_ln(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3ff71547652b82fe> : !d
  %13:2 = func.call @asif_m64_two_prod(%11#0, %12) : (!d, !d) -> (!d, !d)
  %14 = stablehlo.constant dense<0x3c7777d0ffda0d24> : !d
  %15 = func.call @soft_fma(%11#1, %12, %13#1) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%11#0, %14, %15) : (!d, !d, !d) -> !d
  %17 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %18 = stablehlo.and %13#0, %17 : !d
  %19 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %20 = func.call @soft_mul(%18, %19) : (!d, !d) -> !d
  %21 = stablehlo.constant dense<0x3b90000000000000> : !d
  %22 = func.call @soft_lt(%21, %20) : (!d, !d) -> !b
  %23 = stablehlo.select %22, %21, %20 : !b, !d
  %24 = func.call @soft_sub(%16, %23) : (!d, !d) -> !d
  %25 = func.call @soft_add(%13#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_add(%16, %23) : (!d, !d) -> !d
  %27 = func.call @soft_add(%13#0, %26) : (!d, !d) -> !d
  %28 = func.call @soft_eq(%25, %27) : (!d, !d) -> !b
  %29 = stablehlo.constant dense<0x200000000000000> : !d
  %30 = stablehlo.constant dense<1> : !w
  %31:2 = func.call @asif_m64_log_exact_1(%13#0, %16, %5#0, %5#1, %29, %30) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %32 = stablehlo.select %28, %25, %31#1 : !b, !d
  %33 = stablehlo.constant dense<true> : !b
  %34 = stablehlo.select %28, %33, %31#0 : !b, !b
  %35 = stablehlo.select %7, %10, %32 : !b, !d
  %36 = stablehlo.select %7, %33, %34 : !b, !b
  %37 = stablehlo.select %3, %4, %35 : !b, !d
  %38 = stablehlo.select %3, %33, %36 : !b, !b
  return %38, %37 : !b, !d
}
"#

end AsIf.TPU.HLO
