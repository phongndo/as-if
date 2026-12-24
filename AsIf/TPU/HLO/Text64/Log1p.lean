import AsIf.Math64.Source.Log1p
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.LogDd
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_log1p_ratio(%arg0: !d) -> (!d, !d) {
  %0 = func.call @soft_mul(%arg0, %arg0) : (!d, !d) -> !d
  %1 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %2 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %3 = func.call @soft_mul(%arg0, %2) : (!d, !d) -> !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6:2 = func.call @asif_m64_fast_two_sum(%1, %5) : (!d, !d) -> (!d, !d)
  %7 = func.call @asif_m64_ln_tail(%arg0, %0) : (!d, !d) -> !d
  %8 = func.call @soft_fma(%0, %7, %6#1) : (!d, !d, !d) -> !d
  return %6#0, %8 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_log1p_dd(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3f80000000000000> : !d
  %3 = func.call @soft_lt(%1, %2) : (!d, !d) -> !b
  %4:2 = func.call @asif_m64_log1p_ratio(%arg0) : (!d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_mul_d(%4#0, %4#1, %arg0) : (!d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_dd_norm(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<0x71f0000000000000> : !d
  %8 = func.call @soft_le(%7, %arg0) : (!d, !d) -> !b
  %9:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %10:2 = func.call @asif_m64_ln(%9#0, %9#1) : (!d, !d) -> (!d, !d)
  %11 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %12:2 = func.call @asif_m64_two_sum(%11, %arg0) : (!d, !d) -> (!d, !d)
  %13:2 = func.call @asif_m64_log_dd(%12#0, %12#1) : (!d, !d) -> (!d, !d)
  %14 = stablehlo.select %8, %10#0, %13#0 : !b, !d
  %15 = stablehlo.select %8, %10#1, %13#1 : !b, !d
  %16 = stablehlo.select %3, %6#0, %14 : !b, !d
  %17 = stablehlo.select %3, %6#1, %15 : !b, !d
  return %16, %17 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_log1p_guess(%arg0: !d) -> (!d, !w) {
  %0:2 = func.call @asif_m64_log1p_dd(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0> : !d
  %2 = func.call @soft_lt(%arg0, %1) : (!d, !d) -> !b
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.xor %0#0, %3 : !d
  %5 = stablehlo.select %2, %4, %0#0 : !b, !d
  %6 = func.call @soft_lt(%arg0, %1) : (!d, !d) -> !b
  %7 = stablehlo.xor %0#1, %3 : !d
  %8 = stablehlo.select %6, %7, %0#1 : !b, !d
  %9 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %10 = func.call @soft_lt(%5, %9) : (!d, !d) -> !b
  %11 = stablehlo.constant dense<64> : !w
  %12 = stablehlo.constant dense<69> : !w
  %13 = stablehlo.select %10, %11, %12 : !b, !w
  %14:2 = func.call @asif_m64_dd_near(%5, %8, %13) : (!d, !d, !w) -> (!d, !w)
  return %14#0, %14#1 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @as_if_log1p_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3c90000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %7 = stablehlo.compare LE, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0xbff0000000000000> : !d
  %9 = stablehlo.compare LE, %8, %arg0, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.or %7, %9 : !b
  %11 = stablehlo.compare EQ, %arg0, %6, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.compare EQ, %arg0, %8, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.constant dense<0xfff0000000000000> : !d
  %14 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %15 = stablehlo.select %12, %13, %14 : !b, !d
  %16 = stablehlo.select %11, %arg0, %15 : !b, !d
  %17:2 = func.call @asif_m64_log1p_guess(%arg0) : (!d) -> (!d, !w)
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare NE, %17#1, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.or %3, %17#0 : !d
  %21 = stablehlo.constant dense<true> : !b
  %22 = stablehlo.constant dense<false> : !b
  %23 = stablehlo.select %19, %21, %22 : !b, !b
  %24 = stablehlo.select %10, %16, %20 : !b, !d
  %25 = stablehlo.select %10, %21, %23 : !b, !b
  %26 = stablehlo.select %5, %arg0, %24 : !b, !d
  %27 = stablehlo.select %5, %21, %25 : !b, !b
  return %27, %26 : !b, !d
}
"#

end AsIf.TPU.HLO
