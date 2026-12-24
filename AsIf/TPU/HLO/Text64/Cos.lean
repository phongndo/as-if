import AsIf.Math64.Source.Cos
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.TrigCore
import AsIf.TPU.HLO.Text64.TrigReduce

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_cos_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e40000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %8 = stablehlo.constant dense<1> : !w
  %9:4 = func.call @asif_m64_quarter_turns(%8, %1) : (!w, !d) -> (!d, !d, !w, !w)
  %10 = stablehlo.convert %9#3 : (!w) -> !d
  %11 = stablehlo.constant dense<62> : !d
  %12 = stablehlo.shift_left %10, %11 : !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.and %12, %13 : !d
  %15:2 = func.call @asif_m64_sine_core(%9#0, %9#1, %9#2) : (!d, !d, !w) -> (!d, !d)
  %16:2 = func.call @asif_m64_sine_round(%15#0, %15#1) : (!d, !d) -> (!d, !w)
  %17 = stablehlo.constant dense<0> : !w
  %18 = stablehlo.compare NE, %16#1, %17, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.or %14, %16#0 : !d
  %20 = stablehlo.constant dense<true> : !b
  %21 = stablehlo.constant dense<false> : !b
  %22 = stablehlo.select %18, %20, %21 : !b, !b
  %23 = stablehlo.select %6, %7, %19 : !b, !d
  %24 = stablehlo.select %6, %20, %22 : !b, !b
  %25 = stablehlo.select %3, %4, %23 : !b, !d
  %26 = stablehlo.select %3, %20, %24 : !b, !b
  return %26, %25 : !b, !d
}
"#

end AsIf.TPU.HLO
