import AsIf.Math64.Source.Sin
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.TrigCore
import AsIf.TPU.HLO.Text64.TrigReduce

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_sin_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e50000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !w
  %8:4 = func.call @asif_m64_quarter_turns(%7, %1) : (!w, !d) -> (!d, !d, !w, !w)
  %9 = stablehlo.convert %8#3 : (!w) -> !d
  %10 = stablehlo.constant dense<62> : !d
  %11 = stablehlo.shift_left %9, %10 : !d
  %12 = stablehlo.xor %arg0, %11 : !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.and %12, %13 : !d
  %15:2 = func.call @asif_m64_sine_core(%8#0, %8#1, %8#2) : (!d, !d, !w) -> (!d, !d)
  %16:2 = func.call @asif_m64_sine_round(%15#0, %15#1) : (!d, !d) -> (!d, !w)
  %17 = stablehlo.compare NE, %16#1, %7, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.or %14, %16#0 : !d
  %19 = stablehlo.constant dense<true> : !b
  %20 = stablehlo.constant dense<false> : !b
  %21 = stablehlo.select %17, %19, %20 : !b, !b
  %22 = stablehlo.select %6, %arg0, %18 : !b, !d
  %23 = stablehlo.select %6, %19, %21 : !b, !b
  %24 = stablehlo.select %3, %4, %22 : !b, !d
  %25 = stablehlo.select %3, %19, %23 : !b, !b
  return %25, %24 : !b, !d
}
"#

end AsIf.TPU.HLO
