import AsIf.Math64.Source.Tan
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.TanCore
import AsIf.TPU.HLO.Text64.TrigReduce

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_tan_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e40000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !w
  %8:4 = func.call @asif_m64_quarter_turns(%7, %1) : (!w, !d) -> (!d, !d, !w, !w)
  %9 = stablehlo.convert %8#3 : (!w) -> !d
  %10 = stablehlo.constant dense<63> : !d
  %11 = stablehlo.shift_left %9, %10 : !d
  %12 = stablehlo.xor %arg0, %11 : !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.and %12, %13 : !d
  %15:2 = func.call @asif_m64_tan_guess(%8#0, %8#1, %8#2) : (!d, !d, !w) -> (!d, !w)
  %16 = stablehlo.compare NE, %15#1, %7, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %14, %15#0 : !d
  %18 = stablehlo.constant dense<true> : !b
  %19 = stablehlo.constant dense<false> : !b
  %20 = stablehlo.select %16, %18, %19 : !b, !b
  %21 = stablehlo.select %6, %arg0, %17 : !b, !d
  %22 = stablehlo.select %6, %18, %20 : !b, !b
  %23 = stablehlo.select %3, %4, %21 : !b, !d
  %24 = stablehlo.select %3, %18, %22 : !b, !b
  return %24, %23 : !b, !d
}
"#

end AsIf.TPU.HLO
