import AsIf.Math64.Source.Cospi
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.TrigTurn

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_cospi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5:2 = func.call @asif_m64_half_turns(%1) : (!d) -> (!d, !d)
  %6 = stablehlo.and %5#0, %0 : !d
  %7 = stablehlo.constant dense<63> : !d
  %8 = stablehlo.shift_left %5#1, %7 : !d
  %9 = stablehlo.constant dense<0x3e20000000000000> : !d
  %10 = func.call @soft_lt(%6, %9) : (!d, !d) -> !b
  %11 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %12 = stablehlo.or %8, %11 : !d
  %13 = stablehlo.constant dense<1> : !w
  %14:2 = func.call @asif_m64_sinpi_guess(%13, %6) : (!w, !d) -> (!d, !w)
  %15 = stablehlo.constant dense<0> : !w
  %16 = stablehlo.compare NE, %14#1, %15, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %8, %14#0 : !d
  %18 = stablehlo.constant dense<true> : !b
  %19 = stablehlo.constant dense<false> : !b
  %20 = stablehlo.select %16, %18, %19 : !b, !b
  %21 = stablehlo.select %10, %12, %17 : !b, !d
  %22 = stablehlo.select %10, %18, %20 : !b, !b
  %23 = stablehlo.select %3, %4, %21 : !b, !d
  %24 = stablehlo.select %3, %18, %22 : !b, !b
  return %24, %23 : !b, !d
}
"#

end AsIf.TPU.HLO
