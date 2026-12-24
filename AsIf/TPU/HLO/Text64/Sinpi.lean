import AsIf.Math64.Source.Sinpi
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.TrigTurn

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_sinpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5:2 = func.call @asif_m64_half_turns(%1) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0> : !d
  %7 = func.call @soft_eq(%5#0, %6) : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0x8000000000000000> : !d
  %9 = stablehlo.and %arg0, %8 : !d
  %10 = stablehlo.xor %arg0, %5#0 : !d
  %11 = stablehlo.constant dense<63> : !d
  %12 = stablehlo.shift_left %5#1, %11 : !d
  %13 = stablehlo.xor %10, %12 : !d
  %14 = stablehlo.and %13, %8 : !d
  %15 = stablehlo.and %5#0, %0 : !d
  %16 = stablehlo.constant dense<0x3c30000000000000> : !d
  %17 = func.call @soft_lt(%15, %16) : (!d, !d) -> !b
  %18:2 = func.call @asif_m64_sinpi_tiny(%15) : (!d) -> (!d, !w)
  %19 = stablehlo.constant dense<0> : !w
  %20:2 = func.call @asif_m64_sinpi_guess(%19, %15) : (!w, !d) -> (!d, !w)
  %21 = stablehlo.select %17, %18#0, %20#0 : !b, !d
  %22 = stablehlo.select %17, %18#1, %20#1 : !b, !w
  %23 = stablehlo.compare NE, %22, %19, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.or %14, %21 : !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.constant dense<false> : !b
  %27 = stablehlo.select %23, %25, %26 : !b, !b
  %28 = stablehlo.select %7, %9, %24 : !b, !d
  %29 = stablehlo.select %7, %25, %27 : !b, !b
  %30 = stablehlo.select %3, %4, %28 : !b, !d
  %31 = stablehlo.select %3, %25, %29 : !b, !b
  return %31, %30 : !b, !d
}
"#

end AsIf.TPU.HLO
