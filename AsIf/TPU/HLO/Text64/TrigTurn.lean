import AsIf.Math64.Source.TrigTurn
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.TrigCore

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_half_turns(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x4340000000000000> : !d
  %1 = func.call @soft_le(%0, %arg0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !d
  %3 = func.call @soft_rint(%arg0) : (!d) -> !d
  %4 = func.call @soft_sub(%arg0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_to_i64(%3) : (!d) -> !d
  %6 = stablehlo.constant dense<1> : !d
  %7 = stablehlo.and %5, %6 : !d
  %8 = stablehlo.select %1, %2, %4 : !b, !d
  %9 = stablehlo.select %1, %2, %7 : !b, !d
  return %8, %9 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_sinpi_tiny(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x7e70000000000000> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %3:2 = func.call @asif_m64_two_prod(%1, %2) : (!d, !d) -> (!d, !d)
  %4 = stablehlo.constant dense<0x3ca1a62633145c07> : !d
  %5 = func.call @soft_fma(%1, %4, %3#1) : (!d, !d, !d) -> !d
  %6 = stablehlo.constant dense<0xfffffc18> : !w
  %7:2 = func.call @asif_m64_sine_hard(%3#0, %5, %6) : (!d, !d, !w) -> (!d, !w)
  return %7#0, %7#1 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_sinpi_guess(%arg0: !w, %arg1: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x4080000000000000> : !d
  %1 = func.call @soft_mul(%arg1, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = stablehlo.constant dense<0x3f60000000000000> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%2, %5, %arg1) : (!d, !d, !d) -> !d
  %7 = func.call @soft_to_i32(%2) : (!d) -> !w
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare NE, %arg0, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.xor %6, %4 : !d
  %11 = stablehlo.select %9, %10, %6 : !b, !d
  %12 = stablehlo.compare NE, %arg0, %8, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.constant dense<256> : !w
  %14 = stablehlo.subtract %13, %7 : !w
  %15 = stablehlo.select %12, %14, %7 : !b, !w
  %16 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %17:2 = func.call @asif_m64_two_prod(%11, %16) : (!d, !d) -> (!d, !d)
  %18 = stablehlo.constant dense<0x3ca1a62633145c07> : !d
  %19 = func.call @soft_fma(%11, %18, %17#1) : (!d, !d, !d) -> !d
  %20:2 = func.call @asif_m64_sine_core(%17#0, %19, %15) : (!d, !d, !w) -> (!d, !d)
  %21:2 = func.call @asif_m64_sine_round(%20#0, %20#1) : (!d, !d) -> (!d, !w)
  return %21#0, %21#1 : !d, !w
}
"#

end AsIf.TPU.HLO
