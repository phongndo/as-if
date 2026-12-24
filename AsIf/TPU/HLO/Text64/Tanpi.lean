import AsIf.Math64.Source.Tanpi
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.TanCore
import AsIf.TPU.HLO.Text64.TrigTurn

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_tanpi_guess(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x4080000000000000> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = stablehlo.constant dense<0x3f60000000000000> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%2, %5, %arg0) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %8:2 = func.call @asif_m64_two_prod(%6, %7) : (!d, !d) -> (!d, !d)
  %9 = stablehlo.constant dense<0x3ca1a62633145c07> : !d
  %10 = func.call @soft_fma(%6, %9, %8#1) : (!d, !d, !d) -> !d
  %11 = func.call @soft_to_i32(%2) : (!d) -> !w
  %12:2 = func.call @asif_m64_tan_guess(%8#0, %10, %11) : (!d, !d, !w) -> (!d, !w)
  return %12#0, %12#1 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @as_if_tanpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5:2 = func.call @asif_m64_half_turns(%1) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0> : !d
  %7 = func.call @soft_eq(%5#0, %6) : (!d, !d) -> !b
  %8 = stablehlo.constant dense<63> : !d
  %9 = stablehlo.shift_left %5#1, %8 : !d
  %10 = stablehlo.xor %arg0, %9 : !d
  %11 = stablehlo.constant dense<0x8000000000000000> : !d
  %12 = stablehlo.and %10, %11 : !d
  %13 = stablehlo.xor %arg0, %5#0 : !d
  %14 = stablehlo.and %13, %11 : !d
  %15 = stablehlo.and %5#0, %0 : !d
  %16 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %17 = func.call @soft_eq(%15, %16) : (!d, !d) -> !b
  %18 = stablehlo.or %14, %2 : !d
  %19 = stablehlo.constant dense<0x3c30000000000000> : !d
  %20 = func.call @soft_lt(%15, %19) : (!d, !d) -> !b
  %21:2 = func.call @asif_m64_sinpi_tiny(%15) : (!d) -> (!d, !w)
  %22:2 = func.call @asif_m64_tanpi_guess(%15) : (!d) -> (!d, !w)
  %23 = stablehlo.select %20, %21#0, %22#0 : !b, !d
  %24 = stablehlo.select %20, %21#1, %22#1 : !b, !w
  %25 = stablehlo.constant dense<0> : !w
  %26 = stablehlo.compare NE, %24, %25, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.or %14, %23 : !d
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %26, %28, %29 : !b, !b
  %31 = stablehlo.select %17, %18, %27 : !b, !d
  %32 = stablehlo.select %17, %28, %30 : !b, !b
  %33 = stablehlo.select %7, %12, %31 : !b, !d
  %34 = stablehlo.select %7, %28, %32 : !b, !b
  %35 = stablehlo.select %3, %4, %33 : !b, !d
  %36 = stablehlo.select %3, %28, %34 : !b, !b
  return %36, %35 : !b, !d
}
"#

end AsIf.TPU.HLO
