import AsIf.Math64.Source.Wide
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_normalize(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<1> : !d
  %5 = stablehlo.or %arg0, %4 : !d
  %6 = stablehlo.count_leading_zeros %5 : !d
  %7 = stablehlo.convert %6 : (!d) -> !w
  %8 = stablehlo.bitcast_convert %7 : (!w) -> !s
  %9 = stablehlo.convert %8 : (!s) -> !l
  %10 = stablehlo.bitcast_convert %9 : (!l) -> !d
  %11 = stablehlo.constant dense<11> : !d
  %12 = stablehlo.subtract %10, %11 : !d
  %13 = stablehlo.shift_left %arg0, %12 : !d
  %14 = stablehlo.subtract %0, %12 : !d
  %15 = stablehlo.constant dense<0xfffffffffffff> : !d
  %16 = stablehlo.and %arg0, %15 : !d
  %17 = stablehlo.constant dense<0x10000000000000> : !d
  %18 = stablehlo.add %16, %17 : !d
  %19 = stablehlo.constant dense<51> : !d
  %20 = stablehlo.add %1, %19 : !d
  %21 = stablehlo.select %3, %13, %18 : !b, !d
  %22 = stablehlo.select %3, %14, %20 : !b, !d
  return %21, %22 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_mul_high(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1:2 = func.call @u64_mul_wide(%arg1, %arg2) : (!d, !d) -> (!d, !d)
  %2:2 = func.call @u64_mul_wide(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %3:2 = func.call @u128_add(%2#0, %2#1, %0, %1#0) : (!d, !d, !d, !d) -> (!d, !d)
  return %3#0, %3#1 : !d, !d
}
"#

end AsIf.TPU.HLO
