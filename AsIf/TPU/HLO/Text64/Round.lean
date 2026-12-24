import AsIf.Math64.Source.Round
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_to_fix(%arg0: !d, %arg1: !d) -> (!d, !d, !w) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.constant dense<0xfffffffffffff> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x10000000000000> : !d
  %5 = stablehlo.or %3, %4 : !d
  %6 = stablehlo.constant dense<2159> : !d
  %7 = stablehlo.subtract %6, %1 : !d
  %8 = stablehlo.shift_left %7, %0 : !d
  %9 = func.call @soft_mul(%arg1, %8) : (!d, !d) -> !d
  %10 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %11 = stablehlo.and %9, %10 : !d
  %12 = stablehlo.constant dense<0x43e0000000000000> : !d
  %13 = func.call @soft_lt(%11, %12) : (!d, !d) -> !b
  %14 = func.call @soft_to_i64(%9) : (!d) -> !d
  %15 = stablehlo.constant dense<0> : !d
  %16 = stablehlo.select %13, %14, %15 : !b, !d
  %17 = stablehlo.constant dense<61> : !d
  %18 = stablehlo.shift_left %15, %17 : !d
  %19 = stablehlo.constant dense<3> : !d
  %20 = stablehlo.shift_right_logical %5, %19 : !d
  %21 = stablehlo.or %18, %20 : !d
  %22 = stablehlo.shift_left %5, %17 : !d
  %23 = stablehlo.bitcast_convert %16 : (!d) -> !l
  %24 = stablehlo.constant dense<63> : !l
  %25 = stablehlo.shift_right_arithmetic %23, %24 : !l
  %26 = stablehlo.bitcast_convert %25 : (!l) -> !d
  %27:2 = func.call @u128_add(%21, %22, %26, %16) : (!d, !d, !d, !d) -> (!d, !d)
  %28 = stablehlo.convert %1 : (!d) -> !w
  %29 = stablehlo.constant dense<1136> : !w
  %30 = stablehlo.subtract %28, %29 : !w
  return %27#0, %27#1, %30 : !d, !d, !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_halves(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = stablehlo.constant dense<128> : !w
  %1 = stablehlo.constant dense<0> : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.or %arg0, %2 : !d
  %4 = stablehlo.count_leading_zeros %3 : !d
  %5 = stablehlo.convert %4 : (!d) -> !w
  %6 = stablehlo.subtract %0, %5 : !w
  %7 = stablehlo.add %arg2, %6 : !w
  %8 = stablehlo.constant dense<1021> : !w
  %9 = stablehlo.add %7, %8 : !w
  %10 = stablehlo.constant dense<54> : !w
  %11 = stablehlo.subtract %6, %10 : !w
  %12 = stablehlo.constant dense<0> : !w
  %13 = stablehlo.bitcast_convert %9 : (!w) -> !s
  %14 = stablehlo.bitcast_convert %12 : (!w) -> !s
  %15 = stablehlo.compare LT, %13, %14, SIGNED : (!s, !s) -> !b
  %16 = stablehlo.subtract %11, %9 : !w
  %17 = stablehlo.select %15, %16, %11 : !b, !w
  %18 = stablehlo.select %15, %12, %9 : !b, !w
  %19 = stablehlo.constant dense<127> : !w
  %20 = stablehlo.bitcast_convert %19 : (!w) -> !s
  %21 = stablehlo.bitcast_convert %17 : (!w) -> !s
  %22 = stablehlo.compare LT, %20, %21, SIGNED : (!s, !s) -> !b
  %23 = stablehlo.convert %17 : (!w) -> !d
  %24:2 = func.call @u128_shr(%arg0, %arg1, %23) : (!d, !d, !d) -> (!d, !d)
  %25 = stablehlo.select %22, %1, %24#1 : !b, !d
  %26 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %27 = stablehlo.convert %26 : (!s) -> !l
  %28 = stablehlo.bitcast_convert %27 : (!l) -> !d
  %29 = stablehlo.constant dense<53> : !d
  %30 = stablehlo.shift_left %28, %29 : !d
  %31 = stablehlo.add %30, %25 : !d
  return %31 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_nearest(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = func.call @asif_m64_halves(%arg0, %arg1, %arg2) : (!d, !d, !w) -> !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.add %0, %1 : !d
  %3 = stablehlo.shift_right_logical %2, %1 : !d
  return %3 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_mid(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.convert %1 : (!d) -> !w
  %3 = stablehlo.constant dense<0xfffffffffffff> : !d
  %4 = stablehlo.and %arg0, %3 : !d
  %5 = stablehlo.constant dense<2> : !d
  %6 = stablehlo.constant dense<0> : !w
  %7 = stablehlo.compare EQ, %2, %6, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.constant dense<0x10000000000000> : !d
  %9 = stablehlo.or %4, %8 : !d
  %10 = stablehlo.select %7, %4, %9 : !b, !d
  %11 = stablehlo.multiply %5, %10 : !d
  %12 = stablehlo.constant dense<1> : !d
  %13 = stablehlo.add %11, %12 : !d
  %14 = stablehlo.or %13, %12 : !d
  %15 = stablehlo.count_leading_zeros %14 : !d
  %16 = stablehlo.convert %15 : (!d) -> !w
  %17 = stablehlo.convert %16 : (!w) -> !d
  %18 = stablehlo.shift_left %13, %17 : !d
  %19 = stablehlo.compare EQ, %2, %6, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.constant dense<1> : !w
  %21 = stablehlo.select %19, %20, %2 : !b, !w
  %22 = stablehlo.constant dense<1076> : !w
  %23 = stablehlo.subtract %21, %22 : !w
  %24 = stablehlo.subtract %23, %16 : !w
  return %18, %24 : !d, !w
}
"#

end AsIf.TPU.HLO
