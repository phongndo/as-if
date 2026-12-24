import AsIf.Math64.Source.Fma
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_shift_odd(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<126> : !d
  %1 = stablehlo.compare LT, %0, %arg2, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<1> : !d
  %4:2 = func.call @u128_shr(%arg0, %arg1, %arg2) : (!d, !d, !d) -> (!d, !d)
  %5:2 = func.call @u128_shl(%4#0, %4#1, %arg2) : (!d, !d, !d) -> (!d, !d)
  %6 = stablehlo.compare EQ, %5#0, %arg0, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.compare EQ, %5#1, %arg1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.and %6, %7 : !b
  %9 = stablehlo.or %4#0, %2 : !d
  %10 = stablehlo.or %4#1, %3 : !d
  %11 = stablehlo.select %8, %4#0, %9 : !b, !d
  %12 = stablehlo.select %8, %4#1, %10 : !b, !d
  %13 = stablehlo.select %1, %2, %11 : !b, !d
  %14 = stablehlo.select %1, %3, %12 : !b, !d
  return %13, %14 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_add_odd(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d) {
  %0 = stablehlo.subtract %arg2, %arg6 : !d
  %1:2 = func.call @asif_m64_shift_odd(%arg4, %arg5, %0) : (!d, !d, !d) -> (!d, !d)
  %2 = stablehlo.compare EQ, %arg3, %arg7, UNSIGNED : (!d, !d) -> !b
  %3:2 = func.call @u128_add(%arg0, %arg1, %1#0, %1#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4 = func.call @u128_lt(%arg0, %arg1, %1#0, %1#1) : (!d, !d, !d, !d) -> !b
  %5 = stablehlo.not %4 : !b
  %6:2 = func.call @u128_sub(%arg0, %arg1, %1#0, %1#1) : (!d, !d, !d, !d) -> (!d, !d)
  %7:2 = func.call @u128_sub(%1#0, %1#1, %arg0, %arg1) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.select %5, %6#0, %7#0 : !b, !d
  %9 = stablehlo.select %5, %6#1, %7#1 : !b, !d
  %10 = stablehlo.select %5, %arg3, %arg7 : !b, !d
  %11 = stablehlo.select %2, %3#0, %8 : !b, !d
  %12 = stablehlo.select %2, %3#1, %9 : !b, !d
  %13 = stablehlo.select %2, %arg3, %10 : !b, !d
  return %11, %12, %arg2, %13 : !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_zeros(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare NE, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.or %arg0, %2 : !d
  %4 = stablehlo.count_leading_zeros %3 : !d
  %5 = stablehlo.convert %4 : (!d) -> !w
  %6 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %7 = stablehlo.convert %6 : (!s) -> !l
  %8 = stablehlo.bitcast_convert %7 : (!l) -> !d
  %9 = stablehlo.or %arg1, %2 : !d
  %10 = stablehlo.count_leading_zeros %9 : !d
  %11 = stablehlo.convert %10 : (!d) -> !w
  %12 = stablehlo.bitcast_convert %11 : (!w) -> !s
  %13 = stablehlo.convert %12 : (!s) -> !l
  %14 = stablehlo.bitcast_convert %13 : (!l) -> !d
  %15 = stablehlo.constant dense<64> : !d
  %16 = stablehlo.add %14, %15 : !d
  %17 = stablehlo.select %1, %8, %16 : !b, !d
  return %17 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_round_even(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<74> : !d
  %2 = stablehlo.constant dense<1176> : !d
  %3 = stablehlo.compare LT, %arg2, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<1250> : !d
  %5 = stablehlo.subtract %4, %arg2 : !d
  %6 = stablehlo.subtract %arg2, %2 : !d
  %7 = stablehlo.select %3, %5, %1 : !b, !d
  %8 = stablehlo.select %3, %0, %6 : !b, !d
  %9 = stablehlo.constant dense<127> : !d
  %10 = stablehlo.compare LT, %9, %7, UNSIGNED : (!d, !d) -> !b
  %11:2 = func.call @u128_shr(%arg0, %arg1, %7) : (!d, !d, !d) -> (!d, !d)
  %12:2 = func.call @u128_shl(%0, %11#1, %7) : (!d, !d, !d) -> (!d, !d)
  %13:2 = func.call @u128_sub(%arg0, %arg1, %12#0, %12#1) : (!d, !d, !d, !d) -> (!d, !d)
  %14 = stablehlo.constant dense<1> : !d
  %15 = stablehlo.subtract %7, %14 : !d
  %16:2 = func.call @u128_shl(%0, %14, %15) : (!d, !d, !d) -> (!d, !d)
  %17 = stablehlo.constant dense<52> : !d
  %18 = stablehlo.shift_left %8, %17 : !d
  %19 = stablehlo.add %18, %11#1 : !d
  %20 = func.call @u128_lt(%16#0, %16#1, %13#0, %13#1) : (!d, !d, !d, !d) -> !b
  %21 = stablehlo.compare EQ, %13#0, %16#0, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.compare EQ, %13#1, %16#1, UNSIGNED : (!d, !d) -> !b
  %23 = stablehlo.and %21, %22 : !b
  %24 = stablehlo.and %11#1, %14 : !d
  %25 = stablehlo.compare NE, %24, %0, UNSIGNED : (!d, !d) -> !b
  %26 = stablehlo.and %23, %25 : !b
  %27 = stablehlo.or %20, %26 : !b
  %28 = stablehlo.add %19, %14 : !d
  %29 = stablehlo.select %27, %28, %19 : !b, !d
  %30 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %31 = stablehlo.compare LT, %29, %30, UNSIGNED : (!d, !d) -> !b
  %32 = stablehlo.select %31, %29, %30 : !b, !d
  %33 = stablehlo.select %10, %0, %32 : !b, !d
  return %33 : !d
}
"#

end AsIf.TPU.HLO
