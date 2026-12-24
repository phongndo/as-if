import AsIf.Math64.Source.Atan2
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Round
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_atan2_limit(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.and %1, %2 : !b
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<0x4002d97c7f3321d2> : !d
  %7 = stablehlo.constant dense<0x3fe921fb54442d18> : !d
  %8 = stablehlo.select %5, %6, %7 : !b, !d
  %9 = stablehlo.constant dense<0> : !d
  %10 = stablehlo.compare EQ, %arg0, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %10, %11 : !b
  %13 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %15 = stablehlo.select %13, %14, %9 : !b, !d
  %16 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %17 = stablehlo.select %12, %15, %16 : !b, !d
  %18 = stablehlo.select %3, %8, %17 : !b, !d
  return %18 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan2_tiny(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<2> : !d
  %2 = stablehlo.shift_left %arg0, %1 : !d
  %3 = stablehlo.constant dense<1> : !d
  %4:2 = func.call @u128_sub(%2, %0, %0, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5:3 = func.call @u128_divide(%4#0, %4#1, %arg1) : (!d, !d, !d) -> (!d, !d, !d)
  %6 = stablehlo.constant dense<66> : !w
  %7 = stablehlo.subtract %arg2, %6 : !w
  %8 = func.call @asif_m64_nearest(%5#0, %5#1, %7) : (!d, !d, !w) -> !d
  return %8 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan2_angle_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<60> : !w
  %1 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %2 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %3 = stablehlo.compare LT, %1, %2, SIGNED : (!s, !s) -> !b
  %4 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %5 = stablehlo.constant dense<0xffffffc3> : !w
  %6 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %7 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %8 = stablehlo.compare LT, %6, %7, SIGNED : (!s, !s) -> !b
  %9 = stablehlo.constant dense<0> : !w
  %10 = stablehlo.compare NE, %arg3, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %12 = func.call @asif_m64_atan2_tiny(%arg0, %arg1, %arg2) : (!d, !d, !w) -> !d
  %13 = stablehlo.select %10, %11, %12 : !b, !d
  %14 = stablehlo.constant dense<1022> : !w
  %15 = stablehlo.add %arg2, %14 : !w
  %16 = stablehlo.bitcast_convert %15 : (!w) -> !s
  %17 = stablehlo.convert %16 : (!s) -> !l
  %18 = stablehlo.bitcast_convert %17 : (!l) -> !d
  %19 = stablehlo.constant dense<52> : !d
  %20 = stablehlo.shift_left %18, %19 : !d
  %21 = stablehlo.add %arg0, %20 : !d
  %22 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %23 = stablehlo.add %arg1, %22 : !d
  %24 = stablehlo.constant dense<0> : !d
  %25:2 = func.call @asif_m64_atan_core(%21, %24, %23, %24, %arg3) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %26 = stablehlo.constant dense<67> : !w
  %27:2 = func.call @asif_m64_dd_near(%25#0, %25#1, %26) : (!d, !d, !w) -> (!d, !w)
  %28 = stablehlo.compare NE, %27#1, %9, UNSIGNED : (!w, !w) -> !b
  %29 = stablehlo.constant dense<true> : !b
  %30 = stablehlo.constant dense<false> : !b
  %31 = stablehlo.select %28, %29, %30 : !b, !b
  %32 = stablehlo.select %8, %13, %27#0 : !b, !d
  %33 = stablehlo.select %8, %29, %31 : !b, !b
  %34 = stablehlo.select %3, %4, %32 : !b, !d
  %35 = stablehlo.select %3, %29, %33 : !b, !b
  return %35, %34 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_atan2_cr_0(%arg0: !d, %arg1: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.and %arg0, %3 : !d
  %5 = stablehlo.constant dense<63> : !d
  %6 = stablehlo.shift_right_logical %arg1, %5 : !d
  %7 = stablehlo.convert %6 : (!d) -> !w
  %8 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %9 = stablehlo.constant dense<1> : !d
  %10 = stablehlo.subtract %1, %9 : !d
  %11 = stablehlo.compare LE, %8, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.subtract %2, %9 : !d
  %13 = stablehlo.compare LE, %8, %12, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.or %11, %13 : !b
  %15 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %16 = stablehlo.compare LT, %15, %1, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.compare LT, %15, %2, UNSIGNED : (!d, !d) -> !b
  %18 = stablehlo.or %16, %17 : !b
  %19 = func.call @soft_add(%arg1, %arg0) : (!d, !d) -> !d
  %20 = func.call @asif_m64_atan2_limit(%1, %2, %7) : (!d, !d, !w) -> !d
  %21 = stablehlo.or %20, %4 : !d
  %22 = stablehlo.select %18, %19, %21 : !b, !d
  %23:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %24:2 = func.call @asif_m64_normalize(%2) : (!d) -> (!d, !d)
  %25 = stablehlo.convert %23#1 : (!d) -> !w
  %26 = stablehlo.convert %24#1 : (!d) -> !w
  %27 = stablehlo.subtract %25, %26 : !w
  %28:2 = func.call @asif_m64_atan2_angle_0(%23#0, %24#0, %27, %7) : (!d, !d, !w, !w) -> (!b, !d)
  %29 = stablehlo.or %28#1, %4 : !d
  %30 = stablehlo.constant dense<true> : !b
  %31 = stablehlo.constant dense<false> : !b
  %32 = stablehlo.select %28#0, %30, %31 : !b, !b
  %33 = stablehlo.select %14, %22, %29 : !b, !d
  %34 = stablehlo.select %14, %30, %32 : !b, !b
  return %34, %33 : !b, !d
}
"#

end AsIf.TPU.HLO
