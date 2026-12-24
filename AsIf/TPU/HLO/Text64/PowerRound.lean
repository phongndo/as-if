import AsIf.Math64.Source.PowerRound
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.LnSide
import AsIf.TPU.HLO.Text64.Round
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_power_hard_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  %1:3 = func.call @asif_m64_to_fix(%0#0, %0#1) : (!d, !d) -> (!d, !d, !w)
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<0x480000000000> : !d
  %4:2 = func.call @u128_sub(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.add %1#2, %arg2 : !w
  %6 = func.call @asif_m64_nearest(%4#0, %4#1, %5) : (!d, !d, !w) -> !d
  %7:2 = func.call @u128_add(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.add %1#2, %arg2 : !w
  %9 = func.call @asif_m64_nearest(%7#0, %7#1, %8) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.constant dense<true> : !b
  %12 = stablehlo.constant dense<false> : !b
  %13 = stablehlo.select %10, %11, %12 : !b, !b
  return %13, %6 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_power_round_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x3ba5000000000000> : !d
  %1 = func.call @soft_add(%arg1, %0) : (!d, !d) -> !d
  %2 = func.call @soft_add(%arg0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_sub(%arg1, %0) : (!d, !d) -> !d
  %4 = func.call @soft_add(%arg0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_eq(%2, %4) : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0xfffffc03> : !w
  %7 = stablehlo.bitcast_convert %6 : (!w) -> !s
  %8 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %9 = stablehlo.compare LE, %7, %8, SIGNED : (!s, !s) -> !b
  %10 = stablehlo.and %5, %9 : !b
  %11 = stablehlo.constant dense<1022> : !w
  %12 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %13 = stablehlo.bitcast_convert %11 : (!w) -> !s
  %14 = stablehlo.compare LE, %12, %13, SIGNED : (!s, !s) -> !b
  %15 = stablehlo.and %10, %14 : !b
  %16 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %17 = stablehlo.convert %16 : (!s) -> !l
  %18 = stablehlo.bitcast_convert %17 : (!l) -> !d
  %19 = stablehlo.constant dense<52> : !d
  %20 = stablehlo.shift_left %18, %19 : !d
  %21 = stablehlo.add %2, %20 : !d
  %22:2 = func.call @asif_m64_power_hard_0(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %23 = stablehlo.select %15, %21, %22#1 : !b, !d
  %24 = stablehlo.constant dense<true> : !b
  %25 = stablehlo.select %15, %24, %22#0 : !b, !b
  return %25, %23 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_power_near_1(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !w) -> (!b, !d) {
  %0:2 = func.call @asif_m64_mid(%arg0) : (!d) -> (!d, !w)
  %1 = stablehlo.constant dense<52> : !d
  %2 = stablehlo.shift_right_logical %arg1, %1 : !d
  %3 = stablehlo.convert %2 : (!d) -> !w
  %4 = stablehlo.constant dense<2047> : !w
  %5 = stablehlo.and %3, %4 : !w
  %6 = stablehlo.constant dense<0xfffffffffffff> : !d
  %7 = stablehlo.and %arg1, %6 : !d
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare EQ, %5, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0x10000000000000> : !d
  %11 = stablehlo.or %7, %10 : !d
  %12 = stablehlo.select %9, %7, %11 : !b, !d
  %13 = stablehlo.constant dense<63> : !d
  %14 = stablehlo.shift_right_logical %arg1, %13 : !d
  %15 = stablehlo.convert %14 : (!d) -> !w
  %16 = stablehlo.compare EQ, %5, %8, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.constant dense<1074> : !w
  %18 = stablehlo.constant dense<1075> : !w
  %19 = stablehlo.subtract %18, %5 : !w
  %20 = stablehlo.select %16, %17, %19 : !b, !w
  %21 = stablehlo.constant dense<6> : !d
  %22 = stablehlo.shift_right_logical %0#0, %21 : !d
  %23 = stablehlo.constant dense<63> : !w
  %24 = stablehlo.add %0#1, %23 : !w
  %25:2 = func.call @asif_m64_ln_side_1(%15, %12, %20, %arg2, %arg3, %22, %24) : (!w, !d, !w, !d, !w, !d, !w) -> (!b, !w)
  %26 = stablehlo.convert %25#1 : (!w) -> !d
  %27 = stablehlo.add %arg0, %26 : !d
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %25#0, %28, %29 : !b, !b
  return %30, %27 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_power_hard_1(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  %1:3 = func.call @asif_m64_to_fix(%0#0, %0#1) : (!d, !d) -> (!d, !d, !w)
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<0x480000000000> : !d
  %4:2 = func.call @u128_sub(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.add %1#2, %arg2 : !w
  %6 = func.call @asif_m64_nearest(%4#0, %4#1, %5) : (!d, !d, !w) -> !d
  %7:2 = func.call @u128_add(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.add %1#2, %arg2 : !w
  %9 = func.call @asif_m64_nearest(%7#0, %7#1, %8) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!d, !d) -> !b
  %11:2 = func.call @asif_m64_power_near_1(%6, %arg3, %arg4, %arg5) : (!d, !d, !d, !w) -> (!b, !d)
  %12 = stablehlo.select %10, %6, %11#1 : !b, !d
  %13 = stablehlo.constant dense<true> : !b
  %14 = stablehlo.select %10, %13, %11#0 : !b, !b
  return %14, %12 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_power_round_1(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x3ba5000000000000> : !d
  %1 = func.call @soft_add(%arg1, %0) : (!d, !d) -> !d
  %2 = func.call @soft_add(%arg0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_sub(%arg1, %0) : (!d, !d) -> !d
  %4 = func.call @soft_add(%arg0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_eq(%2, %4) : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0xfffffc03> : !w
  %7 = stablehlo.bitcast_convert %6 : (!w) -> !s
  %8 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %9 = stablehlo.compare LE, %7, %8, SIGNED : (!s, !s) -> !b
  %10 = stablehlo.and %5, %9 : !b
  %11 = stablehlo.constant dense<1022> : !w
  %12 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %13 = stablehlo.bitcast_convert %11 : (!w) -> !s
  %14 = stablehlo.compare LE, %12, %13, SIGNED : (!s, !s) -> !b
  %15 = stablehlo.and %10, %14 : !b
  %16 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %17 = stablehlo.convert %16 : (!s) -> !l
  %18 = stablehlo.bitcast_convert %17 : (!l) -> !d
  %19 = stablehlo.constant dense<52> : !d
  %20 = stablehlo.shift_left %18, %19 : !d
  %21 = stablehlo.add %2, %20 : !d
  %22:2 = func.call @asif_m64_power_hard_1(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %23 = stablehlo.select %15, %21, %22#1 : !b, !d
  %24 = stablehlo.constant dense<true> : !b
  %25 = stablehlo.select %15, %24, %22#0 : !b, !b
  return %25, %23 : !b, !d
}
"#

end AsIf.TPU.HLO
