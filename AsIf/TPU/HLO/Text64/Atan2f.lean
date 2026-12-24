import AsIf.Math64.Source.Atan2f
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_atan2_edge(%arg0: !w, %arg1: !w, %arg2: !w) -> !w {
  %0 = stablehlo.constant dense<0x7f800000> : !w
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!w, !w) -> !b
  %3 = stablehlo.and %1, %2 : !b
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<0x4016cbe4> : !w
  %7 = stablehlo.constant dense<0x3f490fdb> : !w
  %8 = stablehlo.select %5, %6, %7 : !b, !w
  %9 = stablehlo.compare EQ, %arg0, %4, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.constant dense<0x40490fdb> : !w
  %14 = stablehlo.select %12, %13, %4 : !b, !w
  %15 = stablehlo.constant dense<0x3fc90fdb> : !w
  %16 = stablehlo.select %11, %14, %15 : !b, !w
  %17 = stablehlo.select %3, %8, %16 : !b, !w
  return %17 : !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan_series(%arg0: !d) -> !d {
  %0 = func.call @soft_mul(%arg0, %arg0) : (!d, !d) -> !d
  %1 = func.call @soft_mul(%0, %0) : (!d, !d) -> !d
  %2 = stablehlo.constant dense<0x3fc999999999999a> : !d
  %3 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%0, %2, %5) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x3fbc71c71c71c71c> : !d
  %8 = stablehlo.constant dense<0x3fc2492492492492> : !d
  %9 = stablehlo.xor %8, %4 : !d
  %10 = func.call @soft_fma(%0, %7, %9) : (!d, !d, !d) -> !d
  %11 = stablehlo.constant dense<0x3fb3b13b13b13b14> : !d
  %12 = stablehlo.constant dense<0x3fb745d1745d1746> : !d
  %13 = stablehlo.xor %12, %4 : !d
  %14 = func.call @soft_fma(%0, %11, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.constant dense<0x3fb1111111111111> : !d
  %16 = stablehlo.xor %15, %4 : !d
  %17 = func.call @soft_fma(%1, %16, %14) : (!d, !d, !d) -> !d
  %18 = func.call @soft_fma(%1, %17, %10) : (!d, !d, !d) -> !d
  %19 = func.call @soft_fma(%1, %18, %6) : (!d, !d, !d) -> !d
  %20 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %21 = func.call @soft_fma(%20, %19, %arg0) : (!d, !d, !d) -> !d
  return %21 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan2_fast(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = func.call @soft_lt(%arg1, %arg0) : (!d, !d) -> !b
  %1 = stablehlo.convert %0 : (!b) -> !w
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.compare NE, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.select %3, %arg1, %arg0 : !b, !d
  %5 = stablehlo.compare NE, %1, %2, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.select %5, %arg0, %arg1 : !b, !d
  %7 = stablehlo.constant dense<0x4020000000000000> : !d
  %8 = func.call @soft_mul(%7, %4) : (!d, !d) -> !d
  %9 = func.call @soft_lt(%6, %8) : (!d, !d) -> !b
  %10 = stablehlo.convert %9 : (!b) -> !w
  %11 = stablehlo.constant dense<0x4008000000000000> : !d
  %12 = func.call @soft_mul(%11, %6) : (!d, !d) -> !d
  %13 = func.call @soft_lt(%12, %8) : (!d, !d) -> !b
  %14 = stablehlo.convert %13 : (!b) -> !w
  %15 = stablehlo.add %10, %14 : !w
  %16 = stablehlo.constant dense<0x4014000000000000> : !d
  %17 = func.call @soft_mul(%16, %6) : (!d, !d) -> !d
  %18 = func.call @soft_lt(%17, %8) : (!d, !d) -> !b
  %19 = stablehlo.convert %18 : (!b) -> !w
  %20 = stablehlo.add %15, %19 : !w
  %21 = stablehlo.constant dense<0x401c000000000000> : !d
  %22 = func.call @soft_mul(%21, %6) : (!d, !d) -> !d
  %23 = func.call @soft_lt(%22, %8) : (!d, !d) -> !b
  %24 = stablehlo.convert %23 : (!b) -> !w
  %25 = stablehlo.add %20, %24 : !w
  %26 = func.call @soft_of_u32(%25) : (!w) -> !d
  %27 = stablehlo.constant dense<0x4010000000000000> : !d
  %28 = func.call @soft_mul(%27, %4) : (!d, !d) -> !d
  %29 = func.call @soft_mul(%26, %6) : (!d, !d) -> !d
  %30 = stablehlo.compare EQ, %1, %arg2, UNSIGNED : (!w, !w) -> !b
  %31 = func.call @soft_sub(%28, %29) : (!d, !d) -> !d
  %32 = func.call @soft_sub(%29, %28) : (!d, !d) -> !d
  %33 = stablehlo.select %30, %31, %32 : !b, !d
  %34 = func.call @soft_mul(%27, %6) : (!d, !d) -> !d
  %35 = func.call @soft_mul(%26, %4) : (!d, !d) -> !d
  %36 = func.call @soft_add(%34, %35) : (!d, !d) -> !d
  %37 = func.call @soft_div(%33, %36) : (!d, !d) -> !d
  %38 = stablehlo.constant dense<5> : !w
  %39 = stablehlo.constant dense<2> : !w
  %40 = stablehlo.multiply %39, %1 : !w
  %41 = stablehlo.add %40, %arg2 : !w
  %42 = stablehlo.multiply %38, %41 : !w
  %43 = stablehlo.add %42, %25 : !w
  %44 = stablehlo.constant dense<[0, 0x3fcf5b75f92c80dd, 0x3fddac670561bb4f, 0x3fe4978fa3269ee1, 0x3fe921fb54442d18, 0x400921fb54442d18, 0x40072c43f4b1650a, 0x40056c6e7397f5ae, 0x4003fc176b7a8560, 0x4002d97c7f3321d2, 0x3ff921fb54442d18, 0x3ff5368c951e9cfd, 0x3ff1b6e192ebbe44, 0x3fedac670561bb4f, 0x3fe921fb54442d18, 0x3ff921fb54442d18, 0x3ffd0d6a1369bd34, 0x4000468a8ace4df6, 0x4001b6e192ebbe44, 0x4002d97c7f3321d2]> : tensor<20xui64>
  %45 = stablehlo.reshape %43 : (!w) -> !w1
  %46 = "stablehlo.gather"(%44, %45) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<20xui64>, !w1) -> !d
  %47 = stablehlo.constant dense<20> : !w
  %48 = stablehlo.compare LT, %43, %47, UNSIGNED : (!w, !w) -> !b
  %49 = stablehlo.constant dense<0> : !d
  %50 = stablehlo.select %48, %46, %49 : !b, !d
  %51 = func.call @asif_m64_atan_series(%37) : (!d) -> !d
  %52 = func.call @soft_add(%50, %51) : (!d, !d) -> !d
  return %52 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan2_slow_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!b, !w) {
  %0 = stablehlo.constant dense<0x40490fdb> : !w
  %1 = stablehlo.compare LE, %0, %arg3, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<true> : !b
  %3 = stablehlo.constant dense<false> : !b
  %4 = stablehlo.select %1, %2, %3 : !b, !b
  return %4, %arg3 : !b, !w
}
"#

hlo_lift Text64 r#"func.func private @as_if_atan2f_cr_0(%arg0: !w, %arg1: !w) -> (!b, !w) {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.constant dense<0x80000000> : !w
  %4 = stablehlo.and %arg0, %3 : !w
  %5 = stablehlo.constant dense<31> : !w
  %6 = stablehlo.shift_right_logical %arg1, %5 : !w
  %7 = stablehlo.constant dense<0x7f7fffff> : !w
  %8 = stablehlo.constant dense<1> : !w
  %9 = stablehlo.subtract %1, %8 : !w
  %10 = stablehlo.compare LE, %7, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.subtract %2, %8 : !w
  %12 = stablehlo.compare LE, %7, %11, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.or %10, %12 : !b
  %14 = stablehlo.constant dense<0x7f800000> : !w
  %15 = stablehlo.compare LT, %14, %1, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.compare LT, %14, %2, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.constant dense<0x7fc00000> : !w
  %19 = func.call @asif_m64_atan2_edge(%1, %2, %6) : (!w, !w, !w) -> !w
  %20 = stablehlo.or %19, %4 : !w
  %21 = stablehlo.select %17, %18, %20 : !b, !w
  %22 = func.call @soft_widen(%1) : (!w) -> !d
  %23 = func.call @soft_widen(%2) : (!w) -> !d
  %24 = func.call @asif_m64_atan2_fast(%22, %23, %6) : (!d, !d, !w) -> !d
  %25 = stablehlo.constant dense<0x3feffffffffffff0> : !d
  %26 = func.call @soft_mul(%24, %25) : (!d, !d) -> !d
  %27 = func.call @soft_narrow(%26) : (!d) -> !w
  %28 = stablehlo.constant dense<0x3ff0000000000008> : !d
  %29 = func.call @soft_mul(%24, %28) : (!d, !d) -> !d
  %30 = func.call @soft_narrow(%29) : (!d) -> !w
  %31 = stablehlo.compare EQ, %27, %30, UNSIGNED : (!w, !w) -> !b
  %32 = stablehlo.or %27, %4 : !w
  %33 = stablehlo.constant dense<0x3e60000000000000> : !d
  %34 = func.call @soft_lt(%24, %33) : (!d, !d) -> !b
  %35 = func.call @soft_div(%22, %23) : (!d, !d) -> !d
  %36 = stablehlo.constant dense<1> : !d
  %37 = stablehlo.subtract %35, %36 : !d
  %38 = func.call @soft_narrow(%37) : (!d) -> !w
  %39 = stablehlo.or %38, %4 : !w
  %40:2 = func.call @asif_m64_atan2_slow_0(%22, %23, %6, %27) : (!d, !d, !w, !w) -> (!b, !w)
  %41 = stablehlo.or %40#1, %4 : !w
  %42 = stablehlo.constant dense<true> : !b
  %43 = stablehlo.constant dense<false> : !b
  %44 = stablehlo.select %40#0, %42, %43 : !b, !b
  %45 = stablehlo.select %34, %39, %41 : !b, !w
  %46 = stablehlo.select %34, %42, %44 : !b, !b
  %47 = stablehlo.select %31, %32, %45 : !b, !w
  %48 = stablehlo.select %31, %42, %46 : !b, !b
  %49 = stablehlo.select %13, %21, %47 : !b, !w
  %50 = stablehlo.select %13, %42, %48 : !b, !b
  return %50, %49 : !b, !w
}
"#

end AsIf.TPU.HLO
