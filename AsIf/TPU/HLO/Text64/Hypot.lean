import AsIf.Math64.Source.Hypot
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_hypot_sum(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d, !d, !d) {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg1 : !d
  %2 = stablehlo.multiply %0, %arg1 : !d
  %3:2 = func.call @u64_mul_wide(%1, %2) : (!d, !d) -> (!d, !d)
  %4 = stablehlo.multiply %0, %arg0 : !d
  %5 = stablehlo.multiply %0, %arg0 : !d
  %6:2 = func.call @u64_mul_wide(%4, %5) : (!d, !d) -> (!d, !d)
  %7 = stablehlo.multiply %0, %arg2 : !d
  %8:2 = func.call @u128_shr(%3#0, %3#1, %7) : (!d, !d, !d) -> (!d, !d)
  %9:2 = func.call @u128_add(%6#0, %6#1, %8#0, %8#1) : (!d, !d, !d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<1> : !d
  %11 = stablehlo.multiply %0, %arg2 : !d
  %12 = stablehlo.shift_left %10, %11 : !d
  %13 = stablehlo.subtract %12, %10 : !d
  %14 = stablehlo.and %3#1, %13 : !d
  %15 = stablehlo.constant dense<44> : !d
  %16 = stablehlo.shift_right_logical %9#0, %15 : !d
  return %9#0, %9#1, %14, %16 : !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_hypot_guess(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !d {
  %0 = func.call @soft_of_u64(%arg0) : (!d) -> !d
  %1 = func.call @soft_of_u64(%arg1) : (!d) -> !d
  %2 = stablehlo.constant dense<1023> : !d
  %3 = stablehlo.subtract %2, %arg2 : !d
  %4 = stablehlo.constant dense<52> : !d
  %5 = stablehlo.shift_left %3, %4 : !d
  %6 = func.call @soft_mul(%1, %5) : (!d, !d) -> !d
  %7 = func.call @soft_mul(%0, %0) : (!d, !d) -> !d
  %8 = func.call @soft_mul(%6, %6) : (!d, !d) -> !d
  %9 = func.call @soft_add(%7, %8) : (!d, !d) -> !d
  %10 = func.call @soft_sub(%7, %9) : (!d, !d) -> !d
  %11 = func.call @soft_add(%10, %8) : (!d, !d) -> !d
  %12 = stablehlo.constant dense<0x8000000000000000> : !d
  %13 = stablehlo.xor %7, %12 : !d
  %14 = func.call @soft_fma(%0, %0, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.xor %8, %12 : !d
  %16 = func.call @soft_fma(%6, %6, %15) : (!d, !d, !d) -> !d
  %17 = func.call @soft_add(%14, %16) : (!d, !d) -> !d
  %18 = func.call @soft_add(%11, %17) : (!d, !d) -> !d
  %19 = func.call @soft_sqrt(%9) : (!d) -> !d
  %20 = stablehlo.xor %19, %12 : !d
  %21 = func.call @soft_fma(%20, %19, %9) : (!d, !d, !d) -> !d
  %22 = func.call @soft_add(%21, %18) : (!d, !d) -> !d
  %23 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %24 = func.call @soft_div(%23, %19) : (!d, !d) -> !d
  %25 = func.call @soft_mul(%22, %24) : (!d, !d) -> !d
  %26 = func.call @soft_add(%19, %25) : (!d, !d) -> !d
  %27 = stablehlo.constant dense<0x4330000000000000> : !d
  %28 = func.call @soft_lt(%26, %27) : (!d, !d) -> !b
  %29 = func.call @soft_add(%26, %27) : (!d, !d) -> !d
  %30 = stablehlo.subtract %29, %27 : !d
  %31 = stablehlo.constant dense<1074> : !d
  %32 = stablehlo.add %31, %arg3 : !d
  %33 = stablehlo.shift_left %32, %4 : !d
  %34 = stablehlo.subtract %26, %33 : !d
  %35 = stablehlo.select %28, %30, %34 : !b, !d
  return %35 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_hypot_above(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d) -> !w {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg4 : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.subtract %1, %2 : !d
  %4 = stablehlo.shift_left %3, %arg3 : !d
  %5 = stablehlo.constant dense<0> : !d
  %6:2 = func.call @u64_mul_wide(%4, %4) : (!d, !d) -> (!d, !d)
  %7 = func.call @u128_lt(%6#0, %6#1, %arg0, %arg1) : (!d, !d, !d, !d) -> !b
  %8 = stablehlo.compare EQ, %6#0, %arg0, UNSIGNED : (!d, !d) -> !b
  %9 = stablehlo.compare EQ, %6#1, %arg1, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.and %8, %9 : !b
  %11 = stablehlo.compare NE, %arg2, %5, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.and %arg4, %2 : !d
  %13 = stablehlo.compare EQ, %12, %5, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.or %11, %13 : !b
  %15 = stablehlo.and %10, %14 : !b
  %16 = stablehlo.or %7, %15 : !b
  %17 = stablehlo.convert %16 : (!b) -> !w
  return %17 : !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_hypot_search(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0x20000000000000> : !d
  %2 = stablehlo.constant dense<0> : tensor<i32>
  %3 = stablehlo.constant dense<1> : tensor<i32>
  %4 = stablehlo.constant dense<54> : tensor<i32>
  %5 = stablehlo.constant dense<0> : !w
  %6:3 = stablehlo.while(%s6_0 = %2, %s6_1 = %0, %s6_2 = %1) : tensor<i32>, !d, !d
  cond {
    %7 = stablehlo.compare LT, %s6_0, %4, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %7 : tensor<i1>
  } do {
    %8 = stablehlo.add %s6_1, %s6_2 : !d
    %9 = func.call @asif_m64_hypot_above(%arg0, %arg1, %arg2, %arg3, %8) : (!d, !d, !d, !d, !d) -> !w
    %10 = stablehlo.compare NE, %9, %5, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.add %s6_1, %s6_2 : !d
    %12 = stablehlo.select %10, %11, %s6_1 : !b, !d
    %13 = stablehlo.constant dense<1> : !d
    %14 = stablehlo.shift_right_logical %s6_2, %13 : !d
    %15 = stablehlo.add %s6_0, %3 : tensor<i32>
    stablehlo.return %15, %12, %14 : tensor<i32>, !d, !d
  }
  return %6#1 : !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_hypot_cr(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.select %3, %2, %1 : !b, !d
  %5 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.select %5, %1, %2 : !b, !d
  %7 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %8 = stablehlo.compare LE, %7, %4, UNSIGNED : (!d, !d) -> !b
  %9 = stablehlo.compare EQ, %4, %7, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.compare EQ, %6, %7, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %7, %12 : !b, !d
  %14 = stablehlo.constant dense<52> : !d
  %15 = stablehlo.shift_right_logical %4, %14 : !d
  %16 = stablehlo.shift_right_logical %6, %14 : !d
  %17 = stablehlo.constant dense<0xfffffffffffff> : !d
  %18 = stablehlo.and %4, %17 : !d
  %19 = stablehlo.and %6, %17 : !d
  %20 = stablehlo.constant dense<0> : !d
  %21 = stablehlo.compare NE, %15, %20, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0x10000000000000> : !d
  %23 = stablehlo.add %18, %22 : !d
  %24 = stablehlo.constant dense<1> : !d
  %25 = stablehlo.subtract %15, %24 : !d
  %26 = stablehlo.select %21, %23, %18 : !b, !d
  %27 = stablehlo.select %21, %25, %15 : !b, !d
  %28 = stablehlo.compare NE, %16, %20, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.add %19, %22 : !d
  %30 = stablehlo.subtract %16, %24 : !d
  %31 = stablehlo.select %28, %29, %19 : !b, !d
  %32 = stablehlo.select %28, %30, %16 : !b, !d
  %33 = stablehlo.subtract %27, %32 : !d
  %34 = stablehlo.constant dense<26> : !d
  %35 = stablehlo.compare LT, %34, %33, UNSIGNED : (!d, !d) -> !b
  %36 = stablehlo.compare EQ, %6, %20, UNSIGNED : (!d, !d) -> !b
  %37 = stablehlo.or %35, %36 : !b
  %38:4 = func.call @asif_m64_hypot_sum(%26, %31, %33) : (!d, !d, !d) -> (!d, !d, !d, !d)
  %39 = func.call @asif_m64_hypot_guess(%26, %31, %33, %38#3) : (!d, !d, !d, !d) -> !d
  %40 = stablehlo.constant dense<0x40000000000000> : !d
  %41 = stablehlo.compare LT, %39, %40, UNSIGNED : (!d, !d) -> !b
  %42 = func.call @asif_m64_hypot_above(%38#0, %38#1, %38#2, %38#3, %39) : (!d, !d, !d, !d, !d) -> !w
  %43 = stablehlo.constant dense<0> : !w
  %44 = stablehlo.compare NE, %42, %43, UNSIGNED : (!w, !w) -> !b
  %45 = stablehlo.and %41, %44 : !b
  %46 = stablehlo.add %39, %24 : !d
  %47 = func.call @asif_m64_hypot_above(%38#0, %38#1, %38#2, %38#3, %46) : (!d, !d, !d, !d, !d) -> !w
  %48 = stablehlo.compare NE, %47, %43, UNSIGNED : (!w, !w) -> !b
  %49 = stablehlo.not %48 : !b
  %50 = stablehlo.and %45, %49 : !b
  %51 = stablehlo.not %50 : !b
  %52 = func.call @asif_m64_hypot_search(%38#0, %38#1, %38#2, %38#3) : (!d, !d, !d, !d) -> !d
  %53 = stablehlo.select %51, %52, %39 : !b, !d
  %54 = stablehlo.add %27, %38#3 : !d
  %55 = stablehlo.shift_left %54, %14 : !d
  %56 = stablehlo.add %55, %53 : !d
  %57 = stablehlo.compare LT, %56, %7, UNSIGNED : (!d, !d) -> !b
  %58 = stablehlo.select %57, %56, %7 : !b, !d
  %59 = stablehlo.select %37, %4, %58 : !b, !d
  %60 = stablehlo.select %8, %13, %59 : !b, !d
  return %60 : !d
}
"#

end AsIf.TPU.HLO
