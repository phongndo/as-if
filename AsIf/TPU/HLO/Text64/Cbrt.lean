import AsIf.Math64.Source.Cbrt
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_cbrt_guess(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %1 = stablehlo.add %arg0, %0 : !d
  %2 = stablehlo.add %arg0, %0 : !d
  %3 = stablehlo.constant dense<52> : !d
  %4 = stablehlo.shift_left %arg1, %3 : !d
  %5 = stablehlo.add %2, %4 : !d
  %6 = func.call @soft_mul(%1, %1) : (!d, !d) -> !d
  %7 = stablehlo.constant dense<0x3fa99154744057f5> : !d
  %8 = stablehlo.constant dense<0x8000000000000000> : !d
  %9 = stablehlo.xor %7, %8 : !d
  %10 = stablehlo.constant dense<0x3fd456220696234c> : !d
  %11 = func.call @soft_fma(%1, %9, %10) : (!d, !d, !d) -> !d
  %12 = stablehlo.constant dense<0x3fe9eb31f3076e9a> : !d
  %13 = stablehlo.xor %12, %8 : !d
  %14 = stablehlo.constant dense<0x3ff8ab91ba763fe7> : !d
  %15 = func.call @soft_fma(%1, %13, %14) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%11, %6, %15) : (!d, !d, !d) -> !d
  %17 = func.call @soft_mul(%1, %16) : (!d, !d) -> !d
  %18 = stablehlo.xor %17, %8 : !d
  %19 = func.call @soft_mul(%16, %16) : (!d, !d) -> !d
  %20 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %21 = func.call @soft_fma(%18, %19, %20) : (!d, !d, !d) -> !d
  %22 = func.call @soft_mul(%16, %21) : (!d, !d) -> !d
  %23 = stablehlo.constant dense<0x3fcc71c71c71c71c> : !d
  %24 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %25 = func.call @soft_fma(%21, %23, %24) : (!d, !d, !d) -> !d
  %26 = func.call @soft_fma(%22, %25, %16) : (!d, !d, !d) -> !d
  %27 = stablehlo.constant dense<[0x3ff0000000000000, 0x3fe965fea53d6e3d, 0x3fe428a2f98d728b]> : tensor<3xui64>
  %28 = stablehlo.reshape %arg1 : (!d) -> !d1
  %29 = "stablehlo.gather"(%27, %28) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<3xui64>, !d1) -> !d
  %30 = stablehlo.constant dense<3> : !d
  %31 = stablehlo.compare LT, %arg1, %30, UNSIGNED : (!d, !d) -> !b
  %32 = stablehlo.constant dense<0> : !d
  %33 = stablehlo.select %31, %29, %32 : !b, !d
  %34 = func.call @soft_mul(%26, %33) : (!d, !d) -> !d
  %35 = func.call @soft_mul(%34, %34) : (!d, !d) -> !d
  %36 = func.call @soft_mul(%5, %35) : (!d, !d) -> !d
  %37 = func.call @soft_mul(%36, %36) : (!d, !d) -> !d
  %38 = stablehlo.xor %37, %8 : !d
  %39 = func.call @soft_fma(%36, %36, %38) : (!d, !d, !d) -> !d
  %40 = stablehlo.xor %39, %8 : !d
  %41 = stablehlo.xor %37, %8 : !d
  %42 = func.call @soft_fma(%41, %36, %5) : (!d, !d, !d) -> !d
  %43 = func.call @soft_fma(%40, %36, %42) : (!d, !d, !d) -> !d
  %44 = func.call @soft_mul(%35, %24) : (!d, !d) -> !d
  %45 = func.call @soft_fma(%43, %44, %36) : (!d, !d, !d) -> !d
  %46 = stablehlo.subtract %45, %0 : !d
  return %46 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_cbrt_above(%arg0: !d, %arg1: !d) -> !w {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg1 : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.subtract %1, %2 : !d
  %4 = stablehlo.constant dense<0> : !d
  %5:2 = func.call @u64_mul_wide(%3, %3) : (!d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_mul_high(%5#0, %5#1, %3) : (!d, !d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<43> : !d
  %8 = stablehlo.shift_left %4, %7 : !d
  %9 = stablehlo.constant dense<21> : !d
  %10 = stablehlo.shift_right_logical %arg0, %9 : !d
  %11 = stablehlo.or %8, %10 : !d
  %12 = stablehlo.shift_left %arg0, %7 : !d
  %13 = func.call @u128_lt(%6#0, %6#1, %11, %12) : (!d, !d, !d, !d) -> !b
  %14 = stablehlo.convert %13 : (!b) -> !w
  return %14 : !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_cbrt_search(%arg0: !d) -> !d {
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
    %9 = func.call @asif_m64_cbrt_above(%arg0, %8) : (!d, !d) -> !w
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

hlo_lift Text64 r#"func.func private @as_if_cbrt_cr(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %3 = stablehlo.constant dense<1> : !d
  %4 = stablehlo.subtract %1, %3 : !d
  %5 = stablehlo.compare LE, %2, %4, UNSIGNED : (!d, !d) -> !b
  %6 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %7:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %8 = stablehlo.constant dense<3> : !d
  %9 = stablehlo.divide %7#1, %8 : !d
  %10 = stablehlo.remainder %7#1, %8 : !d
  %11 = stablehlo.shift_left %7#0, %10 : !d
  %12 = func.call @asif_m64_cbrt_guess(%7#0, %10) : (!d, !d) -> !d
  %13 = stablehlo.constant dense<0x40000000000000> : !d
  %14 = stablehlo.compare LT, %12, %13, UNSIGNED : (!d, !d) -> !b
  %15 = func.call @asif_m64_cbrt_above(%11, %12) : (!d, !d) -> !w
  %16 = stablehlo.constant dense<0> : !w
  %17 = stablehlo.compare NE, %15, %16, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.and %14, %17 : !b
  %19 = stablehlo.add %12, %3 : !d
  %20 = func.call @asif_m64_cbrt_above(%11, %19) : (!d, !d) -> !w
  %21 = stablehlo.compare NE, %20, %16, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.not %21 : !b
  %23 = stablehlo.and %18, %22 : !b
  %24 = stablehlo.not %23 : !b
  %25 = func.call @asif_m64_cbrt_search(%11) : (!d) -> !d
  %26 = stablehlo.select %24, %25, %12 : !b, !d
  %27 = stablehlo.constant dense<0x8000000000000000> : !d
  %28 = stablehlo.and %arg0, %27 : !d
  %29 = stablehlo.constant dense<664> : !d
  %30 = stablehlo.add %9, %29 : !d
  %31 = stablehlo.constant dense<52> : !d
  %32 = stablehlo.shift_left %30, %31 : !d
  %33 = stablehlo.add %28, %32 : !d
  %34 = stablehlo.add %33, %26 : !d
  %35 = stablehlo.select %5, %6, %34 : !b, !d
  return %35 : !d
}
"#

end AsIf.TPU.HLO
