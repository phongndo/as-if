import AsIf.Math64.Source.Rsqrt
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_rsqrt_guess(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %1 = stablehlo.add %arg0, %0 : !d
  %2 = stablehlo.constant dense<52> : !d
  %3 = stablehlo.shift_left %arg1, %2 : !d
  %4 = stablehlo.add %1, %3 : !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = func.call @soft_sqrt(%4) : (!d) -> !d
  %7 = func.call @soft_div(%5, %6) : (!d, !d) -> !d
  %8 = func.call @soft_mul(%7, %7) : (!d, !d) -> !d
  %9 = stablehlo.constant dense<0x8000000000000000> : !d
  %10 = stablehlo.xor %4, %9 : !d
  %11 = stablehlo.xor %8, %9 : !d
  %12 = func.call @soft_fma(%7, %7, %11) : (!d, !d, !d) -> !d
  %13 = stablehlo.xor %4, %9 : !d
  %14 = func.call @soft_fma(%13, %8, %5) : (!d, !d, !d) -> !d
  %15 = func.call @soft_fma(%10, %12, %14) : (!d, !d, !d) -> !d
  %16 = func.call @soft_mul(%0, %7) : (!d, !d) -> !d
  %17 = func.call @soft_fma(%16, %15, %7) : (!d, !d, !d) -> !d
  %18 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %19 = stablehlo.subtract %17, %18 : !d
  return %19 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_rsqrt_above(%arg0: !d, %arg1: !d) -> !w {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg1 : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.subtract %1, %2 : !d
  %4 = stablehlo.constant dense<0> : !d
  %5:2 = func.call @u64_mul_wide(%3, %3) : (!d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_mul_high(%5#0, %5#1, %arg0) : (!d, !d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<32> : !d
  %8 = stablehlo.shift_right_logical %6#0, %7 : !d
  %9 = stablehlo.compare EQ, %4, %4, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.compare EQ, %8, %4, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.and %9, %10 : !b
  %12 = stablehlo.convert %11 : (!b) -> !w
  return %12 : !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_rsqrt_search(%arg0: !d) -> !d {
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
    %9 = func.call @asif_m64_rsqrt_above(%arg0, %8) : (!d, !d) -> !w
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

hlo_lift Text64 r#"func.func private @as_if_rsqrt_cr(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = func.call @soft_sqrt(%arg0) : (!d) -> !d
  %6 = func.call @soft_div(%4, %5) : (!d, !d) -> !d
  %7:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %8 = stablehlo.constant dense<2> : !d
  %9 = stablehlo.remainder %7#1, %8 : !d
  %10 = stablehlo.shift_left %7#0, %9 : !d
  %11 = func.call @asif_m64_rsqrt_guess(%7#0, %9) : (!d, !d) -> !d
  %12 = stablehlo.constant dense<0x40000000000000> : !d
  %13 = stablehlo.compare LT, %11, %12, UNSIGNED : (!d, !d) -> !b
  %14 = func.call @asif_m64_rsqrt_above(%10, %11) : (!d, !d) -> !w
  %15 = stablehlo.constant dense<0> : !w
  %16 = stablehlo.compare NE, %14, %15, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.and %13, %16 : !b
  %18 = stablehlo.add %11, %1 : !d
  %19 = func.call @asif_m64_rsqrt_above(%10, %18) : (!d, !d) -> !w
  %20 = stablehlo.compare NE, %19, %15, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.not %20 : !b
  %22 = stablehlo.and %17, %21 : !b
  %23 = stablehlo.not %22 : !b
  %24 = func.call @asif_m64_rsqrt_search(%10) : (!d) -> !d
  %25 = stablehlo.select %23, %24, %11 : !b, !d
  %26 = stablehlo.constant dense<1558> : !d
  %27 = stablehlo.divide %7#1, %8 : !d
  %28 = stablehlo.subtract %26, %27 : !d
  %29 = stablehlo.constant dense<52> : !d
  %30 = stablehlo.shift_left %28, %29 : !d
  %31 = stablehlo.add %30, %25 : !d
  %32 = stablehlo.select %3, %6, %31 : !b, !d
  return %32 : !d
}
"#

end AsIf.TPU.HLO
