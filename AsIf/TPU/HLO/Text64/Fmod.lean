import AsIf.Math64.Source.Fmod
import AsIf.TPU.HLO.Bounds
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_wide_mod(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<12> : !d
  %1 = stablehlo.compare LT, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.shift_left %arg0, %arg1 : !d
  %3 = stablehlo.constant dense<0> : !d
  %4 = stablehlo.compare EQ, %arg2, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<1> : !d
  %6 = stablehlo.select %4, %5, %arg2 : !b, !d
  %7 = stablehlo.remainder %2, %6 : !d
  %8 = stablehlo.select %4, %2, %7 : !b, !d
  %9:2 = func.call @u128_shl(%3, %arg0, %arg1) : (!d, !d, !d) -> (!d, !d)
  %10:3 = func.call @u128_divide(%9#0, %9#1, %arg2) : (!d, !d, !d) -> (!d, !d, !d)
  %11 = stablehlo.select %1, %8, %10#2 : !b, !d
  return %11 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_exact_code(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.or %arg0, %0 : !d
  %2 = stablehlo.count_leading_zeros %1 : !d
  %3 = stablehlo.convert %2 : (!d) -> !w
  %4 = stablehlo.bitcast_convert %3 : (!w) -> !s
  %5 = stablehlo.convert %4 : (!s) -> !l
  %6 = stablehlo.bitcast_convert %5 : (!l) -> !d
  %7 = stablehlo.constant dense<11> : !d
  %8 = stablehlo.subtract %6, %7 : !d
  %9 = stablehlo.compare LT, %arg1, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.shift_left %arg0, %arg1 : !d
  %11 = stablehlo.subtract %arg1, %8 : !d
  %12 = stablehlo.constant dense<52> : !d
  %13 = stablehlo.shift_left %11, %12 : !d
  %14 = stablehlo.shift_left %arg0, %8 : !d
  %15 = stablehlo.add %13, %14 : !d
  %16 = stablehlo.select %9, %10, %15 : !b, !d
  return %16 : !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_fmod_cr(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %5 = stablehlo.compare LE, %2, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.compare LT, %4, %2, UNSIGNED : (!d, !d) -> !b
  %9 = stablehlo.or %7, %8 : !b
  %10 = stablehlo.constant dense<0> : !d
  %11 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %9, %11 : !b
  %13 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %14 = func.call @soft_div(%13, %13) : (!d, !d) -> !d
  %15 = stablehlo.constant dense<52> : !d
  %16 = stablehlo.shift_right_logical %1, %15 : !d
  %17 = stablehlo.shift_right_logical %2, %15 : !d
  %18 = stablehlo.constant dense<0xfffffffffffff> : !d
  %19 = stablehlo.and %1, %18 : !d
  %20 = stablehlo.and %2, %18 : !d
  %21 = stablehlo.compare NE, %16, %10, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0x10000000000000> : !d
  %23 = stablehlo.add %19, %22 : !d
  %24 = stablehlo.constant dense<1> : !d
  %25 = stablehlo.subtract %16, %24 : !d
  %26 = stablehlo.select %21, %23, %19 : !b, !d
  %27 = stablehlo.select %21, %25, %16 : !b, !d
  %28 = stablehlo.compare NE, %17, %10, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.add %20, %22 : !d
  %30 = stablehlo.subtract %17, %24 : !d
  %31 = stablehlo.select %28, %29, %20 : !b, !d
  %32 = stablehlo.select %28, %30, %17 : !b, !d
  %33 = stablehlo.subtract %27, %32 : !d
  %34 = stablehlo.constant dense<64> : !d
  %35 = stablehlo.divide %33, %34 : !d
  %36 = stablehlo.convert %35 : (!d) -> !w
  %37 = stablehlo.constant dense<0> : !w
  %38 = stablehlo.constant dense<0> : tensor<i32>
  %39 = stablehlo.constant dense<1> : tensor<i32>
  %40 = stablehlo.constant dense<32> : tensor<i32>
  %41:3 = stablehlo.while(%s41_0 = %38, %s41_1 = %37, %s41_2 = %26) : tensor<i32>, !w, !d
  cond {
    %42 = stablehlo.compare LT, %s41_0, %40, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %42 : tensor<i1>
  } do {
    %43 = func.call @asif_m64_wide_mod(%s41_2, %34, %31) : (!d, !d, !d) -> !d
    %44 = stablehlo.add %37, %s41_1 : !w
    %45 = stablehlo.bitcast_convert %44 : (!w) -> !s
    %46 = stablehlo.bitcast_convert %36 : (!w) -> !s
    %47 = stablehlo.compare LT, %45, %46, SIGNED : (!s, !s) -> !b
    %48 = stablehlo.select %47, %43, %s41_2 : !b, !d
    %49 = stablehlo.add %s41_0, %39 : tensor<i32>
    %50 = stablehlo.constant dense<1> : !w
    %51 = stablehlo.add %s41_1, %50 : !w
    stablehlo.return %49, %51, %48 : tensor<i32>, !w, !d
  }
  %52 = stablehlo.remainder %33, %34 : !d
  %53 = func.call @asif_m64_wide_mod(%41#2, %52, %31) : (!d, !d, !d) -> !d
  %54 = stablehlo.constant dense<0x8000000000000000> : !d
  %55 = stablehlo.and %arg0, %54 : !d
  %56 = stablehlo.compare EQ, %53, %10, UNSIGNED : (!d, !d) -> !b
  %57 = func.call @asif_m64_exact_code(%53, %32) : (!d, !d) -> !d
  %58 = stablehlo.add %55, %57 : !d
  %59 = stablehlo.select %56, %55, %58 : !b, !d
  %60 = stablehlo.select %12, %14, %59 : !b, !d
  %61 = stablehlo.select %6, %arg0, %60 : !b, !d
  return %61 : !d
}
"# using fmod_steps

end AsIf.TPU.HLO
