import AsIf.Math64.Source.Fmodf
import AsIf.TPU.HLO.Bounds
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft32
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_shift_mod(%arg0: !d, %arg1: !w, %arg2: !d) -> !d {
  %0 = stablehlo.convert %arg1 : (!w) -> !d
  %1 = stablehlo.shift_left %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %arg2, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<1> : !d
  %5 = stablehlo.select %3, %4, %arg2 : !b, !d
  %6 = stablehlo.remainder %1, %5 : !d
  %7 = stablehlo.select %3, %1, %6 : !b, !d
  return %7 : !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_fmodf_cr(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LE, %2, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.compare LE, %4, %1, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.compare LT, %4, %2, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.or %7, %8 : !b
  %10 = stablehlo.constant dense<0> : !w
  %11 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.or %9, %11 : !b
  %13 = func.call @soft32_mul(%arg0, %arg1) : (!w, !w) -> !w
  %14 = func.call @soft32_div(%13, %13) : (!w, !w) -> !w
  %15 = stablehlo.constant dense<23> : !w
  %16 = stablehlo.shift_right_logical %1, %15 : !w
  %17 = stablehlo.shift_right_logical %2, %15 : !w
  %18 = stablehlo.constant dense<0x7fffff> : !w
  %19 = stablehlo.and %1, %18 : !w
  %20 = stablehlo.convert %19 : (!w) -> !d
  %21 = stablehlo.and %2, %18 : !w
  %22 = stablehlo.convert %21 : (!w) -> !d
  %23 = stablehlo.compare NE, %16, %10, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.constant dense<0x800000> : !d
  %25 = stablehlo.add %20, %24 : !d
  %26 = stablehlo.constant dense<1> : !w
  %27 = stablehlo.subtract %16, %26 : !w
  %28 = stablehlo.select %23, %25, %20 : !b, !d
  %29 = stablehlo.select %23, %27, %16 : !b, !w
  %30 = stablehlo.compare NE, %17, %10, UNSIGNED : (!w, !w) -> !b
  %31 = stablehlo.add %22, %24 : !d
  %32 = stablehlo.subtract %17, %26 : !w
  %33 = stablehlo.select %30, %31, %22 : !b, !d
  %34 = stablehlo.select %30, %32, %17 : !b, !w
  %35 = stablehlo.subtract %29, %34 : !w
  %36 = stablehlo.constant dense<40> : !w
  %37 = stablehlo.divide %35, %36 : !w
  %38 = stablehlo.constant dense<0> : tensor<i32>
  %39 = stablehlo.constant dense<1> : tensor<i32>
  %40 = stablehlo.constant dense<7> : tensor<i32>
  %41:3 = stablehlo.while(%s41_0 = %38, %s41_1 = %10, %s41_2 = %28) : tensor<i32>, !w, !d
  cond {
    %42 = stablehlo.compare LT, %s41_0, %40, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %42 : tensor<i1>
  } do {
    %43 = func.call @asif_m64_shift_mod(%s41_2, %36, %33) : (!d, !w, !d) -> !d
    %44 = stablehlo.add %10, %s41_1 : !w
    %45 = stablehlo.bitcast_convert %44 : (!w) -> !s
    %46 = stablehlo.bitcast_convert %37 : (!w) -> !s
    %47 = stablehlo.compare LT, %45, %46, SIGNED : (!s, !s) -> !b
    %48 = stablehlo.select %47, %43, %s41_2 : !b, !d
    %49 = stablehlo.add %s41_0, %39 : tensor<i32>
    %50 = stablehlo.add %s41_1, %26 : !w
    stablehlo.return %49, %50, %48 : tensor<i32>, !w, !d
  }
  %51 = stablehlo.remainder %35, %36 : !w
  %52 = func.call @asif_m64_shift_mod(%41#2, %51, %33) : (!d, !w, !d) -> !d
  %53 = func.call @soft_of_u64(%52) : (!d) -> !d
  %54 = stablehlo.constant dense<874> : !w
  %55 = stablehlo.add %34, %54 : !w
  %56 = stablehlo.convert %55 : (!w) -> !d
  %57 = stablehlo.constant dense<52> : !d
  %58 = stablehlo.shift_left %56, %57 : !d
  %59 = func.call @soft_mul(%53, %58) : (!d, !d) -> !d
  %60 = func.call @soft_narrow(%59) : (!d) -> !w
  %61 = stablehlo.constant dense<0x80000000> : !w
  %62 = stablehlo.and %arg0, %61 : !w
  %63 = stablehlo.or %60, %62 : !w
  %64 = stablehlo.select %12, %14, %63 : !b, !w
  %65 = stablehlo.select %6, %arg0, %64 : !b, !w
  return %65 : !w
}
"# using fmodf_steps

end AsIf.TPU.HLO
