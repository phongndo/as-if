import AsIf.TPU.HLO.Exec

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @u128_shr(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.shift_left %arg0, %0 : !d
  %2 = stablehlo.constant dense<63> : !d
  %3 = stablehlo.subtract %2, %arg2 : !d
  %4 = stablehlo.shift_left %1, %3 : !d
  %5 = stablehlo.shift_right_logical %arg1, %arg2 : !d
  %6 = stablehlo.or %5, %4 : !d
  %7 = stablehlo.constant dense<64> : !d
  %8 = stablehlo.subtract %arg2, %7 : !d
  %9 = stablehlo.shift_right_logical %arg0, %8 : !d
  %10 = stablehlo.or %6, %9 : !d
  %11 = stablehlo.shift_right_logical %arg0, %arg2 : !d
  return %11, %10 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @u128_shl(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.shift_right_logical %arg1, %0 : !d
  %2 = stablehlo.constant dense<63> : !d
  %3 = stablehlo.subtract %2, %arg2 : !d
  %4 = stablehlo.shift_right_logical %1, %3 : !d
  %5 = stablehlo.shift_left %arg0, %arg2 : !d
  %6 = stablehlo.or %5, %4 : !d
  %7 = stablehlo.constant dense<64> : !d
  %8 = stablehlo.subtract %arg2, %7 : !d
  %9 = stablehlo.shift_left %arg1, %8 : !d
  %10 = stablehlo.or %6, %9 : !d
  %11 = stablehlo.shift_left %arg1, %arg2 : !d
  return %10, %11 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @u128_add(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0 = stablehlo.add %arg1, %arg3 : !d
  %1 = stablehlo.compare LT, %0, %arg1, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.convert %1 : (!b) -> !d
  %3 = stablehlo.add %arg0, %arg2 : !d
  %4 = stablehlo.add %3, %2 : !d
  return %4, %0 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @u128_lt(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !b {
  %0 = stablehlo.compare EQ, %arg0, %arg2, UNSIGNED : (!d, !d) -> !b
  %1 = stablehlo.compare LT, %arg1, %arg3, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.and %0, %1 : !b
  %3 = stablehlo.compare LT, %arg0, %arg2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.or %3, %2 : !b
  return %4 : !b
}
"#

hlo_lift Text64 r#"func.func private @u128_sub(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0 = stablehlo.compare LT, %arg1, %arg3, UNSIGNED : (!d, !d) -> !b
  %1 = stablehlo.convert %0 : (!b) -> !d
  %2 = stablehlo.subtract %arg0, %arg2 : !d
  %3 = stablehlo.subtract %2, %1 : !d
  %4 = stablehlo.subtract %arg1, %arg3 : !d
  return %3, %4 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @u64_mul_wide(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0xffffffff> : !d
  %1 = stablehlo.constant dense<32> : !d
  %2 = stablehlo.and %arg0, %0 : !d
  %3 = stablehlo.shift_right_logical %arg0, %1 : !d
  %4 = stablehlo.and %arg1, %0 : !d
  %5 = stablehlo.shift_right_logical %arg1, %1 : !d
  %6 = stablehlo.multiply %2, %4 : !d
  %7 = stablehlo.multiply %3, %4 : !d
  %8 = stablehlo.shift_right_logical %6, %1 : !d
  %9 = stablehlo.add %7, %8 : !d
  %10 = stablehlo.multiply %2, %5 : !d
  %11 = stablehlo.and %9, %0 : !d
  %12 = stablehlo.add %10, %11 : !d
  %13 = stablehlo.multiply %3, %5 : !d
  %14 = stablehlo.shift_right_logical %9, %1 : !d
  %15 = stablehlo.add %13, %14 : !d
  %16 = stablehlo.shift_right_logical %12, %1 : !d
  %17 = stablehlo.add %15, %16 : !d
  %18 = stablehlo.shift_left %12, %1 : !d
  %19 = stablehlo.and %6, %0 : !d
  %20 = stablehlo.or %18, %19 : !d
  return %17, %20 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @u128_divide(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare EQ, %arg2, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.select %1, %2, %arg2 : !b, !d
  %4 = stablehlo.divide %arg0, %3 : !d
  %5 = stablehlo.remainder %arg0, %3 : !d
  %6 = stablehlo.constant dense<0> : tensor<i32>
  %7 = stablehlo.constant dense<1> : tensor<i32>
  %8 = stablehlo.constant dense<64> : tensor<i32>
  %9:3 = stablehlo.while(%s9_0 = %6, %s9_1 = %arg1, %s9_2 = %5) : tensor<i32>, !d, !d
  cond {
    %10 = stablehlo.compare LT, %s9_0, %8, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %10 : tensor<i1>
  } do {
    %11 = stablehlo.constant dense<0x7fffffffffffffff> : !d
    %12 = stablehlo.compare LT, %11, %s9_2, UNSIGNED : (!d, !d) -> !b
    %13 = stablehlo.shift_left %s9_2, %2 : !d
    %14 = stablehlo.constant dense<63> : !d
    %15 = stablehlo.shift_right_logical %s9_1, %14 : !d
    %16 = stablehlo.or %13, %15 : !d
    %17 = stablehlo.compare LE, %3, %16, UNSIGNED : (!d, !d) -> !b
    %18 = stablehlo.or %12, %17 : !b
    %19 = stablehlo.subtract %16, %3 : !d
    %20 = stablehlo.select %18, %19, %16 : !b, !d
    %21 = stablehlo.shift_left %s9_1, %2 : !d
    %22 = stablehlo.convert %18 : (!b) -> !d
    %23 = stablehlo.or %21, %22 : !d
    %24 = stablehlo.add %s9_0, %7 : tensor<i32>
    stablehlo.return %24, %23, %20 : tensor<i32>, !d, !d
  }
  %25 = stablehlo.select %1, %0, %4 : !b, !d
  %26 = stablehlo.select %1, %0, %9#1 : !b, !d
  %27 = stablehlo.select %1, %arg1, %9#2 : !b, !d
  return %25, %26, %27 : !d, !d, !d
}
"#

end AsIf.TPU.HLO
