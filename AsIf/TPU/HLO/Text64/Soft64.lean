import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.SoftFused64
import AsIf.TPU.HLO.SoftQuotient64
import AsIf.TPU.HLO.SoftSmall64
import AsIf.TPU.HLO.Text64.FmaCore
import AsIf.TPU.HLO.Text64.Wide
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @soft_nan(%arg0: !d) -> !b {
  %0 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %1 = stablehlo.compare LT, %0, %arg0, UNSIGNED : (!d, !d) -> !b
  return %1 : !b
}
"#

hlo_lift Text64 r#"func.func private @soft_term(%arg0: !d, %arg1: !d) -> (!d, !d, !d, !d) {
  %0:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0> : !d
  %2 = stablehlo.constant dense<8> : !d
  %3 = stablehlo.shift_left %0#0, %2 : !d
  %4 = stablehlo.constant dense<1126> : !d
  %5 = stablehlo.add %0#1, %4 : !d
  return %3, %1, %5, %arg1 : !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @soft_sum(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d) {
  %0 = stablehlo.compare LT, %arg2, %arg6, UNSIGNED : (!d, !d) -> !b
  %1:4 = func.call @asif_m64_add_odd(%arg4, %arg5, %arg6, %arg7, %arg0, %arg1, %arg2, %arg3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %2:4 = func.call @asif_m64_add_odd(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6, %arg7) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %3 = stablehlo.select %0, %1#0, %2#0 : !b, !d
  %4 = stablehlo.select %0, %1#1, %2#1 : !b, !d
  %5 = stablehlo.select %0, %1#2, %2#2 : !b, !d
  %6 = stablehlo.select %0, %1#3, %2#3 : !b, !d
  return %3, %4, %5, %6 : !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @soft_store(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.and %1, %2 : !b
  %4 = func.call @asif_m64_zeros(%arg0, %arg1) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<1> : !d
  %6 = stablehlo.subtract %4, %5 : !d
  %7:2 = func.call @u128_shl(%arg0, %arg1, %6) : (!d, !d, !d) -> (!d, !d)
  %8 = stablehlo.subtract %arg2, %6 : !d
  %9 = func.call @asif_m64_round_even(%7#0, %7#1, %8) : (!d, !d, !d) -> !d
  %10 = stablehlo.add %arg3, %9 : !d
  %11 = stablehlo.select %3, %0, %10 : !b, !d
  return %11 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_add(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.and %arg0, %3 : !d
  %5 = stablehlo.and %arg1, %3 : !d
  %6 = func.call @soft_nan(%1) : (!d) -> !b
  %7 = func.call @soft_nan(%2) : (!d) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.compare NE, %4, %5, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.and %12, %13 : !b
  %15 = stablehlo.select %14, %9, %arg0 : !b, !d
  %16 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0> : !d
  %18 = stablehlo.compare EQ, %1, %17, UNSIGNED : (!d, !d) -> !b
  %19 = stablehlo.compare EQ, %2, %17, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.and %arg0, %arg1 : !d
  %21 = stablehlo.select %19, %20, %arg1 : !b, !d
  %22 = stablehlo.compare EQ, %2, %17, UNSIGNED : (!d, !d) -> !b
  %23:4 = func.call @soft_term(%1, %4) : (!d, !d) -> (!d, !d, !d, !d)
  %24:4 = func.call @soft_term(%2, %5) : (!d, !d) -> (!d, !d, !d, !d)
  %25:4 = func.call @soft_sum(%23#0, %23#1, %23#2, %23#3, %24#0, %24#1, %24#2, %24#3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %26 = func.call @soft_store(%25#0, %25#1, %25#2, %25#3) : (!d, !d, !d, !d) -> !d
  %27 = stablehlo.select %22, %arg0, %26 : !b, !d
  %28 = stablehlo.select %18, %21, %27 : !b, !d
  %29 = stablehlo.select %16, %arg1, %28 : !b, !d
  %30 = stablehlo.select %11, %15, %29 : !b, !d
  %31 = stablehlo.select %8, %9, %30 : !b, !d
  return %31 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_product(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d, !d, !d) {
  %0:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %1:2 = func.call @asif_m64_normalize(%arg1) : (!d) -> (!d, !d)
  %2:2 = func.call @u64_mul_wide(%0#0, %1#0) : (!d, !d) -> (!d, !d)
  %3 = stablehlo.constant dense<20> : !d
  %4 = stablehlo.shift_left %2#0, %3 : !d
  %5 = stablehlo.constant dense<44> : !d
  %6 = stablehlo.shift_right_logical %2#1, %5 : !d
  %7 = stablehlo.or %4, %6 : !d
  %8 = stablehlo.shift_left %2#1, %3 : !d
  %9 = stablehlo.add %0#1, %1#1 : !d
  %10 = stablehlo.constant dense<52> : !d
  %11 = stablehlo.add %9, %10 : !d
  return %7, %8, %11, %arg2 : !d, !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @soft_mul(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.xor %arg0, %arg1 : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.and %3, %4 : !d
  %6 = func.call @soft_nan(%1) : (!d) -> !b
  %7 = func.call @soft_nan(%2) : (!d) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.or %11, %12 : !b
  %14 = stablehlo.constant dense<0> : !d
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.or %5, %10 : !d
  %19 = stablehlo.select %17, %9, %18 : !b, !d
  %20 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.or %20, %21 : !b
  %23:4 = func.call @soft_product(%1, %2, %5) : (!d, !d, !d) -> (!d, !d, !d, !d)
  %24 = func.call @soft_store(%23#0, %23#1, %23#2, %23#3) : (!d, !d, !d, !d) -> !d
  %25 = stablehlo.select %22, %5, %24 : !b, !d
  %26 = stablehlo.select %13, %19, %25 : !b, !d
  %27 = stablehlo.select %8, %9, %26 : !b, !d
  return %27 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_fma(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.and %arg2, %0 : !d
  %4 = stablehlo.xor %arg0, %arg1 : !d
  %5 = stablehlo.constant dense<0x8000000000000000> : !d
  %6 = stablehlo.and %4, %5 : !d
  %7 = stablehlo.and %arg2, %5 : !d
  %8 = func.call @soft_nan(%1) : (!d) -> !b
  %9 = func.call @soft_nan(%2) : (!d) -> !b
  %10 = stablehlo.or %8, %9 : !b
  %11 = func.call @soft_nan(%3) : (!d) -> !b
  %12 = stablehlo.or %10, %11 : !b
  %13 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %14 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.constant dense<0> : !d
  %19 = stablehlo.compare EQ, %1, %18, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.compare EQ, %2, %18, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.or %19, %20 : !b
  %22 = stablehlo.compare EQ, %3, %14, UNSIGNED : (!d, !d) -> !b
  %23 = stablehlo.compare NE, %6, %7, UNSIGNED : (!d, !d) -> !b
  %24 = stablehlo.and %22, %23 : !b
  %25 = stablehlo.or %21, %24 : !b
  %26 = stablehlo.or %6, %14 : !d
  %27 = stablehlo.select %25, %13, %26 : !b, !d
  %28 = stablehlo.compare EQ, %3, %14, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.compare EQ, %1, %18, UNSIGNED : (!d, !d) -> !b
  %30 = stablehlo.compare EQ, %2, %18, UNSIGNED : (!d, !d) -> !b
  %31 = stablehlo.or %29, %30 : !b
  %32 = stablehlo.compare EQ, %3, %18, UNSIGNED : (!d, !d) -> !b
  %33 = stablehlo.and %6, %7 : !d
  %34 = stablehlo.select %32, %33, %arg2 : !b, !d
  %35:4 = func.call @soft_product(%1, %2, %6) : (!d, !d, !d) -> (!d, !d, !d, !d)
  %36 = stablehlo.compare EQ, %3, %18, UNSIGNED : (!d, !d) -> !b
  %37:4 = func.call @soft_term(%3, %7) : (!d, !d) -> (!d, !d, !d, !d)
  %38:4 = func.call @soft_sum(%35#0, %35#1, %35#2, %35#3, %37#0, %37#1, %37#2, %37#3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %39 = stablehlo.select %36, %35#0, %38#0 : !b, !d
  %40 = stablehlo.select %36, %35#1, %38#1 : !b, !d
  %41 = stablehlo.select %36, %35#2, %38#2 : !b, !d
  %42 = stablehlo.select %36, %35#3, %38#3 : !b, !d
  %43 = func.call @soft_store(%39, %40, %41, %42) : (!d, !d, !d, !d) -> !d
  %44 = stablehlo.select %31, %34, %43 : !b, !d
  %45 = stablehlo.select %28, %arg2, %44 : !b, !d
  %46 = stablehlo.select %17, %27, %45 : !b, !d
  %47 = stablehlo.select %12, %13, %46 : !b, !d
  return %47 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_sqrt(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = func.call @soft_nan(%1) : (!d) -> !b
  %3 = stablehlo.compare NE, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0> : !d
  %5 = stablehlo.compare NE, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.or %2, %6 : !b
  %8 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %9 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %9, %11 : !b
  %13:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %14 = stablehlo.constant dense<1> : !d
  %15 = stablehlo.and %13#1, %14 : !d
  %16 = stablehlo.shift_left %13#0, %15 : !d
  %17 = stablehlo.constant dense<10> : !d
  %18 = stablehlo.shift_left %16, %17 : !d
  %19 = stablehlo.constant dense<0> : tensor<i32>
  %20 = stablehlo.constant dense<1> : tensor<i32>
  %21 = stablehlo.constant dense<55> : tensor<i32>
  %22:4 = stablehlo.while(%s22_0 = %19, %s22_1 = %4, %s22_2 = %4, %s22_3 = %18) : tensor<i32>, !d, !d, !d
  cond {
    %23 = stablehlo.compare LT, %s22_0, %21, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %23 : tensor<i1>
  } do {
    %24 = stablehlo.constant dense<2> : !d
    %25 = stablehlo.shift_left %s22_2, %24 : !d
    %26 = stablehlo.constant dense<62> : !d
    %27 = stablehlo.shift_right_logical %s22_3, %26 : !d
    %28 = stablehlo.or %25, %27 : !d
    %29 = stablehlo.shift_left %s22_1, %24 : !d
    %30 = stablehlo.or %29, %14 : !d
    %31 = stablehlo.compare LE, %30, %28, UNSIGNED : (!d, !d) -> !b
    %32 = stablehlo.shift_left %s22_1, %14 : !d
    %33 = stablehlo.add %32, %14 : !d
    %34 = stablehlo.shift_left %s22_1, %14 : !d
    %35 = stablehlo.select %31, %33, %34 : !b, !d
    %36 = stablehlo.subtract %28, %30 : !d
    %37 = stablehlo.select %31, %36, %28 : !b, !d
    %38 = stablehlo.shift_left %s22_3, %24 : !d
    %39 = stablehlo.add %s22_0, %20 : tensor<i32>
    stablehlo.return %39, %35, %37, %38 : tensor<i32>, !d, !d, !d
  }
  %40 = stablehlo.shift_left %22#1, %14 : !d
  %41 = stablehlo.compare EQ, %22#2, %4, UNSIGNED : (!d, !d) -> !b
  %42 = stablehlo.select %41, %4, %14 : !b, !d
  %43 = stablehlo.or %40, %42 : !d
  %44 = stablehlo.constant dense<7> : !d
  %45 = stablehlo.shift_left %43, %44 : !d
  %46 = stablehlo.shift_right_logical %13#1, %14 : !d
  %47 = stablehlo.constant dense<1661> : !d
  %48 = stablehlo.add %46, %47 : !d
  %49 = func.call @asif_m64_round_even(%45, %4, %48) : (!d, !d, !d) -> !d
  %50 = stablehlo.select %12, %arg0, %49 : !b, !d
  %51 = stablehlo.select %7, %8, %50 : !b, !d
  return %51 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_div(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.xor %arg0, %arg1 : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.and %3, %4 : !d
  %6 = func.call @soft_nan(%1) : (!d) -> !b
  %7 = func.call @soft_nan(%2) : (!d) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0> : !d
  %10 = stablehlo.compare EQ, %1, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.compare EQ, %2, %9, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.and %10, %11 : !b
  %13 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %14 = stablehlo.compare EQ, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.compare EQ, %2, %13, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.and %14, %15 : !b
  %17 = stablehlo.or %12, %16 : !b
  %18 = stablehlo.or %8, %17 : !b
  %19 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %20 = stablehlo.compare EQ, %1, %13, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.compare EQ, %2, %9, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.or %20, %21 : !b
  %23 = stablehlo.or %5, %13 : !d
  %24 = stablehlo.compare EQ, %1, %9, UNSIGNED : (!d, !d) -> !b
  %25 = stablehlo.compare EQ, %2, %13, UNSIGNED : (!d, !d) -> !b
  %26 = stablehlo.or %24, %25 : !b
  %27:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %28:2 = func.call @asif_m64_normalize(%2) : (!d) -> (!d, !d)
  %29 = stablehlo.compare LE, %28#0, %27#0, UNSIGNED : (!d, !d) -> !b
  %30 = stablehlo.constant dense<1> : !d
  %31 = stablehlo.select %29, %30, %9 : !b, !d
  %32 = stablehlo.compare LE, %28#0, %27#0, UNSIGNED : (!d, !d) -> !b
  %33 = stablehlo.subtract %27#0, %28#0 : !d
  %34 = stablehlo.select %32, %33, %27#0 : !b, !d
  %35 = stablehlo.constant dense<0> : tensor<i32>
  %36 = stablehlo.constant dense<1> : tensor<i32>
  %37 = stablehlo.constant dense<55> : tensor<i32>
  %38:3 = stablehlo.while(%s38_0 = %35, %s38_1 = %31, %s38_2 = %34) : tensor<i32>, !d, !d
  cond {
    %39 = stablehlo.compare LT, %s38_0, %37, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %39 : tensor<i1>
  } do {
    %40 = stablehlo.shift_left %s38_2, %30 : !d
    %41 = stablehlo.compare LE, %28#0, %40, UNSIGNED : (!d, !d) -> !b
    %42 = stablehlo.shift_left %s38_1, %30 : !d
    %43 = stablehlo.add %42, %30 : !d
    %44 = stablehlo.shift_left %s38_1, %30 : !d
    %45 = stablehlo.select %41, %43, %44 : !b, !d
    %46 = stablehlo.subtract %40, %28#0 : !d
    %47 = stablehlo.select %41, %46, %40 : !b, !d
    %48 = stablehlo.add %s38_0, %36 : tensor<i32>
    stablehlo.return %48, %45, %47 : tensor<i32>, !d, !d
  }
  %49 = stablehlo.shift_left %38#1, %30 : !d
  %50 = stablehlo.compare EQ, %38#2, %9, UNSIGNED : (!d, !d) -> !b
  %51 = stablehlo.select %50, %9, %30 : !b, !d
  %52 = stablehlo.or %49, %51 : !d
  %53 = stablehlo.constant dense<5> : !d
  %54 = stablehlo.shift_left %52, %53 : !d
  %55 = stablehlo.subtract %27#1, %28#1 : !d
  %56 = stablehlo.constant dense<2199> : !d
  %57 = stablehlo.add %55, %56 : !d
  %58 = func.call @soft_store(%54, %9, %57, %5) : (!d, !d, !d, !d) -> !d
  %59 = stablehlo.select %26, %5, %58 : !b, !d
  %60 = stablehlo.select %22, %23, %59 : !b, !d
  %61 = stablehlo.select %18, %19, %60 : !b, !d
  return %61 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_integer(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.or %arg0, %2 : !d
  %4 = stablehlo.count_leading_zeros %3 : !d
  %5 = stablehlo.convert %4 : (!d) -> !w
  %6 = stablehlo.convert %5 : (!w) -> !d
  %7 = stablehlo.shift_left %arg0, %6 : !d
  %8 = stablehlo.constant dense<63> : !d
  %9 = stablehlo.shift_left %0, %8 : !d
  %10 = stablehlo.shift_right_logical %7, %2 : !d
  %11 = stablehlo.or %9, %10 : !d
  %12 = stablehlo.shift_left %7, %8 : !d
  %13 = stablehlo.constant dense<2261> : !d
  %14 = stablehlo.subtract %13, %6 : !d
  %15 = func.call @asif_m64_round_even(%11, %12, %14) : (!d, !d, !d) -> !d
  %16 = stablehlo.add %arg1, %15 : !d
  %17 = stablehlo.select %1, %0, %16 : !b, !d
  return %17 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_of_u64(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = func.call @soft_integer(%arg0, %0) : (!d, !d) -> !d
  return %1 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_sub(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.xor %arg1, %0 : !d
  %2 = func.call @soft_add(%arg0, %1) : (!d, !d) -> !d
  return %2 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_ordered(%arg0: !d, %arg1: !d) -> !b {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = func.call @soft_nan(%1) : (!d) -> !b
  %3 = stablehlo.and %arg1, %0 : !d
  %4 = func.call @soft_nan(%3) : (!d) -> !b
  %5 = stablehlo.or %2, %4 : !b
  %6 = stablehlo.not %5 : !b
  return %6 : !b
}
"#

hlo_lift Text64 r#"func.func private @soft_key(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.compare EQ, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.add %3, %1 : !d
  %5 = stablehlo.subtract %3, %1 : !d
  %6 = stablehlo.select %2, %4, %5 : !b, !d
  return %6 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_lt(%arg0: !d, %arg1: !d) -> !b {
  %0 = func.call @soft_ordered(%arg0, %arg1) : (!d, !d) -> !b
  %1 = func.call @soft_key(%arg0) : (!d) -> !d
  %2 = func.call @soft_key(%arg1) : (!d) -> !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}
"#

hlo_lift Text64 r#"func.func private @soft_widen(%arg0: !w) -> !d {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.convert %1 : (!w) -> !d
  %3 = stablehlo.constant dense<0x80000000> : !w
  %4 = stablehlo.and %arg0, %3 : !w
  %5 = stablehlo.convert %4 : (!w) -> !d
  %6 = stablehlo.constant dense<32> : !d
  %7 = stablehlo.shift_left %5, %6 : !d
  %8 = stablehlo.constant dense<0x7f800000> : !d
  %9 = stablehlo.compare LT, %8, %2, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %11 = stablehlo.compare EQ, %2, %8, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %13 = stablehlo.or %7, %12 : !d
  %14 = stablehlo.constant dense<0> : !d
  %15 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.constant dense<0x800000> : !d
  %17 = stablehlo.compare LE, %16, %2, UNSIGNED : (!d, !d) -> !b
  %18 = stablehlo.constant dense<29> : !d
  %19 = stablehlo.shift_left %2, %18 : !d
  %20 = stablehlo.constant dense<0x3800000000000000> : !d
  %21 = stablehlo.add %19, %20 : !d
  %22 = stablehlo.or %7, %21 : !d
  %23 = stablehlo.constant dense<1> : !d
  %24 = stablehlo.or %2, %23 : !d
  %25 = stablehlo.count_leading_zeros %24 : !d
  %26 = stablehlo.convert %25 : (!d) -> !w
  %27 = stablehlo.convert %26 : (!w) -> !d
  %28 = stablehlo.constant dense<11> : !d
  %29 = stablehlo.subtract %27, %28 : !d
  %30 = stablehlo.constant dense<925> : !d
  %31 = stablehlo.subtract %30, %29 : !d
  %32 = stablehlo.constant dense<52> : !d
  %33 = stablehlo.shift_left %31, %32 : !d
  %34 = stablehlo.shift_left %2, %29 : !d
  %35 = stablehlo.add %33, %34 : !d
  %36 = stablehlo.or %7, %35 : !d
  %37 = stablehlo.select %17, %22, %36 : !b, !d
  %38 = stablehlo.select %15, %7, %37 : !b, !d
  %39 = stablehlo.select %11, %13, %38 : !b, !d
  %40 = stablehlo.select %9, %10, %39 : !b, !d
  return %40 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_narrow(%arg0: !d) -> !w {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<32> : !d
  %5 = stablehlo.shift_right_logical %3, %4 : !d
  %6 = stablehlo.convert %5 : (!d) -> !w
  %7 = func.call @soft_nan(%1) : (!d) -> !b
  %8 = stablehlo.constant dense<0x7fc00000> : !w
  %9 = stablehlo.constant dense<52> : !d
  %10 = stablehlo.shift_right_logical %1, %9 : !d
  %11 = stablehlo.constant dense<872> : !d
  %12 = stablehlo.compare LT, %10, %11, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.constant dense<1151> : !d
  %14 = stablehlo.compare LE, %13, %10, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0x7f800000> : !w
  %16 = stablehlo.or %6, %15 : !w
  %17 = stablehlo.constant dense<0xfffffffffffff> : !d
  %18 = stablehlo.and %1, %17 : !d
  %19 = stablehlo.constant dense<0x10000000000000> : !d
  %20 = stablehlo.or %18, %19 : !d
  %21 = stablehlo.constant dense<897> : !d
  %22 = stablehlo.compare LT, %10, %21, UNSIGNED : (!d, !d) -> !b
  %23 = stablehlo.constant dense<926> : !d
  %24 = stablehlo.subtract %23, %10 : !d
  %25 = stablehlo.constant dense<29> : !d
  %26 = stablehlo.select %22, %24, %25 : !b, !d
  %27 = stablehlo.compare LT, %10, %21, UNSIGNED : (!d, !d) -> !b
  %28 = stablehlo.constant dense<0> : !d
  %29 = stablehlo.subtract %10, %21 : !d
  %30 = stablehlo.select %27, %28, %29 : !b, !d
  %31 = stablehlo.shift_right_logical %20, %26 : !d
  %32 = stablehlo.shift_left %31, %26 : !d
  %33 = stablehlo.subtract %20, %32 : !d
  %34 = stablehlo.constant dense<1> : !d
  %35 = stablehlo.subtract %26, %34 : !d
  %36 = stablehlo.shift_left %34, %35 : !d
  %37 = stablehlo.constant dense<23> : !d
  %38 = stablehlo.shift_left %30, %37 : !d
  %39 = stablehlo.add %38, %31 : !d
  %40 = stablehlo.compare LT, %36, %33, UNSIGNED : (!d, !d) -> !b
  %41 = stablehlo.compare EQ, %33, %36, UNSIGNED : (!d, !d) -> !b
  %42 = stablehlo.and %31, %34 : !d
  %43 = stablehlo.compare NE, %42, %28, UNSIGNED : (!d, !d) -> !b
  %44 = stablehlo.and %41, %43 : !b
  %45 = stablehlo.or %40, %44 : !b
  %46 = stablehlo.add %39, %34 : !d
  %47 = stablehlo.select %45, %46, %39 : !b, !d
  %48 = stablehlo.convert %47 : (!d) -> !w
  %49 = stablehlo.or %6, %48 : !w
  %50 = stablehlo.select %14, %16, %49 : !b, !w
  %51 = stablehlo.select %12, %6, %50 : !b, !w
  %52 = stablehlo.select %7, %8, %51 : !b, !w
  return %52 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft_le(%arg0: !d, %arg1: !d) -> !b {
  %0 = func.call @soft_ordered(%arg0, %arg1) : (!d, !d) -> !b
  %1 = func.call @soft_key(%arg0) : (!d) -> !d
  %2 = func.call @soft_key(%arg1) : (!d) -> !d
  %3 = stablehlo.compare LE, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}
"#

hlo_lift Text64 r#"func.func private @soft_rint(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = func.call @soft_nan(%1) : (!d) -> !b
  %5 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %6 = stablehlo.constant dense<0x4330000000000000> : !d
  %7 = stablehlo.compare LE, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %9 = stablehlo.compare LE, %1, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %11 = stablehlo.compare LT, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %3, %10 : !d
  %13 = stablehlo.constant dense<1075> : !d
  %14 = stablehlo.constant dense<52> : !d
  %15 = stablehlo.shift_right_logical %1, %14 : !d
  %16 = stablehlo.subtract %13, %15 : !d
  %17 = stablehlo.shift_right_logical %1, %16 : !d
  %18 = stablehlo.shift_left %17, %16 : !d
  %19 = stablehlo.subtract %1, %18 : !d
  %20 = stablehlo.constant dense<1> : !d
  %21 = stablehlo.subtract %16, %20 : !d
  %22 = stablehlo.shift_left %20, %21 : !d
  %23 = stablehlo.compare LT, %22, %19, UNSIGNED : (!d, !d) -> !b
  %24 = stablehlo.compare EQ, %19, %22, UNSIGNED : (!d, !d) -> !b
  %25 = stablehlo.and %17, %20 : !d
  %26 = stablehlo.constant dense<0> : !d
  %27 = stablehlo.compare NE, %25, %26, UNSIGNED : (!d, !d) -> !b
  %28 = stablehlo.and %24, %27 : !b
  %29 = stablehlo.or %23, %28 : !b
  %30 = stablehlo.add %17, %20 : !d
  %31 = stablehlo.select %29, %30, %17 : !b, !d
  %32 = stablehlo.shift_left %31, %16 : !d
  %33 = stablehlo.or %3, %32 : !d
  %34 = stablehlo.select %11, %12, %33 : !b, !d
  %35 = stablehlo.select %9, %3, %34 : !b, !d
  %36 = stablehlo.select %7, %arg0, %35 : !b, !d
  %37 = stablehlo.select %4, %5, %36 : !b, !d
  return %37 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_to_i64(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<52> : !d
  %3 = stablehlo.shift_right_logical %1, %2 : !d
  %4 = stablehlo.constant dense<0xfffffffffffff> : !d
  %5 = stablehlo.and %1, %4 : !d
  %6 = stablehlo.constant dense<0x10000000000000> : !d
  %7 = stablehlo.or %5, %6 : !d
  %8 = stablehlo.constant dense<1023> : !d
  %9 = stablehlo.compare LT, %3, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0> : !d
  %11 = stablehlo.constant dense<1075> : !d
  %12 = stablehlo.compare LT, %3, %11, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.subtract %11, %3 : !d
  %14 = stablehlo.shift_right_logical %7, %13 : !d
  %15 = stablehlo.subtract %3, %11 : !d
  %16 = stablehlo.shift_left %7, %15 : !d
  %17 = stablehlo.select %12, %14, %16 : !b, !d
  %18 = stablehlo.select %9, %10, %17 : !b, !d
  %19 = stablehlo.compare EQ, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.subtract %10, %18 : !d
  %21 = stablehlo.select %19, %18, %20 : !b, !d
  return %21 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_to_i32(%arg0: !d) -> !w {
  %0 = func.call @soft_to_i64(%arg0) : (!d) -> !d
  %1 = stablehlo.convert %0 : (!d) -> !w
  return %1 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft_eq(%arg0: !d, %arg1: !d) -> !b {
  %0 = func.call @soft_ordered(%arg0, %arg1) : (!d, !d) -> !b
  %1 = func.call @soft_key(%arg0) : (!d) -> !d
  %2 = func.call @soft_key(%arg1) : (!d) -> !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}
"#

hlo_lift Text64 r#"func.func private @soft_of_i64(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.subtract %2, %arg0 : !d
  %5 = stablehlo.select %3, %arg0, %4 : !b, !d
  %6 = func.call @soft_integer(%5, %1) : (!d, !d) -> !d
  return %6 : !d
}
"#

hlo_lift Text64 r#"func.func private @soft_of_u32(%arg0: !w) -> !d {
  %0 = stablehlo.convert %arg0 : (!w) -> !d
  %1 = stablehlo.constant dense<0> : !d
  %2 = func.call @soft_integer(%0, %1) : (!d, !d) -> !d
  return %2 : !d
}
"#

end AsIf.TPU.HLO
