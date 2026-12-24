import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.SoftFused32
import AsIf.TPU.HLO.SoftQuotient32
import AsIf.TPU.HLO.SoftSmall32

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @soft32_nan(%arg0: !w) -> !b {
  %0 = stablehlo.constant dense<0x7f800000> : !w
  %1 = stablehlo.compare LT, %0, %arg0, UNSIGNED : (!w, !w) -> !b
  return %1 : !b
}
"#

hlo_lift Text64 r#"func.func private @soft32_part(%arg0: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0x800000> : !w
  %1 = stablehlo.compare LT, %arg0, %0, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<1> : !w
  %3 = stablehlo.constant dense<0x7fffff> : !w
  %4 = stablehlo.and %arg0, %3 : !w
  %5 = stablehlo.or %4, %0 : !w
  %6 = stablehlo.constant dense<23> : !w
  %7 = stablehlo.shift_right_logical %arg0, %6 : !w
  %8 = stablehlo.select %1, %arg0, %5 : !b, !w
  %9 = stablehlo.select %1, %2, %7 : !b, !w
  return %8, %9 : !w, !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_high(%arg0: !d) -> !w {
  %0 = stablehlo.constant dense<32> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.convert %1 : (!d) -> !w
  %3 = stablehlo.convert %arg0 : (!d) -> !w
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare EQ, %3, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<1> : !w
  %7 = stablehlo.or %2, %6 : !w
  %8 = stablehlo.select %5, %2, %7 : !b, !w
  return %8 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_odd(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<31> : !w
  %1 = stablehlo.compare LT, %0, %arg1, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.compare EQ, %arg0, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<1> : !w
  %5 = stablehlo.select %3, %2, %4 : !b, !w
  %6 = stablehlo.shift_right_logical %arg0, %arg1 : !w
  %7 = stablehlo.shift_left %6, %arg1 : !w
  %8 = stablehlo.compare EQ, %7, %arg0, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.or %6, %4 : !w
  %10 = stablehlo.select %8, %6, %9 : !b, !w
  %11 = stablehlo.select %1, %5, %10 : !b, !w
  return %11 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_store(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<1> : !w
  %1 = stablehlo.or %arg0, %0 : !w
  %2 = stablehlo.count_leading_zeros %1 : !w
  %3 = stablehlo.compare LT, %2, %arg1, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.select %3, %2, %arg1 : !b, !w
  %5 = stablehlo.shift_left %arg0, %4 : !w
  %6 = stablehlo.constant dense<8> : !w
  %7 = stablehlo.shift_right_logical %5, %6 : !w
  %8 = stablehlo.constant dense<255> : !w
  %9 = stablehlo.and %5, %8 : !w
  %10 = stablehlo.and %7, %0 : !w
  %11 = stablehlo.add %9, %10 : !w
  %12 = stablehlo.subtract %arg1, %4 : !w
  %13 = stablehlo.constant dense<23> : !w
  %14 = stablehlo.shift_left %12, %13 : !w
  %15 = stablehlo.add %14, %7 : !w
  %16 = stablehlo.constant dense<128> : !w
  %17 = stablehlo.compare LT, %16, %11, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.add %15, %0 : !w
  %19 = stablehlo.select %17, %18, %15 : !b, !w
  %20 = stablehlo.constant dense<0x7f800000> : !w
  %21 = stablehlo.compare LT, %19, %20, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.select %21, %19, %20 : !b, !w
  return %22 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_place(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.bitcast_convert %arg1 : (!w) -> !s
  %2 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %3 = stablehlo.compare LT, %1, %2, SIGNED : (!s, !s) -> !b
  %4 = stablehlo.subtract %0, %arg1 : !w
  %5 = func.call @soft32_odd(%arg0, %4) : (!w, !w) -> !w
  %6 = stablehlo.select %3, %5, %arg0 : !b, !w
  %7 = stablehlo.select %3, %0, %arg1 : !b, !w
  %8 = func.call @soft32_store(%6, %7) : (!w, !w) -> !w
  return %8 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_mul(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.xor %arg0, %arg1 : !w
  %4 = stablehlo.constant dense<0x80000000> : !w
  %5 = stablehlo.and %3, %4 : !w
  %6 = func.call @soft32_nan(%1) : (!w) -> !b
  %7 = func.call @soft32_nan(%2) : (!w) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0x7fc00000> : !w
  %10 = stablehlo.constant dense<0x7f800000> : !w
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.or %11, %12 : !b
  %14 = stablehlo.constant dense<0> : !w
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.or %5, %10 : !w
  %19 = stablehlo.select %17, %9, %18 : !b, !w
  %20 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.or %20, %21 : !b
  %23:2 = func.call @soft32_part(%1) : (!w) -> (!w, !w)
  %24:2 = func.call @soft32_part(%2) : (!w) -> (!w, !w)
  %25 = stablehlo.convert %23#0 : (!w) -> !d
  %26 = stablehlo.convert %24#0 : (!w) -> !d
  %27 = stablehlo.multiply %25, %26 : !d
  %28 = stablehlo.constant dense<1> : !d
  %29 = stablehlo.or %27, %28 : !d
  %30 = stablehlo.count_leading_zeros %29 : !d
  %31 = stablehlo.convert %30 : (!d) -> !w
  %32 = stablehlo.convert %31 : (!w) -> !d
  %33 = stablehlo.shift_left %27, %32 : !d
  %34 = func.call @soft32_high(%33) : (!d) -> !w
  %35 = stablehlo.add %23#1, %24#1 : !w
  %36 = stablehlo.constant dense<111> : !w
  %37 = stablehlo.subtract %35, %36 : !w
  %38 = stablehlo.subtract %37, %31 : !w
  %39 = func.call @soft32_place(%34, %38) : (!w, !w) -> !w
  %40 = stablehlo.or %5, %39 : !w
  %41 = stablehlo.select %22, %5, %40 : !b, !w
  %42 = stablehlo.select %13, %19, %41 : !b, !w
  %43 = stablehlo.select %8, %9, %42 : !b, !w
  return %43 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_div(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.xor %arg0, %arg1 : !w
  %4 = stablehlo.constant dense<0x80000000> : !w
  %5 = stablehlo.and %3, %4 : !w
  %6 = func.call @soft32_nan(%1) : (!w) -> !b
  %7 = func.call @soft32_nan(%2) : (!w) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0> : !w
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.constant dense<0x7f800000> : !w
  %13 = stablehlo.compare EQ, %1, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.or %11, %13 : !b
  %15 = stablehlo.and %9, %14 : !b
  %16 = stablehlo.or %8, %15 : !b
  %17 = stablehlo.constant dense<0x7fc00000> : !w
  %18 = stablehlo.compare EQ, %1, %12, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.or %18, %19 : !b
  %21 = stablehlo.or %5, %12 : !w
  %22 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!w, !w) -> !b
  %23 = stablehlo.compare EQ, %2, %12, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.or %22, %23 : !b
  %25:2 = func.call @soft32_part(%1) : (!w) -> (!w, !w)
  %26:2 = func.call @soft32_part(%2) : (!w) -> (!w, !w)
  %27 = stablehlo.constant dense<1> : !w
  %28 = stablehlo.or %25#0, %27 : !w
  %29 = stablehlo.count_leading_zeros %28 : !w
  %30 = stablehlo.or %26#0, %27 : !w
  %31 = stablehlo.count_leading_zeros %30 : !w
  %32 = stablehlo.constant dense<8> : !w
  %33 = stablehlo.subtract %29, %32 : !w
  %34 = stablehlo.shift_left %25#0, %33 : !w
  %35 = stablehlo.subtract %31, %32 : !w
  %36 = stablehlo.shift_left %26#0, %35 : !w
  %37 = stablehlo.compare LE, %36, %34, UNSIGNED : (!w, !w) -> !b
  %38 = stablehlo.select %37, %27, %10 : !b, !w
  %39 = stablehlo.subtract %34, %36 : !w
  %40 = stablehlo.select %37, %39, %34 : !b, !w
  %41 = stablehlo.constant dense<0> : tensor<i32>
  %42 = stablehlo.constant dense<1> : tensor<i32>
  %43 = stablehlo.constant dense<26> : tensor<i32>
  %44:3 = stablehlo.while(%s44_0 = %41, %s44_1 = %38, %s44_2 = %40) : tensor<i32>, !w, !w
  cond {
    %45 = stablehlo.compare LT, %s44_0, %43, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %45 : tensor<i1>
  } do {
    %46 = stablehlo.shift_left %s44_2, %27 : !w
    %47 = stablehlo.compare LE, %36, %46, UNSIGNED : (!w, !w) -> !b
    %48 = stablehlo.shift_left %s44_1, %27 : !w
    %49 = stablehlo.add %48, %27 : !w
    %50 = stablehlo.shift_left %s44_1, %27 : !w
    %51 = stablehlo.select %47, %49, %50 : !b, !w
    %52 = stablehlo.subtract %46, %36 : !w
    %53 = stablehlo.select %47, %52, %46 : !b, !w
    %54 = stablehlo.add %s44_0, %42 : tensor<i32>
    stablehlo.return %54, %51, %53 : tensor<i32>, !w, !w
  }
  %55 = stablehlo.shift_left %44#1, %27 : !w
  %56 = stablehlo.compare EQ, %44#2, %10, UNSIGNED : (!w, !w) -> !b
  %57 = stablehlo.select %56, %10, %27 : !b, !w
  %58 = stablehlo.or %55, %57 : !w
  %59 = stablehlo.subtract %25#1, %29 : !w
  %60 = stablehlo.constant dense<130> : !w
  %61 = stablehlo.add %59, %60 : !w
  %62 = stablehlo.subtract %26#1, %31 : !w
  %63 = stablehlo.subtract %61, %62 : !w
  %64 = func.call @soft32_place(%58, %63) : (!w, !w) -> !w
  %65 = stablehlo.or %5, %64 : !w
  %66 = stablehlo.select %24, %5, %65 : !b, !w
  %67 = stablehlo.select %20, %21, %66 : !b, !w
  %68 = stablehlo.select %16, %17, %67 : !b, !w
  return %68 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_add(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.select %3, %arg1, %arg0 : !b, !w
  %5 = stablehlo.select %3, %arg0, %arg1 : !b, !w
  %6 = stablehlo.and %4, %0 : !w
  %7 = func.call @soft32_nan(%6) : (!w) -> !b
  %8 = stablehlo.constant dense<0x7fc00000> : !w
  %9 = stablehlo.constant dense<0x7f800000> : !w
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.xor %4, %5 : !w
  %12 = stablehlo.constant dense<0x80000000> : !w
  %13 = stablehlo.compare EQ, %11, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.select %13, %8, %4 : !b, !w
  %15:2 = func.call @soft32_part(%6) : (!w) -> (!w, !w)
  %16 = stablehlo.and %5, %0 : !w
  %17:2 = func.call @soft32_part(%16) : (!w) -> (!w, !w)
  %18 = stablehlo.constant dense<6> : !w
  %19 = stablehlo.shift_left %15#0, %18 : !w
  %20 = stablehlo.shift_left %17#0, %18 : !w
  %21 = stablehlo.subtract %15#1, %17#1 : !w
  %22 = func.call @soft32_odd(%20, %21) : (!w, !w) -> !w
  %23 = stablehlo.xor %4, %5 : !w
  %24 = stablehlo.and %23, %12 : !w
  %25 = stablehlo.constant dense<0> : !w
  %26 = stablehlo.compare EQ, %24, %25, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.add %19, %22 : !w
  %28 = stablehlo.subtract %19, %22 : !w
  %29 = stablehlo.select %26, %27, %28 : !b, !w
  %30 = stablehlo.compare EQ, %29, %25, UNSIGNED : (!w, !w) -> !b
  %31 = stablehlo.and %4, %5 : !w
  %32 = stablehlo.and %31, %12 : !w
  %33 = stablehlo.and %4, %12 : !w
  %34 = stablehlo.constant dense<1> : !w
  %35 = stablehlo.add %15#1, %34 : !w
  %36 = func.call @soft32_store(%29, %35) : (!w, !w) -> !w
  %37 = stablehlo.or %33, %36 : !w
  %38 = stablehlo.select %30, %32, %37 : !b, !w
  %39 = stablehlo.select %10, %14, %38 : !b, !w
  %40 = stablehlo.select %7, %8, %39 : !b, !w
  return %40 : !w
}
"#

hlo_lift Text64 r#"func.func private @soft32_sub(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x80000000> : !w
  %1 = stablehlo.xor %arg1, %0 : !w
  %2 = func.call @soft32_add(%arg0, %1) : (!w, !w) -> !w
  return %2 : !w
}
"#

end AsIf.TPU.HLO
