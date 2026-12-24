import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.SoftFused32
import AsIf.TPU.HLO.SoftQuotient32
import AsIf.TPU.HLO.SoftSmall32

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math32.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text32 r#"func.func private @soft32_nan(%arg0: !w) -> !b {
  %0 = stablehlo.constant dense<0x7f800000> : !w
  %1 = stablehlo.compare LT, %0, %arg0, UNSIGNED : (!w, !w) -> !b
  return %1 : !b
}
"#

hlo_lift Text32 r#"func.func private @soft32_part(%arg0: !w) -> (!w, !w) {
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

hlo_lift Text32 r#"func.func private @soft32_odd(%arg0: !w, %arg1: !w) -> !w {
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

hlo_lift Text32 r#"func.func private @soft32_store(%arg0: !w, %arg1: !w) -> !w {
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

hlo_lift Text32 r#"func.func private @soft32_add(%arg0: !w, %arg1: !w) -> !w {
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

hlo_lift Text32 r#"func.func private @soft32_ordered(%arg0: !w, %arg1: !w) -> !b {
  %0 = stablehlo.constant dense<0x7f800000> : !w
  %1 = stablehlo.constant dense<0x7fffffff> : !w
  %2 = stablehlo.and %arg0, %1 : !w
  %3 = stablehlo.compare LT, %0, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.and %arg1, %1 : !w
  %5 = stablehlo.compare LT, %0, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.or %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  return %7 : !b
}
"#

hlo_lift Text32 r#"func.func private @soft32_key(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.compare EQ, %arg0, %1, UNSIGNED : (!w, !w) -> !b
  %3 = stablehlo.constant dense<0x80000000> : !w
  %4 = stablehlo.add %3, %1 : !w
  %5 = stablehlo.subtract %3, %1 : !w
  %6 = stablehlo.select %2, %4, %5 : !b, !w
  return %6 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_le(%arg0: !w, %arg1: !w) -> !b {
  %0 = func.call @soft32_ordered(%arg0, %arg1) : (!w, !w) -> !b
  %1 = func.call @soft32_key(%arg0) : (!w) -> !w
  %2 = func.call @soft32_key(%arg1) : (!w) -> !w
  %3 = stablehlo.compare LE, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}
"#

hlo_lift Text32 r#"func.func private @soft32_high(%arg0: !d) -> !w {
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

hlo_lift Text32 r#"func.func private @soft32_place(%arg0: !w, %arg1: !w) -> !w {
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

hlo_lift Text32 r#"func.func private @soft32_mul(%arg0: !w, %arg1: !w) -> !w {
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

hlo_lift Text32 r#"func.func private @soft32_rint(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x80000000> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LT, %4, %1, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<0x7fc00000> : !w
  %7 = stablehlo.constant dense<0x4b000000> : !w
  %8 = stablehlo.compare LE, %7, %1, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.constant dense<0x3f000000> : !w
  %10 = stablehlo.compare LE, %1, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.constant dense<0x3f800000> : !w
  %12 = stablehlo.compare LT, %1, %11, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.or %3, %11 : !w
  %14 = stablehlo.constant dense<150> : !w
  %15 = stablehlo.constant dense<23> : !w
  %16 = stablehlo.shift_right_logical %1, %15 : !w
  %17 = stablehlo.subtract %14, %16 : !w
  %18 = stablehlo.shift_right_logical %1, %17 : !w
  %19 = stablehlo.shift_left %18, %17 : !w
  %20 = stablehlo.subtract %1, %19 : !w
  %21 = stablehlo.constant dense<1> : !w
  %22 = stablehlo.subtract %17, %21 : !w
  %23 = stablehlo.shift_left %21, %22 : !w
  %24 = stablehlo.compare LT, %23, %20, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.compare EQ, %20, %23, UNSIGNED : (!w, !w) -> !b
  %26 = stablehlo.and %18, %21 : !w
  %27 = stablehlo.constant dense<0> : !w
  %28 = stablehlo.compare NE, %26, %27, UNSIGNED : (!w, !w) -> !b
  %29 = stablehlo.and %25, %28 : !b
  %30 = stablehlo.or %24, %29 : !b
  %31 = stablehlo.add %18, %21 : !w
  %32 = stablehlo.select %30, %31, %18 : !b, !w
  %33 = stablehlo.shift_left %32, %17 : !w
  %34 = stablehlo.or %3, %33 : !w
  %35 = stablehlo.select %12, %13, %34 : !b, !w
  %36 = stablehlo.select %10, %3, %35 : !b, !w
  %37 = stablehlo.select %8, %arg0, %36 : !b, !w
  %38 = stablehlo.select %5, %6, %37 : !b, !w
  return %38 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_to_i32(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<23> : !w
  %3 = stablehlo.shift_right_logical %1, %2 : !w
  %4 = stablehlo.constant dense<0x7fffff> : !w
  %5 = stablehlo.and %arg0, %4 : !w
  %6 = stablehlo.constant dense<0x800000> : !w
  %7 = stablehlo.or %5, %6 : !w
  %8 = stablehlo.constant dense<150> : !w
  %9 = stablehlo.compare LT, %3, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.subtract %8, %3 : !w
  %11 = stablehlo.shift_right_logical %7, %10 : !w
  %12 = stablehlo.subtract %3, %8 : !w
  %13 = stablehlo.shift_left %7, %12 : !w
  %14 = stablehlo.select %9, %11, %13 : !b, !w
  %15 = stablehlo.constant dense<0x80000000> : !w
  %16 = stablehlo.and %arg0, %15 : !w
  %17 = stablehlo.constant dense<0> : !w
  %18 = stablehlo.compare EQ, %16, %17, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.subtract %17, %14 : !w
  %20 = stablehlo.select %18, %14, %19 : !b, !w
  return %20 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_odd64(%arg0: !d, %arg1: !w) -> !d {
  %0 = stablehlo.constant dense<63> : !w
  %1 = stablehlo.compare LT, %0, %arg1, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %arg0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<1> : !d
  %5 = stablehlo.select %3, %2, %4 : !b, !d
  %6 = stablehlo.convert %arg1 : (!w) -> !d
  %7 = stablehlo.shift_right_logical %arg0, %6 : !d
  %8 = stablehlo.convert %arg1 : (!w) -> !d
  %9 = stablehlo.shift_left %7, %8 : !d
  %10 = stablehlo.compare EQ, %9, %arg0, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.or %7, %4 : !d
  %12 = stablehlo.select %10, %7, %11 : !b, !d
  %13 = stablehlo.select %1, %5, %12 : !b, !d
  return %13 : !d
}
"#

hlo_lift Text32 r#"func.func private @soft32_fma(%arg0: !w, %arg1: !w, %arg2: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.and %arg2, %0 : !w
  %4 = stablehlo.xor %arg0, %arg1 : !w
  %5 = stablehlo.constant dense<0x80000000> : !w
  %6 = stablehlo.and %4, %5 : !w
  %7 = stablehlo.and %arg2, %5 : !w
  %8 = func.call @soft32_nan(%1) : (!w) -> !b
  %9 = func.call @soft32_nan(%2) : (!w) -> !b
  %10 = stablehlo.or %8, %9 : !b
  %11 = func.call @soft32_nan(%3) : (!w) -> !b
  %12 = stablehlo.or %10, %11 : !b
  %13 = stablehlo.constant dense<0x7fc00000> : !w
  %14 = stablehlo.constant dense<0x7f800000> : !w
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare EQ, %1, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.compare EQ, %2, %18, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.or %19, %20 : !b
  %22 = stablehlo.compare EQ, %3, %14, UNSIGNED : (!w, !w) -> !b
  %23 = stablehlo.compare NE, %6, %7, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.and %22, %23 : !b
  %25 = stablehlo.or %21, %24 : !b
  %26 = stablehlo.or %6, %14 : !w
  %27 = stablehlo.select %25, %13, %26 : !b, !w
  %28 = stablehlo.compare EQ, %3, %14, UNSIGNED : (!w, !w) -> !b
  %29:2 = func.call @soft32_part(%1) : (!w) -> (!w, !w)
  %30:2 = func.call @soft32_part(%2) : (!w) -> (!w, !w)
  %31:2 = func.call @soft32_part(%3) : (!w) -> (!w, !w)
  %32 = stablehlo.convert %29#0 : (!w) -> !d
  %33 = stablehlo.convert %30#0 : (!w) -> !d
  %34 = stablehlo.multiply %32, %33 : !d
  %35 = stablehlo.constant dense<1> : !d
  %36 = stablehlo.or %34, %35 : !d
  %37 = stablehlo.count_leading_zeros %36 : !d
  %38 = stablehlo.convert %37 : (!d) -> !w
  %39 = stablehlo.constant dense<1> : !w
  %40 = stablehlo.subtract %38, %39 : !w
  %41 = stablehlo.constant dense<0> : !d
  %42 = stablehlo.compare EQ, %34, %41, UNSIGNED : (!d, !d) -> !b
  %43 = stablehlo.add %29#1, %30#1 : !w
  %44 = stablehlo.constant dense<145> : !w
  %45 = stablehlo.add %43, %44 : !w
  %46 = stablehlo.subtract %45, %40 : !w
  %47 = stablehlo.select %42, %18, %46 : !b, !w
  %48 = stablehlo.constant dense<256> : !w
  %49 = stablehlo.add %31#1, %48 : !w
  %50 = stablehlo.convert %40 : (!w) -> !d
  %51 = stablehlo.shift_left %34, %50 : !d
  %52 = stablehlo.convert %31#0 : (!w) -> !d
  %53 = stablehlo.constant dense<39> : !d
  %54 = stablehlo.shift_left %52, %53 : !d
  %55 = stablehlo.compare LT, %47, %49, UNSIGNED : (!w, !w) -> !b
  %56 = stablehlo.select %55, %54, %51 : !b, !d
  %57 = stablehlo.select %55, %51, %54 : !b, !d
  %58 = stablehlo.subtract %49, %47 : !w
  %59 = stablehlo.subtract %47, %49 : !w
  %60 = stablehlo.select %55, %58, %59 : !b, !w
  %61 = func.call @soft32_odd64(%57, %60) : (!d, !w) -> !d
  %62 = stablehlo.select %55, %49, %47 : !b, !w
  %63 = stablehlo.compare LT, %56, %61, UNSIGNED : (!d, !d) -> !b
  %64 = stablehlo.compare EQ, %6, %7, UNSIGNED : (!w, !w) -> !b
  %65 = stablehlo.add %56, %61 : !d
  %66 = stablehlo.subtract %61, %56 : !d
  %67 = stablehlo.subtract %56, %61 : !d
  %68 = stablehlo.select %63, %66, %67 : !b, !d
  %69 = stablehlo.select %64, %65, %68 : !b, !d
  %70 = stablehlo.compare EQ, %6, %7, UNSIGNED : (!w, !w) -> !b
  %71 = stablehlo.compare EQ, %55, %63, UNSIGNED : (!b, !b) -> !b
  %72 = stablehlo.or %70, %71 : !b
  %73 = stablehlo.select %72, %6, %7 : !b, !w
  %74 = stablehlo.compare EQ, %69, %41, UNSIGNED : (!d, !d) -> !b
  %75 = stablehlo.and %6, %7 : !w
  %76 = stablehlo.or %69, %35 : !d
  %77 = stablehlo.count_leading_zeros %76 : !d
  %78 = stablehlo.convert %77 : (!d) -> !w
  %79 = stablehlo.convert %78 : (!w) -> !d
  %80 = stablehlo.shift_left %69, %79 : !d
  %81 = func.call @soft32_high(%80) : (!d) -> !w
  %82 = stablehlo.subtract %62, %48 : !w
  %83 = stablehlo.subtract %82, %78 : !w
  %84 = func.call @soft32_place(%81, %83) : (!w, !w) -> !w
  %85 = stablehlo.or %73, %84 : !w
  %86 = stablehlo.select %74, %75, %85 : !b, !w
  %87 = stablehlo.select %28, %arg2, %86 : !b, !w
  %88 = stablehlo.select %17, %27, %87 : !b, !w
  %89 = stablehlo.select %12, %13, %88 : !b, !w
  return %89 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_sub(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x80000000> : !w
  %1 = stablehlo.xor %arg1, %0 : !w
  %2 = func.call @soft32_add(%arg0, %1) : (!w, !w) -> !w
  return %2 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_of_u32(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<157> : !w
  %3 = func.call @soft32_store(%arg0, %2) : (!w, !w) -> !w
  %4 = stablehlo.select %1, %0, %3 : !b, !w
  return %4 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_of_i32(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x80000000> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.subtract %2, %arg0 : !w
  %5 = stablehlo.select %3, %arg0, %4 : !b, !w
  %6 = func.call @soft32_of_u32(%5) : (!w) -> !w
  %7 = stablehlo.or %1, %6 : !w
  return %7 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_div(%arg0: !w, %arg1: !w) -> !w {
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

hlo_lift Text32 r#"func.func private @soft32_eq(%arg0: !w, %arg1: !w) -> !b {
  %0 = func.call @soft32_ordered(%arg0, %arg1) : (!w, !w) -> !b
  %1 = func.call @soft32_key(%arg0) : (!w) -> !w
  %2 = func.call @soft32_key(%arg1) : (!w) -> !w
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}
"#

hlo_lift Text32 r#"func.func private @soft32_lt(%arg0: !w, %arg1: !w) -> !b {
  %0 = func.call @soft32_ordered(%arg0, %arg1) : (!w, !w) -> !b
  %1 = func.call @soft32_key(%arg0) : (!w) -> !w
  %2 = func.call @soft32_key(%arg1) : (!w) -> !w
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}
"#

hlo_lift Text32 r#"func.func private @soft32_sqrt(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = func.call @soft32_nan(%1) : (!w) -> !b
  %3 = stablehlo.compare NE, %arg0, %1, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare NE, %1, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.or %2, %6 : !b
  %8 = stablehlo.constant dense<0x7fc00000> : !w
  %9 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0x7f800000> : !w
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.or %9, %11 : !b
  %13:2 = func.call @soft32_part(%1) : (!w) -> (!w, !w)
  %14 = stablehlo.constant dense<1> : !w
  %15 = stablehlo.or %13#0, %14 : !w
  %16 = stablehlo.count_leading_zeros %15 : !w
  %17 = stablehlo.constant dense<30> : !w
  %18 = stablehlo.add %13#1, %17 : !w
  %19 = stablehlo.subtract %18, %16 : !w
  %20 = stablehlo.and %19, %14 : !w
  %21 = stablehlo.subtract %16, %20 : !w
  %22 = stablehlo.shift_left %13#0, %21 : !w
  %23 = stablehlo.constant dense<0> : tensor<i32>
  %24 = stablehlo.constant dense<1> : tensor<i32>
  %25 = stablehlo.constant dense<27> : tensor<i32>
  %26:4 = stablehlo.while(%s26_0 = %23, %s26_1 = %4, %s26_2 = %4, %s26_3 = %22) : tensor<i32>, !w, !w, !w
  cond {
    %27 = stablehlo.compare LT, %s26_0, %25, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %27 : tensor<i1>
  } do {
    %28 = stablehlo.constant dense<2> : !w
    %29 = stablehlo.shift_left %s26_2, %28 : !w
    %30 = stablehlo.shift_right_logical %s26_3, %17 : !w
    %31 = stablehlo.or %29, %30 : !w
    %32 = stablehlo.shift_left %s26_1, %28 : !w
    %33 = stablehlo.or %32, %14 : !w
    %34 = stablehlo.compare LE, %33, %31, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.shift_left %s26_1, %14 : !w
    %36 = stablehlo.add %35, %14 : !w
    %37 = stablehlo.shift_left %s26_1, %14 : !w
    %38 = stablehlo.select %34, %36, %37 : !b, !w
    %39 = stablehlo.subtract %31, %33 : !w
    %40 = stablehlo.select %34, %39, %31 : !b, !w
    %41 = stablehlo.shift_left %s26_3, %28 : !w
    %42 = stablehlo.add %s26_0, %24 : tensor<i32>
    stablehlo.return %42, %38, %40, %41 : tensor<i32>, !w, !w, !w
  }
  %43 = stablehlo.shift_left %26#1, %14 : !w
  %44 = stablehlo.compare EQ, %26#2, %4, UNSIGNED : (!w, !w) -> !b
  %45 = stablehlo.select %44, %4, %14 : !b, !w
  %46 = stablehlo.or %43, %45 : !w
  %47 = stablehlo.add %19, %20 : !w
  %48 = stablehlo.shift_right_logical %47, %14 : !w
  %49 = stablehlo.constant dense<55> : !w
  %50 = stablehlo.add %48, %49 : !w
  %51 = func.call @soft32_store(%46, %50) : (!w, !w) -> !w
  %52 = stablehlo.select %12, %arg0, %51 : !b, !w
  %53 = stablehlo.select %7, %8, %52 : !b, !w
  return %53 : !w
}
"#

hlo_lift Text32 r#"func.func private @soft32_floor(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x80000000> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LT, %4, %1, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<0x7fc00000> : !w
  %7 = stablehlo.constant dense<0x4b000000> : !w
  %8 = stablehlo.compare LE, %7, %1, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.constant dense<0> : !w
  %10 = stablehlo.compare EQ, %1, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.or %8, %10 : !b
  %12 = stablehlo.constant dense<0x3f800000> : !w
  %13 = stablehlo.compare LT, %1, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.compare EQ, %3, %9, UNSIGNED : (!w, !w) -> !b
  %15 = stablehlo.constant dense<0xbf800000> : !w
  %16 = stablehlo.select %14, %9, %15 : !b, !w
  %17 = stablehlo.constant dense<150> : !w
  %18 = stablehlo.constant dense<23> : !w
  %19 = stablehlo.shift_right_logical %1, %18 : !w
  %20 = stablehlo.subtract %17, %19 : !w
  %21 = stablehlo.shift_right_logical %1, %20 : !w
  %22 = stablehlo.compare NE, %3, %9, UNSIGNED : (!w, !w) -> !b
  %23 = stablehlo.shift_left %21, %20 : !w
  %24 = stablehlo.compare NE, %23, %1, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.and %22, %24 : !b
  %26 = stablehlo.constant dense<1> : !w
  %27 = stablehlo.add %21, %26 : !w
  %28 = stablehlo.select %25, %27, %21 : !b, !w
  %29 = stablehlo.shift_left %28, %20 : !w
  %30 = stablehlo.or %3, %29 : !w
  %31 = stablehlo.select %13, %16, %30 : !b, !w
  %32 = stablehlo.select %11, %arg0, %31 : !b, !w
  %33 = stablehlo.select %5, %6, %32 : !b, !w
  return %33 : !w
}
"#

end AsIf.TPU.HLO
