import AsIf.Math64.Source.Powf
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.ExpCore
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.PowfNear
import AsIf.TPU.HLO.Text64.Soft32
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_parity32(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<23> : !w
  %1 = stablehlo.shift_right_logical %arg0, %0 : !w
  %2 = stablehlo.constant dense<127> : !w
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.constant dense<150> : !w
  %6 = stablehlo.compare LT, %5, %1, UNSIGNED : (!w, !w) -> !b
  %7 = stablehlo.constant dense<2> : !w
  %8 = stablehlo.constant dense<0x7fffff> : !w
  %9 = stablehlo.and %arg0, %8 : !w
  %10 = stablehlo.constant dense<0x800000> : !w
  %11 = stablehlo.or %9, %10 : !w
  %12 = stablehlo.subtract %5, %1 : !w
  %13 = stablehlo.constant dense<1> : !w
  %14 = stablehlo.shift_left %13, %12 : !w
  %15 = stablehlo.subtract %14, %13 : !w
  %16 = stablehlo.and %11, %15 : !w
  %17 = stablehlo.compare NE, %16, %4, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.shift_right_logical %11, %12 : !w
  %19 = stablehlo.and %18, %13 : !w
  %20 = stablehlo.subtract %7, %19 : !w
  %21 = stablehlo.select %17, %4, %20 : !b, !w
  %22 = stablehlo.select %6, %7, %21 : !b, !w
  %23 = stablehlo.select %3, %4, %22 : !b, !w
  return %23 : !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_widen32(%arg0: !w) -> !d {
  %0 = stablehlo.convert %arg0 : (!w) -> !d
  %1 = stablehlo.constant dense<0x800000> : !d
  %2 = stablehlo.compare LE, %1, %0, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.constant dense<29> : !d
  %4 = stablehlo.shift_left %0, %3 : !d
  %5 = stablehlo.constant dense<0x3800000000000000> : !d
  %6 = stablehlo.add %4, %5 : !d
  %7 = stablehlo.constant dense<1> : !d
  %8 = stablehlo.or %0, %7 : !d
  %9 = stablehlo.count_leading_zeros %8 : !d
  %10 = stablehlo.convert %9 : (!d) -> !w
  %11 = stablehlo.bitcast_convert %10 : (!w) -> !s
  %12 = stablehlo.convert %11 : (!s) -> !l
  %13 = stablehlo.bitcast_convert %12 : (!l) -> !d
  %14 = stablehlo.constant dense<936> : !d
  %15 = stablehlo.subtract %14, %13 : !d
  %16 = stablehlo.constant dense<52> : !d
  %17 = stablehlo.shift_left %15, %16 : !d
  %18 = stablehlo.constant dense<11> : !d
  %19 = stablehlo.subtract %13, %18 : !d
  %20 = stablehlo.shift_left %0, %19 : !d
  %21 = stablehlo.add %17, %20 : !d
  %22 = stablehlo.select %2, %6, %21 : !b, !d
  return %22 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_exp_near(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = stablehlo.constant dense<0x3f762e42fefa39ef> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%2, %5, %arg0) : (!d, !d, !d) -> !d
  %7 = func.call @soft_to_i32(%2) : (!d) -> !w
  %8 = stablehlo.constant dense<0> : !d
  %9 = stablehlo.constant dense<127> : !w
  %10 = stablehlo.and %7, %9 : !w
  %11:2 = func.call @asif_m64_exp_core(%6, %8, %10) : (!d, !d, !w) -> (!d, !d)
  %12 = func.call @soft_add(%11#0, %11#1) : (!d, !d) -> !d
  %13 = stablehlo.bitcast_convert %7 : (!w) -> !s
  %14 = stablehlo.constant dense<7> : !s
  %15 = stablehlo.shift_right_arithmetic %13, %14 : !s
  %16 = stablehlo.bitcast_convert %15 : (!s) -> !w
  %17 = stablehlo.constant dense<1023> : !w
  %18 = stablehlo.add %16, %17 : !w
  %19 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %20 = stablehlo.convert %19 : (!s) -> !l
  %21 = stablehlo.bitcast_convert %20 : (!l) -> !d
  %22 = stablehlo.constant dense<52> : !d
  %23 = stablehlo.shift_left %21, %22 : !d
  %24 = func.call @soft_mul(%12, %23) : (!d, !d) -> !d
  return %24 : !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_powf_cr_0(%arg0: !w, %arg1: !w) -> (!b, !w) {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.constant dense<0> : !w
  %4 = stablehlo.compare EQ, %2, %3, UNSIGNED : (!w, !w) -> !b
  %5 = stablehlo.constant dense<0x3f800000> : !w
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!w, !w) -> !b
  %7 = stablehlo.or %4, %6 : !b
  %8 = stablehlo.constant dense<0x7f800000> : !w
  %9 = stablehlo.compare LT, %8, %1, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.compare LT, %8, %2, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = func.call @soft32_add(%arg0, %arg1) : (!w, !w) -> !w
  %13 = func.call @asif_m64_parity32(%2) : (!w) -> !w
  %14 = stablehlo.constant dense<1> : !w
  %15 = stablehlo.compare EQ, %13, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.constant dense<0x80000000> : !w
  %17 = stablehlo.and %arg0, %16 : !w
  %18 = stablehlo.select %15, %17, %3 : !b, !w
  %19 = stablehlo.compare EQ, %1, %5, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.compare NE, %13, %3, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.and %19, %20 : !b
  %22 = stablehlo.or %18, %5 : !w
  %23 = stablehlo.compare EQ, %1, %3, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.compare EQ, %1, %8, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.or %23, %24 : !b
  %26 = stablehlo.compare EQ, %2, %8, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.or %25, %26 : !b
  %28 = stablehlo.compare LT, %5, %1, UNSIGNED : (!w, !w) -> !b
  %29 = stablehlo.select %28, %14, %3 : !b, !w
  %30 = stablehlo.constant dense<31> : !w
  %31 = stablehlo.shift_right_logical %arg1, %30 : !w
  %32 = stablehlo.xor %29, %31 : !w
  %33 = stablehlo.compare NE, %32, %3, UNSIGNED : (!w, !w) -> !b
  %34 = stablehlo.select %33, %8, %3 : !b, !w
  %35 = stablehlo.or %18, %34 : !w
  %36 = stablehlo.compare NE, %arg0, %1, UNSIGNED : (!w, !w) -> !b
  %37 = stablehlo.compare EQ, %13, %3, UNSIGNED : (!w, !w) -> !b
  %38 = stablehlo.and %36, %37 : !b
  %39 = func.call @soft32_sub(%arg0, %arg0) : (!w, !w) -> !w
  %40 = func.call @soft32_sub(%arg0, %arg0) : (!w, !w) -> !w
  %41 = func.call @soft32_div(%39, %40) : (!w, !w) -> !w
  %42 = func.call @asif_m64_widen32(%1) : (!w) -> !d
  %43:2 = func.call @asif_m64_normalize(%42) : (!d) -> (!d, !d)
  %44:2 = func.call @asif_m64_ln(%43#0, %43#1) : (!d, !d) -> (!d, !d)
  %45 = func.call @soft_widen(%arg1) : (!w) -> !d
  %46 = func.call @soft_mul(%45, %44#0) : (!d, !d) -> !d
  %47 = stablehlo.constant dense<0x4056400000000000> : !d
  %48 = func.call @soft_lt(%47, %46) : (!d, !d) -> !b
  %49 = stablehlo.or %18, %8 : !w
  %50 = stablehlo.constant dense<0x405a000000000000> : !d
  %51 = stablehlo.constant dense<0x8000000000000000> : !d
  %52 = stablehlo.xor %50, %51 : !d
  %53 = func.call @soft_lt(%46, %52) : (!d, !d) -> !b
  %54 = func.call @asif_m64_exp_near(%46) : (!d) -> !d
  %55 = stablehlo.constant dense<0x3feffffffffff800> : !d
  %56 = func.call @soft_mul(%54, %55) : (!d, !d) -> !d
  %57 = func.call @soft_narrow(%56) : (!d) -> !w
  %58 = stablehlo.constant dense<0x3ff0000000000400> : !d
  %59 = func.call @soft_mul(%54, %58) : (!d, !d) -> !d
  %60 = func.call @soft_narrow(%59) : (!d) -> !w
  %61 = stablehlo.compare EQ, %57, %60, UNSIGNED : (!w, !w) -> !b
  %62 = stablehlo.or %18, %57 : !w
  %63:2 = func.call @asif_m64_powf_near_0(%57, %1, %arg1) : (!w, !w, !w) -> (!b, !w)
  %64 = stablehlo.or %18, %63#1 : !w
  %65 = stablehlo.constant dense<true> : !b
  %66 = stablehlo.constant dense<false> : !b
  %67 = stablehlo.select %63#0, %65, %66 : !b, !b
  %68 = stablehlo.select %61, %62, %64 : !b, !w
  %69 = stablehlo.select %61, %65, %67 : !b, !b
  %70 = stablehlo.select %53, %18, %68 : !b, !w
  %71 = stablehlo.select %53, %65, %69 : !b, !b
  %72 = stablehlo.select %48, %49, %70 : !b, !w
  %73 = stablehlo.select %48, %65, %71 : !b, !b
  %74 = stablehlo.select %38, %41, %72 : !b, !w
  %75 = stablehlo.select %38, %65, %73 : !b, !b
  %76 = stablehlo.select %27, %35, %74 : !b, !w
  %77 = stablehlo.select %27, %65, %75 : !b, !b
  %78 = stablehlo.select %21, %22, %76 : !b, !w
  %79 = stablehlo.select %21, %65, %77 : !b, !b
  %80 = stablehlo.select %11, %12, %78 : !b, !w
  %81 = stablehlo.select %11, %65, %79 : !b, !b
  %82 = stablehlo.select %7, %5, %80 : !b, !w
  %83 = stablehlo.select %7, %65, %81 : !b, !b
  return %83, %82 : !b, !w
}
"#

end AsIf.TPU.HLO
