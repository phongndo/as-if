import AsIf.Math64.Source.Pow
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.PowCore
import AsIf.TPU.HLO.Text64.PowNear
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_parity64(%arg0: !d) -> !w {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.convert %1 : (!d) -> !w
  %3 = stablehlo.constant dense<1023> : !w
  %4 = stablehlo.compare LT, %2, %3, UNSIGNED : (!w, !w) -> !b
  %5 = stablehlo.constant dense<0> : !w
  %6 = stablehlo.constant dense<1075> : !w
  %7 = stablehlo.compare LT, %6, %2, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.constant dense<2> : !w
  %9 = stablehlo.constant dense<0xfffffffffffff> : !d
  %10 = stablehlo.and %arg0, %9 : !d
  %11 = stablehlo.constant dense<0x10000000000000> : !d
  %12 = stablehlo.or %10, %11 : !d
  %13 = stablehlo.subtract %6, %2 : !w
  %14 = stablehlo.constant dense<1> : !d
  %15 = stablehlo.convert %13 : (!w) -> !d
  %16 = stablehlo.shift_left %14, %15 : !d
  %17 = stablehlo.subtract %16, %14 : !d
  %18 = stablehlo.and %12, %17 : !d
  %19 = stablehlo.constant dense<0> : !d
  %20 = stablehlo.compare NE, %18, %19, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.convert %13 : (!w) -> !d
  %22 = stablehlo.shift_right_logical %12, %21 : !d
  %23 = stablehlo.and %22, %14 : !d
  %24 = stablehlo.convert %23 : (!d) -> !w
  %25 = stablehlo.subtract %8, %24 : !w
  %26 = stablehlo.select %20, %5, %25 : !b, !w
  %27 = stablehlo.select %7, %8, %26 : !b, !w
  %28 = stablehlo.select %4, %5, %27 : !b, !w
  return %28 : !w
}
"#

hlo_lift Text64 r#"func.func private @as_if_pow_cr_0(%arg0: !d, %arg1: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.constant dense<0> : !d
  %4 = stablehlo.compare EQ, %2, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.or %4, %6 : !b
  %8 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %9 = stablehlo.compare LT, %8, %1, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.compare LT, %8, %2, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %13 = func.call @asif_m64_parity64(%2) : (!d) -> !w
  %14 = stablehlo.constant dense<1> : !w
  %15 = stablehlo.compare EQ, %13, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.constant dense<0x8000000000000000> : !d
  %17 = stablehlo.and %arg0, %16 : !d
  %18 = stablehlo.select %15, %17, %3 : !b, !d
  %19 = stablehlo.compare EQ, %1, %5, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.constant dense<0> : !w
  %21 = stablehlo.compare NE, %13, %20, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.and %19, %21 : !b
  %23 = stablehlo.or %18, %5 : !d
  %24 = stablehlo.compare EQ, %1, %3, UNSIGNED : (!d, !d) -> !b
  %25 = stablehlo.compare EQ, %1, %8, UNSIGNED : (!d, !d) -> !b
  %26 = stablehlo.or %24, %25 : !b
  %27 = stablehlo.constant dense<0x43f0000000000000> : !d
  %28 = stablehlo.compare LE, %27, %2, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.or %26, %28 : !b
  %30 = stablehlo.compare LT, %5, %1, UNSIGNED : (!d, !d) -> !b
  %31 = stablehlo.select %30, %14, %20 : !b, !w
  %32 = stablehlo.bitcast_convert %31 : (!w) -> !s
  %33 = stablehlo.convert %32 : (!s) -> !l
  %34 = stablehlo.bitcast_convert %33 : (!l) -> !d
  %35 = stablehlo.constant dense<63> : !d
  %36 = stablehlo.shift_right_logical %arg1, %35 : !d
  %37 = stablehlo.xor %34, %36 : !d
  %38 = stablehlo.compare NE, %37, %3, UNSIGNED : (!d, !d) -> !b
  %39 = stablehlo.select %38, %8, %3 : !b, !d
  %40 = stablehlo.or %18, %39 : !d
  %41 = stablehlo.compare NE, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %42 = stablehlo.compare EQ, %13, %20, UNSIGNED : (!w, !w) -> !b
  %43 = stablehlo.and %41, %42 : !b
  %44 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %45 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %46 = func.call @soft_div(%44, %45) : (!d, !d) -> !d
  %47 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %48 = stablehlo.compare LT, %2, %47, UNSIGNED : (!d, !d) -> !b
  %49:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %50:2 = func.call @asif_m64_pow_ln(%49#0, %49#1) : (!d, !d) -> (!d, !d)
  %51:2 = func.call @asif_m64_dd_mul_d(%50#0, %50#1, %arg1) : (!d, !d, !d) -> (!d, !d)
  %52 = stablehlo.constant dense<0x40862e6666666666> : !d
  %53 = func.call @soft_lt(%52, %51#0) : (!d, !d) -> !b
  %54 = stablehlo.or %18, %8 : !d
  %55 = stablehlo.constant dense<0x408749999999999a> : !d
  %56 = stablehlo.xor %55, %16 : !d
  %57 = func.call @soft_lt(%51#0, %56) : (!d, !d) -> !b
  %58:2 = func.call @asif_m64_pow_exp(%51#0, %51#1) : (!d, !d) -> (!d, !w)
  %59 = stablehlo.compare NE, %58#1, %20, UNSIGNED : (!w, !w) -> !b
  %60 = stablehlo.or %18, %58#0 : !d
  %61:2 = func.call @asif_m64_pow_near_0(%58#0, %1, %arg1) : (!d, !d, !d) -> (!b, !d)
  %62 = stablehlo.or %18, %61#1 : !d
  %63 = stablehlo.constant dense<true> : !b
  %64 = stablehlo.constant dense<false> : !b
  %65 = stablehlo.select %61#0, %63, %64 : !b, !b
  %66 = stablehlo.select %59, %60, %62 : !b, !d
  %67 = stablehlo.select %59, %63, %65 : !b, !b
  %68 = stablehlo.select %57, %18, %66 : !b, !d
  %69 = stablehlo.select %57, %63, %67 : !b, !b
  %70 = stablehlo.select %53, %54, %68 : !b, !d
  %71 = stablehlo.select %53, %63, %69 : !b, !b
  %72 = stablehlo.select %48, %5, %70 : !b, !d
  %73 = stablehlo.select %48, %63, %71 : !b, !b
  %74 = stablehlo.select %43, %46, %72 : !b, !d
  %75 = stablehlo.select %43, %63, %73 : !b, !b
  %76 = stablehlo.select %29, %40, %74 : !b, !d
  %77 = stablehlo.select %29, %63, %75 : !b, !b
  %78 = stablehlo.select %22, %23, %76 : !b, !d
  %79 = stablehlo.select %22, %63, %77 : !b, !b
  %80 = stablehlo.select %11, %12, %78 : !b, !d
  %81 = stablehlo.select %11, %63, %79 : !b, !b
  %82 = stablehlo.select %7, %5, %80 : !b, !d
  %83 = stablehlo.select %7, %63, %81 : !b, !b
  return %83, %82 : !b, !d
}
"#

end AsIf.TPU.HLO
