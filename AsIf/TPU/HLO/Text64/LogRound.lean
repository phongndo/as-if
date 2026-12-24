import AsIf.Math64.Source.LogRound
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.LnSide
import AsIf.TPU.HLO.Text64.Round
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_log_special(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.shift_left %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0xfff0000000000000> : !d
  %5 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %8 = stablehlo.select %6, %arg0, %7 : !b, !d
  %9 = stablehlo.select %3, %4, %8 : !b, !d
  return %9 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_log_exact_0(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.xor %arg0, %1 : !d
  %3 = stablehlo.xor %arg1, %1 : !d
  %4:3 = func.call @asif_m64_to_fix(%2, %3) : (!d, !d) -> (!d, !d, !w)
  %5 = stablehlo.constant dense<0> : !d
  %6:2 = func.call @u128_sub(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %7 = func.call @asif_m64_nearest(%6#0, %6#1, %4#2) : (!d, !d, !w) -> !d
  %8:2 = func.call @u128_add(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %9 = func.call @asif_m64_nearest(%8#0, %8#1, %4#2) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %7, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.add %1, %7 : !d
  %12 = stablehlo.constant dense<true> : !b
  %13 = stablehlo.constant dense<false> : !b
  %14 = stablehlo.select %10, %12, %13 : !b, !b
  return %14, %11 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_log_exact_1(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.xor %arg0, %1 : !d
  %3 = stablehlo.xor %arg1, %1 : !d
  %4:3 = func.call @asif_m64_to_fix(%2, %3) : (!d, !d) -> (!d, !d, !w)
  %5 = stablehlo.constant dense<0> : !d
  %6:2 = func.call @u128_sub(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %7 = func.call @asif_m64_nearest(%6#0, %6#1, %4#2) : (!d, !d, !w) -> !d
  %8:2 = func.call @u128_add(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %9 = func.call @asif_m64_nearest(%8#0, %8#1, %4#2) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %7, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.add %1, %7 : !d
  %12:2 = func.call @asif_m64_mid(%7) : (!d) -> (!d, !w)
  %13 = stablehlo.constant dense<63> : !d
  %14 = stablehlo.shift_right_logical %1, %13 : !d
  %15 = stablehlo.convert %14 : (!d) -> !w
  %16 = stablehlo.constant dense<0> : !w
  %17 = stablehlo.subtract %16, %12#1 : !w
  %18 = stablehlo.constant dense<5> : !d
  %19 = stablehlo.shift_left %arg2, %18 : !d
  %20 = stablehlo.convert %arg3 : (!d) -> !w
  %21 = stablehlo.constant dense<1074> : !w
  %22 = stablehlo.subtract %20, %21 : !w
  %23:2 = func.call @asif_m64_ln_side_1(%15, %12#0, %17, %arg4, %arg5, %19, %22) : (!w, !d, !w, !d, !w, !d, !w) -> (!b, !w)
  %24 = stablehlo.compare EQ, %23#1, %15, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.constant dense<1> : !d
  %26 = stablehlo.add %7, %25 : !d
  %27 = stablehlo.select %24, %26, %7 : !b, !d
  %28 = stablehlo.add %1, %27 : !d
  %29 = stablehlo.constant dense<true> : !b
  %30 = stablehlo.constant dense<false> : !b
  %31 = stablehlo.select %23#0, %29, %30 : !b, !b
  %32 = stablehlo.select %10, %11, %28 : !b, !d
  %33 = stablehlo.select %10, %29, %31 : !b, !b
  return %33, %32 : !b, !d
}
"#

end AsIf.TPU.HLO
