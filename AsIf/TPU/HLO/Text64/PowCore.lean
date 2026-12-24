import AsIf.Math64.Source.Pow
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.ExpCore
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_pow_tail(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x3fc5555555555555> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = stablehlo.constant dense<0x3fc999999999999a> : !d
  %4 = func.call @soft_fma(%arg0, %2, %3) : (!d, !d, !d) -> !d
  %5 = stablehlo.constant dense<0x3fc0000000000000> : !d
  %6 = stablehlo.xor %5, %1 : !d
  %7 = stablehlo.constant dense<0x3fc2492492492492> : !d
  %8 = func.call @soft_fma(%arg0, %6, %7) : (!d, !d, !d) -> !d
  %9 = stablehlo.constant dense<0x3fb999999999999a> : !d
  %10 = stablehlo.xor %9, %1 : !d
  %11 = stablehlo.constant dense<0x3fbc71c71c71c71c> : !d
  %12 = func.call @soft_fma(%arg0, %10, %11) : (!d, !d, !d) -> !d
  %13 = func.call @soft_mul(%arg1, %arg1) : (!d, !d) -> !d
  %14 = stablehlo.constant dense<0x3fb745d1745d1746> : !d
  %15 = func.call @soft_fma(%arg1, %14, %12) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%arg1, %8, %4) : (!d, !d, !d) -> !d
  %17 = func.call @soft_fma(%13, %15, %16) : (!d, !d, !d) -> !d
  %18 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %19 = stablehlo.xor %18, %1 : !d
  %20 = func.call @soft_mul(%arg1, %17) : (!d, !d) -> !d
  %21 = func.call @soft_fma(%arg0, %19, %20) : (!d, !d, !d) -> !d
  return %21 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_pow_ln(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0:3 = func.call @asif_m64_ln_reduce(%arg0, %arg1) : (!d, !d) -> (!d, !d, !d)
  %1:2 = func.call @asif_m64_two_prod(%0#2, %0#2) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %3 = func.call @asif_m64_pow_tail(%0#2, %1#0) : (!d, !d) -> !d
  %4:2 = func.call @asif_m64_fast_two_sum(%2, %3) : (!d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_two_prod(%0#2, %1#0) : (!d, !d) -> (!d, !d)
  %6 = func.call @soft_fma(%0#2, %1#1, %5#1) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x3c75555555555555> : !d
  %8 = func.call @soft_add(%4#1, %7) : (!d, !d) -> !d
  %9:2 = func.call @asif_m64_dd_mul(%5#0, %6, %4#0, %8) : (!d, !d, !d, !d) -> (!d, !d)
  %10:2 = func.call @asif_m64_fast_two_sum(%0#0, %0#2) : (!d, !d) -> (!d, !d)
  %11 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %12 = func.call @soft_mul(%1#0, %11) : (!d, !d) -> !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.xor %12, %13 : !d
  %15:2 = func.call @asif_m64_fast_two_sum(%10#0, %14) : (!d, !d) -> (!d, !d)
  %16:2 = func.call @asif_m64_fast_two_sum(%15#0, %9#0) : (!d, !d) -> (!d, !d)
  %17 = func.call @soft_add(%10#1, %15#1) : (!d, !d) -> !d
  %18 = func.call @soft_mul(%1#1, %11) : (!d, !d) -> !d
  %19 = func.call @soft_sub(%0#1, %18) : (!d, !d) -> !d
  %20 = func.call @soft_add(%9#1, %19) : (!d, !d) -> !d
  %21 = func.call @soft_add(%16#1, %20) : (!d, !d) -> !d
  %22 = func.call @soft_add(%17, %21) : (!d, !d) -> !d
  %23:2 = func.call @asif_m64_fast_two_sum(%16#0, %22) : (!d, !d) -> (!d, !d)
  return %23#0, %23#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_pow_exp(%arg0: !d, %arg1: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = func.call @soft_to_i32(%2) : (!d) -> !w
  %4 = stablehlo.constant dense<0x3f762e42fefa0000> : !d
  %5 = func.call @soft_mul(%2, %4) : (!d, !d) -> !d
  %6 = func.call @soft_sub(%arg0, %5) : (!d, !d) -> !d
  %7 = stablehlo.constant dense<0x3d0cf79abc9e3b3a> : !d
  %8 = stablehlo.constant dense<0x8000000000000000> : !d
  %9 = stablehlo.xor %7, %8 : !d
  %10 = func.call @soft_fma(%2, %9, %arg1) : (!d, !d, !d) -> !d
  %11:2 = func.call @asif_m64_fast_two_sum(%6, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<127> : !w
  %13 = stablehlo.and %3, %12 : !w
  %14:2 = func.call @asif_m64_exp_core(%11#0, %11#1, %13) : (!d, !d, !w) -> (!d, !d)
  %15 = stablehlo.bitcast_convert %3 : (!w) -> !s
  %16 = stablehlo.constant dense<7> : !s
  %17 = stablehlo.shift_right_arithmetic %15, %16 : !s
  %18 = stablehlo.bitcast_convert %17 : (!s) -> !w
  %19 = stablehlo.constant dense<0xfffffc03> : !w
  %20 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %21 = stablehlo.bitcast_convert %19 : (!w) -> !s
  %22 = stablehlo.compare LT, %20, %21, SIGNED : (!s, !s) -> !b
  %23 = stablehlo.constant dense<66> : !w
  %24:2 = func.call @asif_m64_dd_code(%14#0, %14#1, %18, %23) : (!d, !d, !w, !w) -> (!d, !w)
  %25:2 = func.call @asif_m64_dd_near(%14#0, %14#1, %23) : (!d, !d, !w) -> (!d, !w)
  %26 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %27 = stablehlo.convert %26 : (!s) -> !l
  %28 = stablehlo.bitcast_convert %27 : (!l) -> !d
  %29 = stablehlo.constant dense<52> : !d
  %30 = stablehlo.shift_left %28, %29 : !d
  %31 = stablehlo.add %25#0, %30 : !d
  %32 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %33 = stablehlo.compare LE, %32, %31, UNSIGNED : (!d, !d) -> !b
  %34 = stablehlo.constant dense<1> : !w
  %35 = stablehlo.select %33, %32, %31 : !b, !d
  %36 = stablehlo.select %33, %34, %25#1 : !b, !w
  %37 = stablehlo.select %22, %24#0, %35 : !b, !d
  %38 = stablehlo.select %22, %24#1, %36 : !b, !w
  return %37, %38 : !d, !w
}
"#

end AsIf.TPU.HLO
