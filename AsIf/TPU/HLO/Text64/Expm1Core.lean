import AsIf.Math64.Source.Expm1
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.ExpCore
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_exp_parts(%arg0: !d) -> (!d, !d, !w) {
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
  %10 = func.call @soft_mul(%2, %9) : (!d, !d) -> !d
  %11:2 = func.call @asif_m64_fast_two_sum(%6, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<127> : !w
  %13 = stablehlo.and %3, %12 : !w
  %14:2 = func.call @asif_m64_exp_core(%11#0, %11#1, %13) : (!d, !d, !w) -> (!d, !d)
  %15 = stablehlo.bitcast_convert %3 : (!w) -> !s
  %16 = stablehlo.constant dense<7> : !s
  %17 = stablehlo.shift_right_arithmetic %15, %16 : !s
  %18 = stablehlo.bitcast_convert %17 : (!s) -> !w
  return %14#0, %14#1, %18 : !d, !d, !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_expm1_ratio(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_prod(%arg0, %arg0) : (!d, !d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3f81111111111111> : !d
  %2 = stablehlo.constant dense<0x3fa5555555555555> : !d
  %3 = func.call @soft_fma(%arg0, %1, %2) : (!d, !d, !d) -> !d
  %4 = stablehlo.constant dense<0x3f2a01a01a01a01a> : !d
  %5 = stablehlo.constant dense<0x3f56c16c16c16c17> : !d
  %6 = func.call @soft_fma(%arg0, %4, %5) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x3ec71de3a556c734> : !d
  %8 = stablehlo.constant dense<0x3efa01a01a01a01a> : !d
  %9 = func.call @soft_fma(%arg0, %7, %8) : (!d, !d, !d) -> !d
  %10 = stablehlo.constant dense<0x3e5ae64567f544e4> : !d
  %11 = stablehlo.constant dense<0x3e927e4fb7789f5c> : !d
  %12 = func.call @soft_fma(%arg0, %10, %11) : (!d, !d, !d) -> !d
  %13 = func.call @soft_mul(%0#0, %0#0) : (!d, !d) -> !d
  %14 = func.call @soft_fma(%0#0, %12, %9) : (!d, !d, !d) -> !d
  %15 = func.call @soft_fma(%0#0, %6, %3) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%13, %14, %15) : (!d, !d, !d) -> !d
  %17 = stablehlo.constant dense<0x3fc5555555555555> : !d
  %18:2 = func.call @asif_m64_two_prod(%0#0, %17) : (!d, !d) -> (!d, !d)
  %19 = stablehlo.constant dense<0x3c65555555555555> : !d
  %20 = func.call @soft_fma(%0#1, %17, %18#1) : (!d, !d, !d) -> !d
  %21 = func.call @soft_fma(%0#0, %19, %20) : (!d, !d, !d) -> !d
  %22 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %23 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %24 = func.call @soft_mul(%arg0, %23) : (!d, !d) -> !d
  %25:2 = func.call @asif_m64_fast_two_sum(%22, %24) : (!d, !d) -> (!d, !d)
  %26:2 = func.call @asif_m64_fast_two_sum(%25#0, %18#0) : (!d, !d) -> (!d, !d)
  %27 = func.call @soft_mul(%arg0, %0#0) : (!d, !d) -> !d
  %28 = func.call @soft_add(%25#1, %21) : (!d, !d) -> !d
  %29 = func.call @soft_add(%26#1, %28) : (!d, !d) -> !d
  %30 = func.call @soft_fma(%27, %16, %29) : (!d, !d, !d) -> !d
  return %26#0, %30 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_expm1_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3fb0000000000000> : !d
  %3 = func.call @soft_lt(%1, %2) : (!d, !d) -> !b
  %4:2 = func.call @asif_m64_expm1_ratio(%arg0) : (!d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_mul_d(%4#0, %4#1, %arg0) : (!d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_dd_norm(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %7:3 = func.call @asif_m64_exp_parts(%arg0) : (!d) -> (!d, !d, !w)
  %8 = stablehlo.constant dense<1023> : !w
  %9 = stablehlo.add %7#2, %8 : !w
  %10 = stablehlo.bitcast_convert %9 : (!w) -> !s
  %11 = stablehlo.convert %10 : (!s) -> !l
  %12 = stablehlo.bitcast_convert %11 : (!l) -> !d
  %13 = stablehlo.constant dense<52> : !d
  %14 = stablehlo.shift_left %12, %13 : !d
  %15 = func.call @soft_mul(%7#0, %14) : (!d, !d) -> !d
  %16 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %17 = stablehlo.constant dense<0x8000000000000000> : !d
  %18 = stablehlo.xor %16, %17 : !d
  %19:2 = func.call @asif_m64_two_sum(%15, %18) : (!d, !d) -> (!d, !d)
  %20 = func.call @soft_fma(%7#1, %14, %19#1) : (!d, !d, !d) -> !d
  %21:2 = func.call @asif_m64_fast_two_sum(%19#0, %20) : (!d, !d) -> (!d, !d)
  %22 = stablehlo.select %3, %6#0, %21#0 : !b, !d
  %23 = stablehlo.select %3, %6#1, %21#1 : !b, !d
  return %22, %23 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_exp_dd(%arg0: !d) -> (!d, !d) {
  %0:3 = func.call @asif_m64_exp_parts(%arg0) : (!d) -> (!d, !d, !w)
  %1 = stablehlo.constant dense<1023> : !w
  %2 = stablehlo.add %0#2, %1 : !w
  %3 = stablehlo.bitcast_convert %2 : (!w) -> !s
  %4 = stablehlo.convert %3 : (!s) -> !l
  %5 = stablehlo.bitcast_convert %4 : (!l) -> !d
  %6 = stablehlo.constant dense<52> : !d
  %7 = stablehlo.shift_left %5, %6 : !d
  %8 = func.call @soft_mul(%0#0, %7) : (!d, !d) -> !d
  %9 = func.call @soft_mul(%0#1, %7) : (!d, !d) -> !d
  %10:2 = func.call @asif_m64_fast_two_sum(%8, %9) : (!d, !d) -> (!d, !d)
  return %10#0, %10#1 : !d, !d
}
"#

end AsIf.TPU.HLO
