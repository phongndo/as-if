import AsIf.Math64.Source.Exp
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.ExpCore
import AsIf.TPU.HLO.Text64.PowerRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_exp_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4087500000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x40862e42fefa39ef> : !d
  %5 = func.call @soft_le(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f762e42fefa0000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3d0cf79abc9e3b3a> : !d
  %23 = stablehlo.xor %22, %1 : !d
  %24 = func.call @soft_mul(%17, %23) : (!d, !d) -> !d
  %25:2 = func.call @asif_m64_fast_two_sum(%21, %24) : (!d, !d) -> (!d, !d)
  %26 = stablehlo.constant dense<127> : !w
  %27 = stablehlo.and %18, %26 : !w
  %28:2 = func.call @asif_m64_exp_core(%25#0, %25#1, %27) : (!d, !d, !w) -> (!d, !d)
  %29 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %30 = stablehlo.constant dense<7> : !s
  %31 = stablehlo.shift_right_arithmetic %29, %30 : !s
  %32 = stablehlo.bitcast_convert %31 : (!s) -> !w
  %33 = stablehlo.constant dense<0> : !w
  %34:2 = func.call @asif_m64_power_round_0(%28#0, %28#1, %32, %arg0, %8, %33) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %35 = stablehlo.select %7, %14, %34#1 : !b, !d
  %36 = stablehlo.constant dense<true> : !b
  %37 = stablehlo.select %7, %36, %34#0 : !b, !b
  return %37, %35 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_exp_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4087500000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x40862e42fefa39ef> : !d
  %5 = func.call @soft_le(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f762e42fefa0000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3d0cf79abc9e3b3a> : !d
  %23 = stablehlo.xor %22, %1 : !d
  %24 = func.call @soft_mul(%17, %23) : (!d, !d) -> !d
  %25:2 = func.call @asif_m64_fast_two_sum(%21, %24) : (!d, !d) -> (!d, !d)
  %26 = stablehlo.constant dense<127> : !w
  %27 = stablehlo.and %18, %26 : !w
  %28:2 = func.call @asif_m64_exp_core(%25#0, %25#1, %27) : (!d, !d, !w) -> (!d, !d)
  %29 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %30 = stablehlo.constant dense<7> : !s
  %31 = stablehlo.shift_right_arithmetic %29, %30 : !s
  %32 = stablehlo.bitcast_convert %31 : (!s) -> !w
  %33 = stablehlo.constant dense<0> : !w
  %34:2 = func.call @asif_m64_power_round_1(%28#0, %28#1, %32, %arg0, %8, %33) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %35 = stablehlo.select %7, %14, %34#1 : !b, !d
  %36 = stablehlo.constant dense<true> : !b
  %37 = stablehlo.select %7, %36, %34#0 : !b, !b
  return %37, %35 : !b, !d
}
"#

end AsIf.TPU.HLO
