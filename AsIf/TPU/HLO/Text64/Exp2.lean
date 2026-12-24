import AsIf.Math64.Source.Exp2
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.ExpCore
import AsIf.TPU.HLO.Text64.PowerRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_exp2_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4090cc0000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x4090000000000000> : !d
  %5 = func.call @soft_lt(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4060000000000000> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f80000000000000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3fe62e42fefa39ef> : !d
  %23 = func.call @soft_mul(%21, %22) : (!d, !d) -> !d
  %24 = stablehlo.xor %23, %1 : !d
  %25 = func.call @soft_fma(%21, %22, %24) : (!d, !d, !d) -> !d
  %26 = stablehlo.constant dense<0x3c7abc9e3b39803f> : !d
  %27 = func.call @soft_mul(%21, %26) : (!d, !d) -> !d
  %28 = func.call @soft_add(%25, %27) : (!d, !d) -> !d
  %29 = stablehlo.constant dense<127> : !w
  %30 = stablehlo.and %18, %29 : !w
  %31:2 = func.call @asif_m64_exp_core(%23, %28, %30) : (!d, !d, !w) -> (!d, !d)
  %32 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %33 = stablehlo.constant dense<7> : !s
  %34 = stablehlo.shift_right_arithmetic %32, %33 : !s
  %35 = stablehlo.bitcast_convert %34 : (!s) -> !w
  %36 = stablehlo.constant dense<0x200000000000000> : !d
  %37 = stablehlo.constant dense<1> : !w
  %38:2 = func.call @asif_m64_power_round_0(%31#0, %31#1, %35, %arg0, %36, %37) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %39 = stablehlo.select %7, %14, %38#1 : !b, !d
  %40 = stablehlo.constant dense<true> : !b
  %41 = stablehlo.select %7, %40, %38#0 : !b, !b
  return %41, %39 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_exp2_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4090cc0000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x4090000000000000> : !d
  %5 = func.call @soft_lt(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4060000000000000> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f80000000000000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3fe62e42fefa39ef> : !d
  %23 = func.call @soft_mul(%21, %22) : (!d, !d) -> !d
  %24 = stablehlo.xor %23, %1 : !d
  %25 = func.call @soft_fma(%21, %22, %24) : (!d, !d, !d) -> !d
  %26 = stablehlo.constant dense<0x3c7abc9e3b39803f> : !d
  %27 = func.call @soft_mul(%21, %26) : (!d, !d) -> !d
  %28 = func.call @soft_add(%25, %27) : (!d, !d) -> !d
  %29 = stablehlo.constant dense<127> : !w
  %30 = stablehlo.and %18, %29 : !w
  %31:2 = func.call @asif_m64_exp_core(%23, %28, %30) : (!d, !d, !w) -> (!d, !d)
  %32 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %33 = stablehlo.constant dense<7> : !s
  %34 = stablehlo.shift_right_arithmetic %32, %33 : !s
  %35 = stablehlo.bitcast_convert %34 : (!s) -> !w
  %36 = stablehlo.constant dense<0x200000000000000> : !d
  %37 = stablehlo.constant dense<1> : !w
  %38:2 = func.call @asif_m64_power_round_1(%31#0, %31#1, %35, %arg0, %36, %37) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %39 = stablehlo.select %7, %14, %38#1 : !b, !d
  %40 = stablehlo.constant dense<true> : !b
  %41 = stablehlo.select %7, %40, %38#0 : !b, !b
  return %41, %39 : !b, !d
}
"#

end AsIf.TPU.HLO
