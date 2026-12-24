import AsIf.Math64.Source.Exp10
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.ExpCore
import AsIf.TPU.HLO.Text64.PowerRound
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_exp10_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x40734413509f79fe> : !d
  %1 = func.call @soft_le(%arg0, %0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0x4074400000000000> : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.xor %2, %3 : !d
  %5 = func.call @soft_lt(%4, %arg0) : (!d, !d) -> !b
  %6 = stablehlo.and %1, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4037000000000000> : !d
  %16 = func.call @soft_eq(%arg0, %15) : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0x44b52d02c7e14af6> : !d
  %18 = stablehlo.constant dense<0x407a934f0979a371> : !d
  %19 = func.call @soft_mul(%arg0, %18) : (!d, !d) -> !d
  %20 = func.call @soft_rint(%19) : (!d) -> !d
  %21 = func.call @soft_to_i32(%20) : (!d) -> !w
  %22 = stablehlo.constant dense<0x3f63441350a00000> : !d
  %23 = func.call @soft_mul(%20, %22) : (!d, !d) -> !d
  %24 = func.call @soft_sub(%arg0, %23) : (!d, !d) -> !d
  %25 = stablehlo.constant dense<0x40026bb1bbb55516> : !d
  %26:2 = func.call @asif_m64_two_prod(%24, %25) : (!d, !d) -> (!d, !d)
  %27 = stablehlo.constant dense<0x3d2348e4c44056f6> : !d
  %28 = stablehlo.constant dense<0x3caf48ad494ea3e9> : !d
  %29 = stablehlo.xor %28, %3 : !d
  %30 = func.call @soft_fma(%24, %29, %26#1) : (!d, !d, !d) -> !d
  %31 = func.call @soft_fma(%20, %27, %30) : (!d, !d, !d) -> !d
  %32:2 = func.call @asif_m64_fast_two_sum(%26#0, %31) : (!d, !d) -> (!d, !d)
  %33 = stablehlo.constant dense<127> : !w
  %34 = stablehlo.and %21, %33 : !w
  %35:2 = func.call @asif_m64_exp_core(%32#0, %32#1, %34) : (!d, !d, !w) -> (!d, !d)
  %36 = stablehlo.bitcast_convert %21 : (!w) -> !s
  %37 = stablehlo.constant dense<7> : !s
  %38 = stablehlo.shift_right_arithmetic %36, %37 : !s
  %39 = stablehlo.bitcast_convert %38 : (!s) -> !w
  %40 = stablehlo.constant dense<0x280000000000000> : !d
  %41 = stablehlo.constant dense<3> : !w
  %42:2 = func.call @asif_m64_power_round_0(%35#0, %35#1, %39, %arg0, %40, %41) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %43 = stablehlo.select %16, %17, %42#1 : !b, !d
  %44 = stablehlo.constant dense<true> : !b
  %45 = stablehlo.select %16, %44, %42#0 : !b, !b
  %46 = stablehlo.select %7, %14, %43 : !b, !d
  %47 = stablehlo.select %7, %44, %45 : !b, !b
  return %47, %46 : !b, !d
}
"#

hlo_lift Text64 r#"func.func private @as_if_exp10_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x40734413509f79fe> : !d
  %1 = func.call @soft_le(%arg0, %0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0x4074400000000000> : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.xor %2, %3 : !d
  %5 = func.call @soft_lt(%4, %arg0) : (!d, !d) -> !b
  %6 = stablehlo.and %1, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4037000000000000> : !d
  %16 = func.call @soft_eq(%arg0, %15) : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0x44b52d02c7e14af6> : !d
  %18 = stablehlo.constant dense<0x407a934f0979a371> : !d
  %19 = func.call @soft_mul(%arg0, %18) : (!d, !d) -> !d
  %20 = func.call @soft_rint(%19) : (!d) -> !d
  %21 = func.call @soft_to_i32(%20) : (!d) -> !w
  %22 = stablehlo.constant dense<0x3f63441350a00000> : !d
  %23 = func.call @soft_mul(%20, %22) : (!d, !d) -> !d
  %24 = func.call @soft_sub(%arg0, %23) : (!d, !d) -> !d
  %25 = stablehlo.constant dense<0x40026bb1bbb55516> : !d
  %26:2 = func.call @asif_m64_two_prod(%24, %25) : (!d, !d) -> (!d, !d)
  %27 = stablehlo.constant dense<0x3d2348e4c44056f6> : !d
  %28 = stablehlo.constant dense<0x3caf48ad494ea3e9> : !d
  %29 = stablehlo.xor %28, %3 : !d
  %30 = func.call @soft_fma(%24, %29, %26#1) : (!d, !d, !d) -> !d
  %31 = func.call @soft_fma(%20, %27, %30) : (!d, !d, !d) -> !d
  %32:2 = func.call @asif_m64_fast_two_sum(%26#0, %31) : (!d, !d) -> (!d, !d)
  %33 = stablehlo.constant dense<127> : !w
  %34 = stablehlo.and %21, %33 : !w
  %35:2 = func.call @asif_m64_exp_core(%32#0, %32#1, %34) : (!d, !d, !w) -> (!d, !d)
  %36 = stablehlo.bitcast_convert %21 : (!w) -> !s
  %37 = stablehlo.constant dense<7> : !s
  %38 = stablehlo.shift_right_arithmetic %36, %37 : !s
  %39 = stablehlo.bitcast_convert %38 : (!s) -> !w
  %40 = stablehlo.constant dense<0x280000000000000> : !d
  %41 = stablehlo.constant dense<3> : !w
  %42:2 = func.call @asif_m64_power_round_1(%35#0, %35#1, %39, %arg0, %40, %41) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %43 = stablehlo.select %16, %17, %42#1 : !b, !d
  %44 = stablehlo.constant dense<true> : !b
  %45 = stablehlo.select %16, %44, %42#0 : !b, !b
  %46 = stablehlo.select %7, %14, %43 : !b, !d
  %47 = stablehlo.select %7, %44, %45 : !b, !b
  return %47, %46 : !b, !d
}
"#

end AsIf.TPU.HLO
