import AsIf.Math64.Source.Fma
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.FmaCore
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_fma_cr(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.and %arg2, %0 : !d
  %4 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %5 = stablehlo.constant dense<1> : !d
  %6 = stablehlo.subtract %1, %5 : !d
  %7 = stablehlo.compare LE, %4, %6, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.subtract %2, %5 : !d
  %9 = stablehlo.compare LE, %4, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.or %7, %9 : !b
  %11 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %12 = func.call @soft_add(%11, %arg2) : (!d, !d) -> !d
  %13 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %14 = stablehlo.compare LE, %13, %3, UNSIGNED : (!d, !d) -> !b
  %15 = func.call @soft_add(%arg0, %arg2) : (!d, !d) -> !d
  %16 = stablehlo.constant dense<0> : !d
  %17 = stablehlo.compare EQ, %3, %16, UNSIGNED : (!d, !d) -> !b
  %18 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %19:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %20:2 = func.call @asif_m64_normalize(%2) : (!d) -> (!d, !d)
  %21:2 = func.call @asif_m64_normalize(%3) : (!d) -> (!d, !d)
  %22:2 = func.call @u64_mul_wide(%19#0, %20#0) : (!d, !d) -> (!d, !d)
  %23 = stablehlo.constant dense<20> : !d
  %24 = stablehlo.shift_left %22#0, %23 : !d
  %25 = stablehlo.constant dense<44> : !d
  %26 = stablehlo.shift_right_logical %22#1, %25 : !d
  %27 = stablehlo.or %24, %26 : !d
  %28 = stablehlo.shift_left %22#1, %23 : !d
  %29 = stablehlo.add %19#1, %20#1 : !d
  %30 = stablehlo.constant dense<52> : !d
  %31 = stablehlo.add %29, %30 : !d
  %32 = stablehlo.xor %arg0, %arg1 : !d
  %33 = stablehlo.constant dense<0x8000000000000000> : !d
  %34 = stablehlo.and %32, %33 : !d
  %35 = stablehlo.constant dense<8> : !d
  %36 = stablehlo.shift_left %21#0, %35 : !d
  %37 = stablehlo.constant dense<1126> : !d
  %38 = stablehlo.add %21#1, %37 : !d
  %39 = stablehlo.and %arg2, %33 : !d
  %40 = stablehlo.compare LT, %31, %38, UNSIGNED : (!d, !d) -> !b
  %41:4 = func.call @asif_m64_add_odd(%36, %16, %38, %39, %27, %28, %31, %34) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %42:4 = func.call @asif_m64_add_odd(%27, %28, %31, %34, %36, %16, %38, %39) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %43 = stablehlo.select %40, %41#0, %42#0 : !b, !d
  %44 = stablehlo.select %40, %41#1, %42#1 : !b, !d
  %45 = stablehlo.select %40, %41#2, %42#2 : !b, !d
  %46 = stablehlo.select %40, %41#3, %42#3 : !b, !d
  %47 = stablehlo.compare EQ, %43, %16, UNSIGNED : (!d, !d) -> !b
  %48 = stablehlo.compare EQ, %44, %16, UNSIGNED : (!d, !d) -> !b
  %49 = stablehlo.and %47, %48 : !b
  %50 = func.call @asif_m64_zeros(%43, %44) : (!d, !d) -> !d
  %51 = stablehlo.subtract %50, %5 : !d
  %52:2 = func.call @u128_shl(%43, %44, %51) : (!d, !d, !d) -> (!d, !d)
  %53 = stablehlo.subtract %45, %51 : !d
  %54 = func.call @asif_m64_round_even(%52#0, %52#1, %53) : (!d, !d, !d) -> !d
  %55 = stablehlo.add %46, %54 : !d
  %56 = stablehlo.select %49, %16, %55 : !b, !d
  %57 = stablehlo.select %17, %18, %56 : !b, !d
  %58 = stablehlo.select %14, %15, %57 : !b, !d
  %59 = stablehlo.select %10, %12, %58 : !b, !d
  return %59 : !d
}
"#

end AsIf.TPU.HLO
