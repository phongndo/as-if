import AsIf.Math64.Source.Fmaf
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_fmaf_cr(%arg0: !w, %arg1: !w, %arg2: !w) -> !w {
  %0 = func.call @soft_widen(%arg0) : (!w) -> !d
  %1 = func.call @soft_widen(%arg1) : (!w) -> !d
  %2 = func.call @soft_mul(%0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_widen(%arg2) : (!w) -> !d
  %4:2 = func.call @asif_m64_two_sum(%2, %3) : (!d, !d) -> (!d, !d)
  %5 = stablehlo.constant dense<0> : !d
  %6 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %7 = stablehlo.and %4#1, %6 : !d
  %8 = func.call @soft_lt(%5, %7) : (!d, !d) -> !b
  %9 = stablehlo.constant dense<1> : !d
  %10 = stablehlo.and %4#0, %9 : !d
  %11 = stablehlo.compare EQ, %10, %5, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.and %8, %11 : !b
  %13 = func.call @soft_lt(%5, %4#0) : (!d, !d) -> !b
  %14 = func.call @soft_lt(%5, %4#1) : (!d, !d) -> !b
  %15 = stablehlo.compare EQ, %13, %14, UNSIGNED : (!b, !b) -> !b
  %16 = stablehlo.add %4#0, %9 : !d
  %17 = stablehlo.subtract %4#0, %9 : !d
  %18 = stablehlo.select %15, %16, %17 : !b, !d
  %19 = stablehlo.select %12, %18, %4#0 : !b, !d
  %20 = func.call @soft_narrow(%19) : (!d) -> !w
  return %20 : !w
}
"#

end AsIf.TPU.HLO
