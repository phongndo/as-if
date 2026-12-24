import AsIf.Math64.Source.Hypotf
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft32
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @as_if_hypotf_cr(%arg0: !w, %arg1: !w) -> !w {
  %0 = func.call @soft_widen(%arg0) : (!w) -> !d
  %1 = func.call @soft_widen(%arg0) : (!w) -> !d
  %2 = func.call @soft_mul(%0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_widen(%arg1) : (!w) -> !d
  %4 = func.call @soft_widen(%arg1) : (!w) -> !d
  %5 = func.call @soft_mul(%3, %4) : (!d, !d) -> !d
  %6 = func.call @soft_add(%2, %5) : (!d, !d) -> !d
  %7 = func.call @soft_sqrt(%6) : (!d) -> !d
  %8 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %9 = stablehlo.compare LE, %8, %7, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7fffffff> : !w
  %11 = stablehlo.and %arg0, %10 : !w
  %12 = stablehlo.constant dense<0x7f800000> : !w
  %13 = stablehlo.compare EQ, %11, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.and %arg1, %10 : !w
  %15 = stablehlo.compare EQ, %14, %12, UNSIGNED : (!w, !w) -> !b
  %16 = func.call @soft32_add(%arg0, %arg1) : (!w, !w) -> !w
  %17 = stablehlo.select %15, %12, %16 : !b, !w
  %18 = stablehlo.select %13, %12, %17 : !b, !w
  %19 = stablehlo.constant dense<0xfffffff> : !d
  %20 = stablehlo.and %7, %19 : !d
  %21 = stablehlo.constant dense<0> : !d
  %22 = stablehlo.compare EQ, %20, %21, UNSIGNED : (!d, !d) -> !b
  %23 = func.call @soft_lt(%2, %5) : (!d, !d) -> !b
  %24 = stablehlo.select %23, %5, %2 : !b, !d
  %25 = func.call @soft_lt(%2, %5) : (!d, !d) -> !b
  %26 = stablehlo.select %25, %2, %5 : !b, !d
  %27 = func.call @soft_mul(%7, %7) : (!d, !d) -> !d
  %28 = func.call @soft_sub(%27, %24) : (!d, !d) -> !d
  %29 = func.call @soft_lt(%28, %26) : (!d, !d) -> !b
  %30 = stablehlo.constant dense<1> : !d
  %31 = stablehlo.add %7, %30 : !d
  %32 = func.call @soft_lt(%26, %28) : (!d, !d) -> !b
  %33 = stablehlo.subtract %7, %30 : !d
  %34 = stablehlo.select %32, %33, %7 : !b, !d
  %35 = stablehlo.select %29, %31, %34 : !b, !d
  %36 = stablehlo.select %22, %35, %7 : !b, !d
  %37 = func.call @soft_narrow(%36) : (!d) -> !w
  %38 = stablehlo.select %9, %18, %37 : !b, !w
  return %38 : !w
}
"#

end AsIf.TPU.HLO
