import AsIf.Math64.Source.Dd
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_dd_mul_d(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_prod(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %1 = func.call @soft_fma(%arg1, %arg2, %0#1) : (!d, !d, !d) -> !d
  return %0#0, %1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_dd_norm(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  return %0#0, %0#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_dd_div(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0 = func.call @soft_div(%arg0, %arg2) : (!d, !d) -> !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_fma(%2, %arg2, %arg0) : (!d, !d, !d) -> !d
  %4 = stablehlo.xor %0, %1 : !d
  %5 = func.call @soft_add(%3, %arg1) : (!d, !d) -> !d
  %6 = func.call @soft_fma(%4, %arg3, %5) : (!d, !d, !d) -> !d
  %7 = func.call @soft_div(%6, %arg2) : (!d, !d) -> !d
  return %0, %7 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_dd_sqrt(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_sqrt(%arg0) : (!d) -> !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_fma(%2, %0, %arg0) : (!d, !d, !d) -> !d
  %4 = func.call @soft_add(%3, %arg1) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %6 = func.call @soft_mul(%4, %5) : (!d, !d) -> !d
  %7 = func.call @soft_div(%6, %0) : (!d, !d) -> !d
  return %0, %7 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_dd_mul(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_prod(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %1 = func.call @soft_fma(%arg1, %arg2, %0#1) : (!d, !d, !d) -> !d
  %2 = func.call @soft_fma(%arg0, %arg3, %1) : (!d, !d, !d) -> !d
  return %0#0, %2 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_dd_add(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_sum(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %1 = func.call @soft_add(%arg1, %arg3) : (!d, !d) -> !d
  %2 = func.call @soft_add(%0#1, %1) : (!d, !d) -> !d
  return %0#0, %2 : !d, !d
}
"#

end AsIf.TPU.HLO
