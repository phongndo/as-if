import AsIf.Math64.Source.Base
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_two_sum(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %1 = func.call @soft_sub(%0, %arg0) : (!d, !d) -> !d
  %2 = func.call @soft_sub(%0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_sub(%arg0, %2) : (!d, !d) -> !d
  %4 = func.call @soft_sub(%arg1, %1) : (!d, !d) -> !d
  %5 = func.call @soft_add(%3, %4) : (!d, !d) -> !d
  return %0, %5 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_fast_two_sum(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %1 = func.call @soft_sub(%0, %arg0) : (!d, !d) -> !d
  %2 = func.call @soft_sub(%arg1, %1) : (!d, !d) -> !d
  return %0, %2 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_two_prod(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_fma(%arg0, %arg1, %2) : (!d, !d, !d) -> !d
  return %0, %3 : !d, !d
}
"#

end AsIf.TPU.HLO
