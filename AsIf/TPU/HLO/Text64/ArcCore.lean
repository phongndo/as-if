import AsIf.Math64.Source.ArcCore
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_ln_twice(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %1:2 = func.call @asif_m64_ln(%0#0, %0#1) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x3fe62e42fefa3800> : !d
  %3 = stablehlo.constant dense<0x3d2ef35793c76730> : !d
  %4:2 = func.call @asif_m64_dd_add(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_norm(%4#0, %4#1) : (!d, !d) -> (!d, !d)
  return %5#0, %5#1 : !d, !d
}
"#

end AsIf.TPU.HLO
