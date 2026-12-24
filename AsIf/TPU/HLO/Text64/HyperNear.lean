import AsIf.Math64.Source.HyperNear
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Expm1Core
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_exp_far(%arg0: !d, %arg1: !w) -> (!d, !w) {
  %0:3 = func.call @asif_m64_exp_parts(%arg0) : (!d) -> (!d, !d, !w)
  %1 = stablehlo.subtract %0#2, %arg1 : !w
  %2 = stablehlo.constant dense<0x3ba5000000000000> : !d
  %3 = func.call @soft_add(%0#1, %2) : (!d, !d) -> !d
  %4 = func.call @soft_add(%0#0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_sub(%0#1, %2) : (!d, !d) -> !d
  %6 = func.call @soft_add(%0#0, %5) : (!d, !d) -> !d
  %7 = func.call @soft_eq(%4, %6) : (!d, !d) -> !b
  %8 = stablehlo.constant dense<1022> : !w
  %9 = stablehlo.bitcast_convert %1 : (!w) -> !s
  %10 = stablehlo.bitcast_convert %8 : (!w) -> !s
  %11 = stablehlo.compare LE, %9, %10, SIGNED : (!s, !s) -> !b
  %12 = stablehlo.and %7, %11 : !b
  %13 = stablehlo.bitcast_convert %1 : (!w) -> !s
  %14 = stablehlo.convert %13 : (!s) -> !l
  %15 = stablehlo.bitcast_convert %14 : (!l) -> !d
  %16 = stablehlo.constant dense<52> : !d
  %17 = stablehlo.shift_left %15, %16 : !d
  %18 = stablehlo.add %4, %17 : !d
  %19 = stablehlo.constant dense<1> : !w
  %20 = stablehlo.constant dense<69> : !w
  %21:2 = func.call @asif_m64_dd_code(%0#0, %0#1, %1, %20) : (!d, !d, !w, !w) -> (!d, !w)
  %22 = stablehlo.select %12, %18, %21#0 : !b, !d
  %23 = stablehlo.select %12, %19, %21#1 : !b, !w
  return %22, %23 : !d, !w
}
"#

end AsIf.TPU.HLO
