import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 13. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span253_clear_0 : span253.part (tinyAt true kappa 56 span253.n) 0 2 = true := by decide +kernel
theorem span253_clear_1 : span253.part (tinyAt true kappa 56 span253.n) 2 2 = true := by decide +kernel
theorem span253_clear : span253.part (tinyAt true kappa 56 span253.n) 0 span253.count = true :=
  Span.join span253_clear_0 span253_clear_1 rfl rfl
theorem span254_clear_0 : span254.part (tinyAt true kappa 55 span254.n) 0 2 = true := by decide +kernel
theorem span254_clear_1 : span254.part (tinyAt true kappa 55 span254.n) 2 2 = true := by decide +kernel
theorem span254_clear : span254.part (tinyAt true kappa 55 span254.n) 0 span254.count = true :=
  Span.join span254_clear_0 span254_clear_1 rfl rfl
theorem span255_clear_0 : span255.part (tinyAt true kappa 54 span255.n) 0 2 = true := by decide +kernel
theorem span255_clear_1 : span255.part (tinyAt true kappa 54 span255.n) 2 2 = true := by decide +kernel
theorem span255_clear : span255.part (tinyAt true kappa 54 span255.n) 0 span255.count = true :=
  Span.join span255_clear_0 span255_clear_1 rfl rfl
theorem span256_clear_0 : span256.part (tinyAt true kappa 53 span256.n) 0 2 = true := by decide +kernel
theorem span256_clear_1 : span256.part (tinyAt true kappa 53 span256.n) 2 2 = true := by decide +kernel
theorem span256_clear : span256.part (tinyAt true kappa 53 span256.n) 0 span256.count = true :=
  Span.join span256_clear_0 span256_clear_1 rfl rfl
theorem span257_clear_0 : span257.part (tinyAt true kappa 52 span257.n) 0 2 = true := by decide +kernel
theorem span257_clear_1 : span257.part (tinyAt true kappa 52 span257.n) 2 2 = true := by decide +kernel
theorem span257_clear : span257.part (tinyAt true kappa 52 span257.n) 0 span257.count = true :=
  Span.join span257_clear_0 span257_clear_1 rfl rfl
theorem span258_clear_0 : span258.part (tinyAt true kappa 51 span258.n) 0 2 = true := by decide +kernel
theorem span258_clear_1 : span258.part (tinyAt true kappa 51 span258.n) 2 2 = true := by decide +kernel
theorem span258_clear : span258.part (tinyAt true kappa 51 span258.n) 0 span258.count = true :=
  Span.join span258_clear_0 span258_clear_1 rfl rfl
theorem span259_clear_0 : span259.part (tinyAt true kappa 50 span259.n) 0 2 = true := by decide +kernel
theorem span259_clear_1 : span259.part (tinyAt true kappa 50 span259.n) 2 2 = true := by decide +kernel
theorem span259_clear : span259.part (tinyAt true kappa 50 span259.n) 0 span259.count = true :=
  Span.join span259_clear_0 span259_clear_1 rfl rfl
theorem span260_clear_0 : span260.part (tinyAt true kappa 49 span260.n) 0 2 = true := by decide +kernel
theorem span260_clear_1 : span260.part (tinyAt true kappa 49 span260.n) 2 2 = true := by decide +kernel
theorem span260_clear : span260.part (tinyAt true kappa 49 span260.n) 0 span260.count = true :=
  Span.join span260_clear_0 span260_clear_1 rfl rfl
theorem span261_clear_0 : span261.part (tinyAt true kappa 48 span261.n) 0 2 = true := by decide +kernel
theorem span261_clear_1 : span261.part (tinyAt true kappa 48 span261.n) 2 2 = true := by decide +kernel
theorem span261_clear : span261.part (tinyAt true kappa 48 span261.n) 0 span261.count = true :=
  Span.join span261_clear_0 span261_clear_1 rfl rfl
theorem span262_clear_0 : span262.part (tinyAt true kappa 47 span262.n) 0 2 = true := by decide +kernel
theorem span262_clear_1 : span262.part (tinyAt true kappa 47 span262.n) 2 2 = true := by decide +kernel
theorem span262_clear : span262.part (tinyAt true kappa 47 span262.n) 0 span262.count = true :=
  Span.join span262_clear_0 span262_clear_1 rfl rfl
theorem span263_clear_0 : span263.part (tinyAt true kappa 46 span263.n) 0 2 = true := by decide +kernel
theorem span263_clear_1 : span263.part (tinyAt true kappa 46 span263.n) 2 2 = true := by decide +kernel
theorem span263_clear : span263.part (tinyAt true kappa 46 span263.n) 0 span263.count = true :=
  Span.join span263_clear_0 span263_clear_1 rfl rfl

end AsIf.Logerfc
