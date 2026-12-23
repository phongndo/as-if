import AsIf.MathCore.Log1mexpRuns

/-! The sweeps of the function, part 4. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk336_clear_0 : walk336.r.part (backAt job.inv walk336.r.g walk336.u walk336.r.n 9 9) 0 17 = true := by decide +kernel
theorem walk336_clear_1 : walk336.r.part (backAt job.inv walk336.r.g walk336.u walk336.r.n 9 9) 17 17 = true := by decide +kernel
theorem walk336_clear : walk336.r.part (backAt job.inv walk336.r.g walk336.u walk336.r.n 9 9) 0 walk336.r.count = true :=
  Span.join walk336_clear_0 walk336_clear_1 rfl rfl
theorem walk337_clear : walk337.r.part (backAt job.inv walk337.r.g walk337.u walk337.r.n 8 8) 0 walk337.r.count = true := by decide +kernel
theorem walk338_clear_0 : walk338.r.part (backAt job.inv walk338.r.g walk338.u walk338.r.n 11 11) 0 22 = true := by decide +kernel
theorem walk338_clear_1 : walk338.r.part (backAt job.inv walk338.r.g walk338.u walk338.r.n 11 11) 22 22 = true := by decide +kernel
theorem walk338_clear_2 : walk338.r.part (backAt job.inv walk338.r.g walk338.u walk338.r.n 11 11) 44 22 = true := by decide +kernel
theorem walk338_clear_3 : walk338.r.part (backAt job.inv walk338.r.g walk338.u walk338.r.n 11 11) 66 22 = true := by decide +kernel
theorem walk338_clear_01 : walk338.r.part (backAt job.inv walk338.r.g walk338.u walk338.r.n 11 11) 0 44 = true :=
  Span.join walk338_clear_0 walk338_clear_1 rfl rfl
theorem walk338_clear_02 : walk338.r.part (backAt job.inv walk338.r.g walk338.u walk338.r.n 11 11) 0 66 = true :=
  Span.join walk338_clear_01 walk338_clear_2 rfl rfl
theorem walk338_clear : walk338.r.part (backAt job.inv walk338.r.g walk338.u walk338.r.n 11 11) 0 walk338.r.count = true :=
  Span.join walk338_clear_02 walk338_clear_3 rfl rfl
theorem walk339_clear : walk339.r.part (backAt job.inv walk339.r.g walk339.u walk339.r.n 11 11) 0 walk339.r.count = true := by decide +kernel
theorem walk340_clear : walk340.r.part (backAt job.inv walk340.r.g walk340.u walk340.r.n 11 11) 0 walk340.r.count = true := by decide +kernel
theorem walk341_clear_0 : walk341.r.part (backAt job.inv walk341.r.g walk341.u walk341.r.n 11 11) 0 21 = true := by decide +kernel
theorem walk341_clear_1 : walk341.r.part (backAt job.inv walk341.r.g walk341.u walk341.r.n 11 11) 21 21 = true := by decide +kernel
theorem walk341_clear_2 : walk341.r.part (backAt job.inv walk341.r.g walk341.u walk341.r.n 11 11) 42 21 = true := by decide +kernel
theorem walk341_clear_3 : walk341.r.part (backAt job.inv walk341.r.g walk341.u walk341.r.n 11 11) 63 20 = true := by decide +kernel
theorem walk341_clear_01 : walk341.r.part (backAt job.inv walk341.r.g walk341.u walk341.r.n 11 11) 0 42 = true :=
  Span.join walk341_clear_0 walk341_clear_1 rfl rfl
theorem walk341_clear_02 : walk341.r.part (backAt job.inv walk341.r.g walk341.u walk341.r.n 11 11) 0 63 = true :=
  Span.join walk341_clear_01 walk341_clear_2 rfl rfl
theorem walk341_clear : walk341.r.part (backAt job.inv walk341.r.g walk341.u walk341.r.n 11 11) 0 walk341.r.count = true :=
  Span.join walk341_clear_02 walk341_clear_3 rfl rfl
theorem walk342_clear : walk342.r.part (backAt job.inv walk342.r.g walk342.u walk342.r.n 6 6) 0 walk342.r.count = true := by decide +kernel
theorem walk343_clear_0 : walk343.r.part (backAt job.inv walk343.r.g walk343.u walk343.r.n 7 7) 0 21 = true := by decide +kernel
theorem walk343_clear_1 : walk343.r.part (backAt job.inv walk343.r.g walk343.u walk343.r.n 7 7) 21 21 = true := by decide +kernel
theorem walk343_clear_2 : walk343.r.part (backAt job.inv walk343.r.g walk343.u walk343.r.n 7 7) 42 20 = true := by decide +kernel
theorem walk343_clear_01 : walk343.r.part (backAt job.inv walk343.r.g walk343.u walk343.r.n 7 7) 0 42 = true :=
  Span.join walk343_clear_0 walk343_clear_1 rfl rfl
theorem walk343_clear : walk343.r.part (backAt job.inv walk343.r.g walk343.u walk343.r.n 7 7) 0 walk343.r.count = true :=
  Span.join walk343_clear_01 walk343_clear_2 rfl rfl
theorem walk344_clear : walk344.r.part (backAt job.inv walk344.r.g walk344.u walk344.r.n 6 6) 0 walk344.r.count = true := by decide +kernel
theorem walk345_clear : walk345.r.part (backAt job.inv walk345.r.g walk345.u walk345.r.n 6 6) 0 walk345.r.count = true := by decide +kernel
theorem direct0_clear : direct0.r.part (sizeAt direct0.r.n 7 7 direct0.c) 0 direct0.r.count = true := by decide +kernel

end AsIf.Log1mexp
