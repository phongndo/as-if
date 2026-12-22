import AsIf.MathCore.Log10Points

/-! The inputs of `log10f` closest to 1. Their logarithm is below `2^-16`, and the kernel evaluates each. -/

namespace AsIf.Log10

set_option maxRecDepth 100000
set_option Elab.async false

theorem above0 : ((List.range 150).all fun n => inputOk (n+1) 0) = true := by decide +kernel
theorem above1 : ((List.range 150).all fun n => inputOk (n+151) 0) = true := by decide +kernel
theorem below0 : ((List.range 150).all fun n => inputOk (2^23-1-n) (-1)) = true := by decide +kernel
theorem below1 : ((List.range 150).all fun n => inputOk (2^23-151-n) (-1)) = true := by decide +kernel
theorem below2 : ((List.range 150).all fun n => inputOk (2^23-301-n) (-1)) = true := by decide +kernel
theorem below3 : ((List.range 150).all fun n => inputOk (2^23-451-n) (-1)) = true := by decide +kernel

theorem above {m : Nat} (m0 : 0 < m) (m1 : m ≤ 300) : inputOk m 0 = true := by
  by_cases h : m ≤ 150
  · have := List.all_eq_true.mp above0 (m-1) (List.mem_range.mpr (by omega))
    rwa [show m-1+1 = m by omega] at this
  · have := List.all_eq_true.mp above1 (m-151) (List.mem_range.mpr (by omega))
    rwa [show m-151+151 = m by omega] at this

theorem below {m : Nat} (m0 : 2^23-600 ≤ m) (m1 : m < 2^23) : inputOk m (-1) = true := by
  by_cases h0 : 2^23-150 ≤ m
  · have := List.all_eq_true.mp below0 (2^23-1-m) (List.mem_range.mpr (by omega))
    rwa [show 2^23-1-(2^23-1-m) = m by omega] at this
  by_cases h1 : 2^23-300 ≤ m
  · have := List.all_eq_true.mp below1 (2^23-151-m) (List.mem_range.mpr (by omega))
    rwa [show 2^23-151-(2^23-151-m) = m by omega] at this
  by_cases h2 : 2^23-450 ≤ m
  · have := List.all_eq_true.mp below2 (2^23-301-m) (List.mem_range.mpr (by omega))
    rwa [show 2^23-301-(2^23-301-m) = m by omega] at this
  · have := List.all_eq_true.mp below3 (2^23-451-m) (List.mem_range.mpr (by omega))
    rwa [show 2^23-451-(2^23-451-m) = m by omega] at this

end AsIf.Log10
