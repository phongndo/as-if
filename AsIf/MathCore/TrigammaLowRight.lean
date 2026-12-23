import AsIf.MathCore.TrigammaPoints1

/-!
The listed inputs of `trigammaf` below `2^-25`, positive. There the result is `1/s^2` times a power of two, so one
list of significands serves all exponents.
-/

namespace AsIf.Trigamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

theorem low_right1 : ((List.range' 0 13).all fun b => (low false b).points tinyF) = true := by decide +kernel
theorem low_right2 : ((List.range' 13 13).all fun b => (low false b).points tinyF) = true := by decide +kernel
theorem low_right3 : ((List.range' 26 13).all fun b => (low false b).points tinyF) = true := by decide +kernel

theorem low_right {b : Nat} (h : b < 39) : (low false b).points tinyF = true := by
  by_cases c1 : b < 13
  · exact List.all_eq_true.mp low_right1 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases c2 : b < 26
  · exact List.all_eq_true.mp low_right2 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp low_right3 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end AsIf.Trigamma
