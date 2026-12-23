import AsIf.MathCore.TrigammaPoints1

/-!
The listed inputs of `trigammaf` above `-2^-25`, negative. There the result is `1/s^2` times a power of two, so one
list of significands serves all exponents.
-/

namespace AsIf.Trigamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

theorem low_left1 : ((List.range' 0 13).all fun b => (low true b).points tinyF) = true := by decide +kernel
theorem low_left2 : ((List.range' 13 13).all fun b => (low true b).points tinyF) = true := by decide +kernel
theorem low_left3 : ((List.range' 26 13).all fun b => (low true b).points tinyF) = true := by decide +kernel

theorem low_left {b : Nat} (h : b < 39) : (low true b).points tinyF = true := by
  by_cases c1 : b < 13
  · exact List.all_eq_true.mp low_left1 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases c2 : b < 26
  · exact List.all_eq_true.mp low_left2 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp low_left3 b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

end AsIf.Trigamma
