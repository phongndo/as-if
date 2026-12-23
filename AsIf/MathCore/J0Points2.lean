import AsIf.MathCore.J0Near

namespace AsIf.J0
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem points23_0 : points 23 (pieces23.take 5) = true := by decide +kernel
theorem points23_1 : points 23 ((pieces23.drop 5).take 1) = true := by decide +kernel

theorem ties_ok : ∀ l ∈ tiesJ0, tieOk 0 l = true := by decide +kernel
theorem ties_low : lowOk (jLocal 0) tiesJ0 := by unfold lowOk; decide +kernel

end AsIf.J0
