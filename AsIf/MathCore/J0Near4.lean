import AsIf.MathCore.J0Near

namespace AsIf.J0
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice16_0 : slice 16 (pieces16.take 20) = true := by decide +kernel
theorem slice16_1 : slice 16 ((pieces16.drop 20).take 2) = true := by decide +kernel
theorem slice16_2 : slice 16 ((pieces16.drop 22).take 2) = true := by decide +kernel
theorem slice16_3 : slice 16 ((pieces16.drop 24).take 2) = true := by decide +kernel
theorem slice16_4 : slice 16 ((pieces16.drop 26).take 2) = true := by decide +kernel
theorem slice16_5 : slice 16 ((pieces16.drop 28).take 2) = true := by decide +kernel
theorem slice16_6 : slice 16 ((pieces16.drop 30).take 1) = true := by decide +kernel
theorem shape16 : shapeOk (jLocal 0) (zone 16) = true := by decide +kernel

end AsIf.J0
