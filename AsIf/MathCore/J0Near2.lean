import AsIf.MathCore.J0Near

namespace AsIf.J0
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice13_0 : slice 13 (pieces13.take 2) = true := by decide +kernel
theorem slice13_1 : slice 13 ((pieces13.drop 2).take 2) = true := by decide +kernel
theorem slice13_2 : slice 13 ((pieces13.drop 4).take 1) = true := by decide +kernel
theorem slice13_3 : slice 13 ((pieces13.drop 5).take 2) = true := by decide +kernel
theorem shape13 : shapeOk (jLocal 0) (zone 13) = true := by decide +kernel
theorem slice14_0 : slice 14 (pieces14.take 1) = true := by decide +kernel
theorem shape14 : shapeOk (jLocal 0) (zone 14) = true := by decide +kernel
theorem slice15_0 : slice 15 (pieces15.take 2) = true := by decide +kernel
theorem slice15_1 : slice 15 ((pieces15.drop 2).take 20) = true := by decide +kernel
theorem shape15 : shapeOk (jLocal 0) (zone 15) = true := by decide +kernel

end AsIf.J0
