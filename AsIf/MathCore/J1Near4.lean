import AsIf.MathCore.J1Near

namespace AsIf.J1
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice7_0 : slice 7 (pieces7.take 3) = true := by decide +kernel
theorem shape7 : shapeOk (jLocal 1) (zone 7) = true := by decide +kernel
theorem slice8_0 : slice 8 (pieces8.take 3) = true := by decide +kernel
theorem shape8 : shapeOk (jLocal 1) (zone 8) = true := by decide +kernel
theorem slice9_0 : slice 9 (pieces9.take 3) = true := by decide +kernel
theorem shape9 : shapeOk (jLocal 1) (zone 9) = true := by decide +kernel
theorem slice10_0 : slice 10 (pieces10.take 3) = true := by decide +kernel
theorem shape10 : shapeOk (jLocal 1) (zone 10) = true := by decide +kernel
theorem slice11_0 : slice 11 (pieces11.take 3) = true := by decide +kernel
theorem shape11 : shapeOk (jLocal 1) (zone 11) = true := by decide +kernel
theorem slice12_0 : slice 12 (pieces12.take 3) = true := by decide +kernel
theorem slice12_1 : slice 12 ((pieces12.drop 3).take 2) = true := by decide +kernel
theorem shape12 : shapeOk (jLocal 1) (zone 12) = true := by decide +kernel
theorem slice13_0 : slice 13 (pieces13.take 2) = true := by decide +kernel
theorem slice13_1 : slice 13 ((pieces13.drop 2).take 1) = true := by decide +kernel
theorem slice13_2 : slice 13 ((pieces13.drop 3).take 1) = true := by decide +kernel
theorem slice13_3 : slice 13 ((pieces13.drop 4).take 1) = true := by decide +kernel
theorem slice13_4 : slice 13 ((pieces13.drop 5).take 1) = true := by decide +kernel
theorem shape13 : shapeOk (jLocal 1) (zone 13) = true := by decide +kernel
theorem slice14_0 : slice 14 (pieces14.take 1) = true := by decide +kernel
theorem shape14 : shapeOk (jLocal 1) (zone 14) = true := by decide +kernel
theorem slice15_0 : slice 15 (pieces15.take 1) = true := by decide +kernel
theorem shape15 : shapeOk (jLocal 1) (zone 15) = true := by decide +kernel
theorem slice16_0 : slice 16 (pieces16.take 1) = true := by decide +kernel
theorem shape16 : shapeOk (jLocal 1) (zone 16) = true := by decide +kernel
theorem slice17_0 : slice 17 (pieces17.take 2) = true := by decide +kernel
theorem slice17_1 : slice 17 ((pieces17.drop 2).take 2) = true := by decide +kernel
theorem slice17_2 : slice 17 ((pieces17.drop 4).take 1) = true := by decide +kernel
theorem slice17_3 : slice 17 ((pieces17.drop 5).take 1) = true := by decide +kernel
theorem slice17_4 : slice 17 ((pieces17.drop 6).take 1) = true := by decide +kernel
theorem slice17_5 : slice 17 ((pieces17.drop 7).take 2) = true := by decide +kernel
theorem slice17_6 : slice 17 ((pieces17.drop 9).take 3) = true := by decide +kernel
theorem slice17_7 : slice 17 ((pieces17.drop 12).take 3) = true := by decide +kernel

end AsIf.J1
