import AsIf.MathCore.J0Near

namespace AsIf.J0
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice0_0 : slice 0 (pieces0.take 1) = true := by decide +kernel
theorem shape0 : shapeOk (jLocal 0) (zone 0) = true := by decide +kernel
theorem slice1_0 : slice 1 (pieces1.take 1) = true := by decide +kernel
theorem shape1 : shapeOk (jLocal 0) (zone 1) = true := by decide +kernel
theorem slice2_0 : slice 2 (pieces2.take 1) = true := by decide +kernel
theorem shape2 : shapeOk (jLocal 0) (zone 2) = true := by decide +kernel
theorem slice3_0 : slice 3 (pieces3.take 1) = true := by decide +kernel
theorem shape3 : shapeOk (jLocal 0) (zone 3) = true := by decide +kernel
theorem slice4_0 : slice 4 (pieces4.take 1) = true := by decide +kernel
theorem shape4 : shapeOk (jLocal 0) (zone 4) = true := by decide +kernel
theorem slice5_0 : slice 5 (pieces5.take 1) = true := by decide +kernel
theorem shape5 : shapeOk (jLocal 0) (zone 5) = true := by decide +kernel
theorem slice6_0 : slice 6 (pieces6.take 1) = true := by decide +kernel
theorem shape6 : shapeOk (jLocal 0) (zone 6) = true := by decide +kernel
theorem slice7_0 : slice 7 (pieces7.take 1) = true := by decide +kernel
theorem shape7 : shapeOk (jLocal 0) (zone 7) = true := by decide +kernel
theorem slice8_0 : slice 8 (pieces8.take 1) = true := by decide +kernel
theorem shape8 : shapeOk (jLocal 0) (zone 8) = true := by decide +kernel
theorem slice9_0 : slice 9 (pieces9.take 1) = true := by decide +kernel
theorem shape9 : shapeOk (jLocal 0) (zone 9) = true := by decide +kernel
theorem slice10_0 : slice 10 (pieces10.take 1) = true := by decide +kernel
theorem shape10 : shapeOk (jLocal 0) (zone 10) = true := by decide +kernel
theorem slice11_0 : slice 11 (pieces11.take 2) = true := by decide +kernel
theorem shape11 : shapeOk (jLocal 0) (zone 11) = true := by decide +kernel
theorem slice12_0 : slice 12 (pieces12.take 2) = true := by decide +kernel
theorem slice12_1 : slice 12 ((pieces12.drop 2).take 2) = true := by decide +kernel
theorem shape12 : shapeOk (jLocal 0) (zone 12) = true := by decide +kernel

end AsIf.J0
