import AsIf.MathCore.J1Near

namespace AsIf.J1
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice0_0 : slice 0 (pieces0.take 3) = true := by decide +kernel
theorem shape0 : shapeOk (jLocal 1) (zone 0) = true := by decide +kernel
theorem slice1_0 : slice 1 (pieces1.take 3) = true := by decide +kernel
theorem shape1 : shapeOk (jLocal 1) (zone 1) = true := by decide +kernel
theorem slice2_0 : slice 2 (pieces2.take 3) = true := by decide +kernel
theorem shape2 : shapeOk (jLocal 1) (zone 2) = true := by decide +kernel
theorem slice3_0 : slice 3 (pieces3.take 3) = true := by decide +kernel
theorem shape3 : shapeOk (jLocal 1) (zone 3) = true := by decide +kernel
theorem slice4_0 : slice 4 (pieces4.take 3) = true := by decide +kernel
theorem shape4 : shapeOk (jLocal 1) (zone 4) = true := by decide +kernel
theorem slice5_0 : slice 5 (pieces5.take 3) = true := by decide +kernel
theorem shape5 : shapeOk (jLocal 1) (zone 5) = true := by decide +kernel
theorem slice6_0 : slice 6 (pieces6.take 3) = true := by decide +kernel
theorem shape6 : shapeOk (jLocal 1) (zone 6) = true := by decide +kernel

end AsIf.J1
