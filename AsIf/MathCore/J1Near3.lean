import AsIf.MathCore.J1Near

namespace AsIf.J1
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice23_0 : slice 23 (pieces23.take 20) = true := by decide +kernel
theorem slice23_1 : slice 23 ((pieces23.drop 20).take 2) = true := by decide +kernel
theorem slice23_2 : slice 23 ((pieces23.drop 22).take 2) = true := by decide +kernel
theorem slice23_3 : slice 23 ((pieces23.drop 24).take 2) = true := by decide +kernel
theorem shape23 : shapeOk (jLocal 1) (zone 23) = true := by decide +kernel

end AsIf.J1
