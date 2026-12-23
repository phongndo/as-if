import AsIf.MathCore.J1Near

namespace AsIf.J1
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice17_8 : slice 17 ((pieces17.drop 15).take 18) = true := by decide +kernel
theorem shape17 : shapeOk (jLocal 1) (zone 17) = true := by decide +kernel
theorem slice18_0 : slice 18 (pieces18.take 21) = true := by decide +kernel
theorem shape18 : shapeOk (jLocal 1) (zone 18) = true := by decide +kernel
theorem slice19_0 : slice 19 (pieces19.take 2) = true := by decide +kernel
theorem slice19_1 : slice 19 ((pieces19.drop 2).take 2) = true := by decide +kernel
theorem slice19_2 : slice 19 ((pieces19.drop 4).take 2) = true := by decide +kernel
theorem slice19_3 : slice 19 ((pieces19.drop 6).take 1) = true := by decide +kernel
theorem slice19_4 : slice 19 ((pieces19.drop 7).take 1) = true := by decide +kernel
theorem slice19_5 : slice 19 ((pieces19.drop 8).take 1) = true := by decide +kernel
theorem shape19 : shapeOk (jLocal 1) (zone 19) = true := by decide +kernel
theorem slice20_0 : slice 20 (pieces20.take 1) = true := by decide +kernel
theorem shape20 : shapeOk (jLocal 1) (zone 20) = true := by decide +kernel
theorem slice21_0 : slice 21 (pieces21.take 1) = true := by decide +kernel
theorem shape21 : shapeOk (jLocal 1) (zone 21) = true := by decide +kernel
theorem slice22_0 : slice 22 (pieces22.take 1) = true := by decide +kernel
theorem slice22_1 : slice 22 ((pieces22.drop 1).take 1) = true := by decide +kernel
theorem slice22_2 : slice 22 ((pieces22.drop 2).take 1) = true := by decide +kernel
theorem slice22_3 : slice 22 ((pieces22.drop 3).take 2) = true := by decide +kernel
theorem slice22_4 : slice 22 ((pieces22.drop 5).take 2) = true := by decide +kernel
theorem slice22_5 : slice 22 ((pieces22.drop 7).take 3) = true := by decide +kernel
theorem slice22_6 : slice 22 ((pieces22.drop 10).take 20) = true := by decide +kernel
theorem shape22 : shapeOk (jLocal 1) (zone 22) = true := by decide +kernel

end AsIf.J1
