import AsIf.MathCore.J0Near

namespace AsIf.J0
open BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem slice17_0 : slice 17 (pieces17.take 1) = true := by decide +kernel
theorem shape17 : shapeOk (jLocal 0) (zone 17) = true := by decide +kernel
theorem slice18_0 : slice 18 (pieces18.take 1) = true := by decide +kernel
theorem shape18 : shapeOk (jLocal 0) (zone 18) = true := by decide +kernel
theorem slice19_0 : slice 19 (pieces19.take 1) = true := by decide +kernel
theorem shape19 : shapeOk (jLocal 0) (zone 19) = true := by decide +kernel
theorem slice20_0 : slice 20 (pieces20.take 2) = true := by decide +kernel
theorem slice20_1 : slice 20 ((pieces20.drop 2).take 2) = true := by decide +kernel
theorem slice20_2 : slice 20 ((pieces20.drop 4).take 4) = true := by decide +kernel
theorem slice20_3 : slice 20 ((pieces20.drop 8).take 4) = true := by decide +kernel
theorem slice20_4 : slice 20 ((pieces20.drop 12).take 17) = true := by decide +kernel
theorem shape20 : shapeOk (jLocal 0) (zone 20) = true := by decide +kernel
theorem slice21_0 : slice 21 (pieces21.take 20) = true := by decide +kernel
theorem slice21_1 : slice 21 ((pieces21.drop 20).take 2) = true := by decide +kernel
theorem slice21_2 : slice 21 ((pieces21.drop 22).take 2) = true := by decide +kernel
theorem slice21_3 : slice 21 ((pieces21.drop 24).take 2) = true := by decide +kernel
theorem slice21_4 : slice 21 ((pieces21.drop 26).take 2) = true := by decide +kernel
theorem slice21_5 : slice 21 ((pieces21.drop 28).take 2) = true := by decide +kernel
theorem shape21 : shapeOk (jLocal 0) (zone 21) = true := by decide +kernel
theorem slice22_0 : slice 22 (pieces22.take 1) = true := by decide +kernel
theorem shape22 : shapeOk (jLocal 0) (zone 22) = true := by decide +kernel
theorem slice23_0 : slice 23 (pieces23.take 2) = true := by decide +kernel
theorem slice23_1 : slice 23 ((pieces23.drop 2).take 2) = true := by decide +kernel
theorem slice23_2 : slice 23 ((pieces23.drop 4).take 1) = true := by decide +kernel
theorem slice23_3 : slice 23 ((pieces23.drop 5).take 1) = true := by decide +kernel
theorem shape23 : shapeOk (jLocal 0) (zone 23) = true := by decide +kernel

end AsIf.J0
