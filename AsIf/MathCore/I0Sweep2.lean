import AsIf.MathCore.I0Runs

namespace AsIf.I0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem near_slice130_5 : nearSlice 130 (((nearPieces 130).drop 11).take 1) = true := by decide +kernel
theorem cell_slice8_0 : cellSlice 8 ((cellPieces 8).take 10) = true := by decide +kernel
theorem cell_slice8_1 : cellSlice 8 (((cellPieces 8).drop 10).take 10) = true := by decide +kernel
theorem cell_slice8_2 : cellSlice 8 (((cellPieces 8).drop 20).take 1) = true := by decide +kernel
theorem cell_slice9_0 : cellSlice 9 ((cellPieces 9).take 11) = true := by decide +kernel
theorem cell_slice9_1 : cellSlice 9 (((cellPieces 9).drop 11).take 11) = true := by decide +kernel
theorem cell_slice9_2 : cellSlice 9 (((cellPieces 9).drop 22).take 2) = true := by decide +kernel
theorem cell_slice10_0 : cellSlice 10 ((cellPieces 10).take 10) = true := by decide +kernel
theorem cell_slice10_1 : cellSlice 10 (((cellPieces 10).drop 10).take 12) = true := by decide +kernel
theorem cell_slice10_2 : cellSlice 10 (((cellPieces 10).drop 22).take 2) = true := by decide +kernel
theorem cell_slice11_0 : cellSlice 11 ((cellPieces 11).take 9) = true := by decide +kernel
theorem cell_slice11_1 : cellSlice 11 (((cellPieces 11).drop 9).take 9) = true := by decide +kernel
theorem cell_slice11_2 : cellSlice 11 (((cellPieces 11).drop 18).take 2) = true := by decide +kernel
theorem cell_slice12_0 : cellSlice 12 ((cellPieces 12).take 6) = true := by decide +kernel
theorem cell_slice12_1 : cellSlice 12 (((cellPieces 12).drop 6).take 8) = true := by decide +kernel
theorem cell_slice12_2 : cellSlice 12 (((cellPieces 12).drop 14).take 2) = true := by decide +kernel
theorem cell_slice13_0 : cellSlice 13 ((cellPieces 13).take 12) = true := by decide +kernel
theorem cell_slice13_1 : cellSlice 13 (((cellPieces 13).drop 12).take 10) = true := by decide +kernel
theorem cell_slice13_2 : cellSlice 13 (((cellPieces 13).drop 22).take 2) = true := by decide +kernel
theorem cell_slice14_0 : cellSlice 14 ((cellPieces 14).take 11) = true := by decide +kernel
theorem cell_slice14_1 : cellSlice 14 (((cellPieces 14).drop 11).take 9) = true := by decide +kernel
theorem cell_slice14_2 : cellSlice 14 (((cellPieces 14).drop 20).take 1) = true := by decide +kernel
theorem cell_slice15_0 : cellSlice 15 ((cellPieces 15).take 8) = true := by decide +kernel
theorem cell_slice15_1 : cellSlice 15 (((cellPieces 15).drop 8).take 7) = true := by decide +kernel
theorem cell_slice15_2 : cellSlice 15 (((cellPieces 15).drop 15).take 1) = true := by decide +kernel
theorem cell_slice16_0 : cellSlice 16 ((cellPieces 16).take 11) = true := by decide +kernel
theorem cell_slice16_1 : cellSlice 16 (((cellPieces 16).drop 11).take 10) = true := by decide +kernel
theorem cell_slice16_2 : cellSlice 16 (((cellPieces 16).drop 21).take 1) = true := by decide +kernel
theorem cell_slice17_0 : cellSlice 17 ((cellPieces 17).take 6) = true := by decide +kernel
theorem cell_slice17_1 : cellSlice 17 (((cellPieces 17).drop 6).take 9) = true := by decide +kernel
theorem cell_slice17_2 : cellSlice 17 (((cellPieces 17).drop 15).take 1) = true := by decide +kernel
theorem cell_slice18_0 : cellSlice 18 ((cellPieces 18).take 8) = true := by decide +kernel
theorem cell_slice18_1 : cellSlice 18 (((cellPieces 18).drop 8).take 11) = true := by decide +kernel
theorem cell_slice18_2 : cellSlice 18 (((cellPieces 18).drop 19).take 1) = true := by decide +kernel
theorem cell_slice19_0 : cellSlice 19 ((cellPieces 19).take 11) = true := by decide +kernel
theorem cell_slice19_1 : cellSlice 19 (((cellPieces 19).drop 11).take 9) = true := by decide +kernel
theorem cell_slice19_2 : cellSlice 19 (((cellPieces 19).drop 20).take 1) = true := by decide +kernel
theorem cell_slice20_0 : cellSlice 20 ((cellPieces 20).take 9) = true := by decide +kernel
theorem cell_slice20_1 : cellSlice 20 (((cellPieces 20).drop 9).take 6) = true := by decide +kernel
theorem cell_slice20_2 : cellSlice 20 (((cellPieces 20).drop 15).take 1) = true := by decide +kernel
theorem cell_slice21_0 : cellSlice 21 ((cellPieces 21).take 9) = true := by decide +kernel
theorem cell_slice21_1 : cellSlice 21 (((cellPieces 21).drop 9).take 10) = true := by decide +kernel
theorem cell_slice21_2 : cellSlice 21 (((cellPieces 21).drop 19).take 1) = true := by decide +kernel
theorem cell_slice22_0 : cellSlice 22 ((cellPieces 22).take 6) = true := by decide +kernel
theorem cell_slice22_1 : cellSlice 22 (((cellPieces 22).drop 6).take 8) = true := by decide +kernel
theorem cell_slice22_2 : cellSlice 22 (((cellPieces 22).drop 14).take 2) = true := by decide +kernel
theorem cell_slice23_0 : cellSlice 23 ((cellPieces 23).take 8) = true := by decide +kernel
theorem cell_slice23_1 : cellSlice 23 (((cellPieces 23).drop 8).take 10) = true := by decide +kernel
theorem cell_slice23_2 : cellSlice 23 (((cellPieces 23).drop 18).take 3) = true := by decide +kernel

end AsIf.I0
