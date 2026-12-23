import AsIf.MathCore.I1Runs

namespace AsIf.I1
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_slice20_2 : cellSlice 20 (((cellPieces 20).drop 15).take 1) = true := by decide +kernel
theorem cell_slice21_0 : cellSlice 21 ((cellPieces 21).take 10) = true := by decide +kernel
theorem cell_slice21_1 : cellSlice 21 (((cellPieces 21).drop 10).take 11) = true := by decide +kernel
theorem cell_slice21_2 : cellSlice 21 (((cellPieces 21).drop 21).take 1) = true := by decide +kernel
theorem cell_slice22_0 : cellSlice 22 ((cellPieces 22).take 6) = true := by decide +kernel
theorem cell_slice22_1 : cellSlice 22 (((cellPieces 22).drop 6).take 9) = true := by decide +kernel
theorem cell_slice22_2 : cellSlice 22 (((cellPieces 22).drop 15).take 1) = true := by decide +kernel
theorem cell_slice23_0 : cellSlice 23 ((cellPieces 23).take 12) = true := by decide +kernel
theorem cell_slice23_1 : cellSlice 23 (((cellPieces 23).drop 12).take 11) = true := by decide +kernel
theorem cell_slice23_2 : cellSlice 23 (((cellPieces 23).drop 23).take 1) = true := by decide +kernel
theorem cell_slice24_0 : cellSlice 24 ((cellPieces 24).take 11) = true := by decide +kernel
theorem cell_slice24_1 : cellSlice 24 (((cellPieces 24).drop 11).take 9) = true := by decide +kernel
theorem cell_slice24_2 : cellSlice 24 (((cellPieces 24).drop 20).take 1) = true := by decide +kernel
theorem cell_slice25_0 : cellSlice 25 ((cellPieces 25).take 8) = true := by decide +kernel
theorem cell_slice25_1 : cellSlice 25 (((cellPieces 25).drop 8).take 6) = true := by decide +kernel
theorem cell_slice25_2 : cellSlice 25 (((cellPieces 25).drop 14).take 2) = true := by decide +kernel
theorem cell_slice26_0 : cellSlice 26 ((cellPieces 26).take 9) = true := by decide +kernel
theorem cell_slice26_1 : cellSlice 26 (((cellPieces 26).drop 9).take 10) = true := by decide +kernel
theorem cell_slice26_2 : cellSlice 26 (((cellPieces 26).drop 19).take 1) = true := by decide +kernel
theorem cell_slice27_0 : cellSlice 27 ((cellPieces 27).take 7) = true := by decide +kernel
theorem cell_slice27_1 : cellSlice 27 (((cellPieces 27).drop 7).take 8) = true := by decide +kernel
theorem cell_slice27_2 : cellSlice 27 (((cellPieces 27).drop 15).take 1) = true := by decide +kernel
theorem cell_slice28_0 : cellSlice 28 ((cellPieces 28).take 9) = true := by decide +kernel
theorem cell_slice28_1 : cellSlice 28 (((cellPieces 28).drop 9).take 10) = true := by decide +kernel
theorem cell_slice28_2 : cellSlice 28 (((cellPieces 28).drop 19).take 2) = true := by decide +kernel
theorem cell_slice29_0 : cellSlice 29 ((cellPieces 29).take 11) = true := by decide +kernel
theorem cell_slice29_1 : cellSlice 29 (((cellPieces 29).drop 11).take 11) = true := by decide +kernel
theorem cell_slice29_2 : cellSlice 29 (((cellPieces 29).drop 22).take 2) = true := by decide +kernel
theorem cell_slice30_0 : cellSlice 30 ((cellPieces 30).take 11) = true := by decide +kernel
theorem cell_slice30_1 : cellSlice 30 (((cellPieces 30).drop 11).take 12) = true := by decide +kernel
theorem cell_slice30_2 : cellSlice 30 (((cellPieces 30).drop 23).take 1) = true := by decide +kernel
theorem cell_slice31_0 : cellSlice 31 ((cellPieces 31).take 10) = true := by decide +kernel
theorem cell_slice31_1 : cellSlice 31 (((cellPieces 31).drop 10).take 10) = true := by decide +kernel
theorem cell_slice31_2 : cellSlice 31 (((cellPieces 31).drop 20).take 1) = true := by decide +kernel
theorem cell_slice32_0 : cellSlice 32 ((cellPieces 32).take 15) = true := by decide +kernel
theorem cell_slice32_1 : cellSlice 32 (((cellPieces 32).drop 15).take 1) = true := by decide +kernel
theorem cell_slice33_0 : cellSlice 33 ((cellPieces 33).take 11) = true := by decide +kernel
theorem cell_slice33_1 : cellSlice 33 (((cellPieces 33).drop 11).take 1) = true := by decide +kernel
theorem cell_slice34_0 : cellSlice 34 ((cellPieces 34).take 11) = true := by decide +kernel
theorem cell_slice34_1 : cellSlice 34 (((cellPieces 34).drop 11).take 1) = true := by decide +kernel
theorem cell_slice35_0 : cellSlice 35 ((cellPieces 35).take 11) = true := by decide +kernel
theorem cell_slice35_1 : cellSlice 35 (((cellPieces 35).drop 11).take 2) = true := by decide +kernel
theorem cell_slice36_0 : cellSlice 36 ((cellPieces 36).take 11) = true := by decide +kernel
theorem cell_slice36_1 : cellSlice 36 (((cellPieces 36).drop 11).take 1) = true := by decide +kernel
theorem cell_slice37_0 : cellSlice 37 ((cellPieces 37).take 11) = true := by decide +kernel
theorem cell_slice37_1 : cellSlice 37 (((cellPieces 37).drop 11).take 1) = true := by decide +kernel
theorem cell_slice38_0 : cellSlice 38 ((cellPieces 38).take 11) = true := by decide +kernel
theorem cell_slice38_1 : cellSlice 38 (((cellPieces 38).drop 11).take 1) = true := by decide +kernel
theorem cell_slice39_0 : cellSlice 39 ((cellPieces 39).take 15) = true := by decide +kernel
theorem cell_slice39_1 : cellSlice 39 (((cellPieces 39).drop 15).take 1) = true := by decide +kernel

end AsIf.I1
