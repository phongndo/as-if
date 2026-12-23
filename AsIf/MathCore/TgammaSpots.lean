import AsIf.MathCore.TgammaRuns

/-! Inputs of `tgammaf` that the sweeps do not cover. Written by `.local/verify/tgam/gen.py`. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Tgamma

/-- The inputs of the table. -/
def hardSpots : List Spot := [⟨0, false, 0, 45, 10154519⟩, ⟨0, false, 0, 41, 11040902⟩, ⟨0, false, 0, 39, 9658275⟩, ⟨0, false, 0, 29, 15481365⟩, ⟨1, false, 4, 21, 1109354⟩, ⟨1, false, 16, 19, 467332⟩, ⟨1, false, 25, 19, 379437⟩, ⟨0, true, 0, 48, 15221918⟩, ⟨0, true, 0, 45, 13549883⟩, ⟨0, true, 0, 42, 8858214⟩, ⟨0, true, 0, 33, 11728201⟩, ⟨0, true, 0, 32, 9785442⟩, ⟨0, false, 1, 24, 4870093⟩, ⟨0, false, 1, 24, 4360998⟩, ⟨0, false, 1, 24, 4257916⟩, ⟨0, true, 1, 23, 2128293⟩, ⟨0, false, 2, 23, 2140503⟩, ⟨0, false, 2, 23, 2124442⟩, ⟨0, true, 2, 22, 1062834⟩, ⟨0, true, 2, 22, 1206118⟩, ⟨0, true, 3, 22, 1187304⟩, ⟨0, true, 6, 21, 525202⟩, ⟨0, true, 6, 21, 527960⟩, ⟨0, false, 7, 21, 529217⟩, ⟨0, true, 7, 21, 547144⟩, ⟨0, true, 7, 21, 560879⟩, ⟨0, false, 8, 21, 820311⟩, ⟨0, false, 10, 20, 274371⟩, ⟨0, false, 12, 20, 263916⟩, ⟨0, true, 24, 19, 142900⟩, ⟨0, false, 26, 19, 131358⟩, ⟨0, false, 30, 19, 143626⟩]

theorem hard_words : hardInputs = hardSpots.map Spot.word := by decide +kernel

theorem hard_points : hardSpots.all pointOk = true := by decide +kernel

/-- `x = -k - 1/2`. -/
theorem half_points : ∀ k < 42, pointOk ⟨0, true, k, 1, 1⟩ = true := by decide +kernel

/-- The successors of `-2^k`, where `1 - x` is rounded to an integer. -/
theorem corner_points : ∀ k < 6, pointOk ⟨0, false, 2^k, 24-k, 1⟩ = true := by decide +kernel

end AsIf.Tgamma
