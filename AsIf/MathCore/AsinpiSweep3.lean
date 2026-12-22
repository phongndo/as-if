import AsIf.MathCore.AsinpiRuns

/-! No unlisted input lies near a rounding midpoint of the arcsine over `pi`: cells 40 to 59. -/

namespace AsIf.Asinpi
open Arc Acospi

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear40 : ((cells.drop (40*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear41 : ((cells.drop (41*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear42 : ((cells.drop (42*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear43 : ((cells.drop (43*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear44 : ((cells.drop (44*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear45 : ((cells.drop (45*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear46 : ((cells.drop (46*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear47 : ((cells.drop (47*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear48 : ((cells.drop (48*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear49 : ((cells.drop (49*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear50 : ((cells.drop (50*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear51 : ((cells.drop (51*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear52 : ((cells.drop (52*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear53 : ((cells.drop (53*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear54 : ((cells.drop (54*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear55 : ((cells.drop (55*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear56 : ((cells.drop (56*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear57 : ((cells.drop (57*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear58 : ((cells.drop (58*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear59 : ((cells.drop (59*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel

end AsIf.Asinpi
