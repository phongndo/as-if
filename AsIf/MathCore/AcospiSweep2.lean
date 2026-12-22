import AsIf.MathCore.AcospiRuns

/-! No unlisted input lies near a rounding midpoint of the arccosine over `pi`: cells 31 to 61. -/

namespace AsIf.Acospi
open Arc

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear31 : ((cells.drop (31*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear32 : ((cells.drop (32*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear33 : ((cells.drop (33*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear34 : ((cells.drop (34*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear35 : ((cells.drop (35*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear36 : ((cells.drop (36*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear37 : ((cells.drop (37*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear38 : ((cells.drop (38*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear39 : ((cells.drop (39*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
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
theorem clear60 : ((cells.drop (60*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear61 : ((cells.drop (61*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel

end AsIf.Acospi
