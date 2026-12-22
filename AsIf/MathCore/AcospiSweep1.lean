import AsIf.MathCore.AcospiRuns

/-! No unlisted input lies near a rounding midpoint of the arccosine over `pi`: cells 0 to 30. -/

namespace AsIf.Acospi
open Arc

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear0 : ((cells.drop (0*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear1 : ((cells.drop (1*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear2 : ((cells.drop (2*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear3 : ((cells.drop (3*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear4 : ((cells.drop (4*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear5 : ((cells.drop (5*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear6 : ((cells.drop (6*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear7 : ((cells.drop (7*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear8 : ((cells.drop (8*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear9 : ((cells.drop (9*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear10 : ((cells.drop (10*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear11 : ((cells.drop (11*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear12 : ((cells.drop (12*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear13 : ((cells.drop (13*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear14 : ((cells.drop (14*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear15 : ((cells.drop (15*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear16 : ((cells.drop (16*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear17 : ((cells.drop (17*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear18 : ((cells.drop (18*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear19 : ((cells.drop (19*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear20 : ((cells.drop (20*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear21 : ((cells.drop (21*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear22 : ((cells.drop (22*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear23 : ((cells.drop (23*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear24 : ((cells.drop (24*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear25 : ((cells.drop (25*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear26 : ((cells.drop (26*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear27 : ((cells.drop (27*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear28 : ((cells.drop (28*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear29 : ((cells.drop (29*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear30 : ((cells.drop (30*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel

end AsIf.Acospi
