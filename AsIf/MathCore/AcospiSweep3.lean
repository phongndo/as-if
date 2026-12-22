import AsIf.MathCore.AcospiRuns

/-! No unlisted input lies near a rounding midpoint of the arccosine over `pi`: cells 62 to 91. -/

namespace AsIf.Acospi
open Arc

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear62 : ((cells.drop (62*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear63 : ((cells.drop (63*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear64 : ((cells.drop (64*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear65 : ((cells.drop (65*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear66 : ((cells.drop (66*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear67 : ((cells.drop (67*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear68 : ((cells.drop (68*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear69 : ((cells.drop (69*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear70 : ((cells.drop (70*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear71 : ((cells.drop (71*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear72 : ((cells.drop (72*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear73 : ((cells.drop (73*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear74 : ((cells.drop (74*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear75 : ((cells.drop (75*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear76 : ((cells.drop (76*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear77 : ((cells.drop (77*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear78 : ((cells.drop (78*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear79 : ((cells.drop (79*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear80 : ((cells.drop (80*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear81 : ((cells.drop (81*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear82 : ((cells.drop (82*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear83 : ((cells.drop (83*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear84 : ((cells.drop (84*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear85 : ((cells.drop (85*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear86 : ((cells.drop (86*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear87 : ((cells.drop (87*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear88 : ((cells.drop (88*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear89 : ((cells.drop (89*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear90 : ((cells.drop (90*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel
theorem clear91 : ((cells.drop (91*1)).take 1).all (·.clear taylorPi) = true := by decide +kernel

end AsIf.Acospi
