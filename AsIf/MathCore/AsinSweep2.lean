import AsIf.MathCore.AsinRuns

/-! No unlisted input lies near a rounding midpoint of the arcsine: cells 22 to 42. -/

namespace AsIf.Asin
open Arc

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear22 : ((cells.drop (22*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear23 : ((cells.drop (23*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear24 : ((cells.drop (24*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear25 : ((cells.drop (25*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear26 : ((cells.drop (26*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear27 : ((cells.drop (27*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear28 : ((cells.drop (28*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear29 : ((cells.drop (29*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear30 : ((cells.drop (30*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear31 : ((cells.drop (31*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear32 : ((cells.drop (32*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear33 : ((cells.drop (33*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear34 : ((cells.drop (34*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear35 : ((cells.drop (35*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear36 : ((cells.drop (36*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear37 : ((cells.drop (37*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear38 : ((cells.drop (38*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear39 : ((cells.drop (39*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear40 : ((cells.drop (40*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear41 : ((cells.drop (41*1)).take 1).all (·.clear taylor) = true := by decide +kernel
theorem clear42 : ((cells.drop (42*1)).take 1).all (·.clear taylor) = true := by decide +kernel

end AsIf.Asin
