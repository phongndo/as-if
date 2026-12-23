import AsIf.MathCore.ErfcInvTable

namespace AsIf.ErfcInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_clear32 : (lanes 249 9 14 fun ok => tail32.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear33 : (lanes 249 9 14 fun ok => tail33.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear34 : (lanes 249 9 14 fun ok => tail34.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear35 : (lanes 249 9 14 fun ok => tail35.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear36 : (lanes 249 9 14 fun ok => tail36.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear37 : (lanes 249 9 14 fun ok => tail37.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear38 : (lanes 249 9 14 fun ok => tail38.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear39 : (lanes 249 9 14 fun ok => tail39.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear40 : (lanes 304 11 14 fun ok => tail40.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear41 : (lanes 304 11 14 fun ok => tail41.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear42 : (lanes 304 11 14 fun ok => tail42.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear43 : (lanes 304 11 14 fun ok => tail43.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear44 : (lanes 304 11 14 fun ok => tail44.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear45 : (lanes 318 11 14 fun ok => tail45.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear46 : (lanes 318 11 14 fun ok => tail46.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear47 : (lanes 329 11 14 fun ok => tail47.all (Strip.clear ok side)) = true := by decide +kernel

end AsIf.ErfcInv
