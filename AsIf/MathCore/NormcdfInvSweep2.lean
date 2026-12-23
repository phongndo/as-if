import AsIf.MathCore.NormcdfInvTable

namespace AsIf.NormcdfInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_clear16 : (lanes 206 7 15 fun ok => tail16.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear17 : (lanes 236 8 15 fun ok => tail17.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear18 : (lanes 236 8 15 fun ok => tail18.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear19 : (lanes 236 8 15 fun ok => tail19.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear20 : (lanes 236 8 15 fun ok => tail20.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear21 : (lanes 238 8 15 fun ok => tail21.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear22 : (lanes 266 9 15 fun ok => tail22.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear23 : (lanes 266 9 15 fun ok => tail23.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear24 : (lanes 265 9 15 fun ok => tail24.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear25 : (lanes 265 9 15 fun ok => tail25.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear26 : (lanes 265 9 15 fun ok => tail26.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear27 : (lanes 265 9 15 fun ok => tail27.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear28 : (lanes 265 9 15 fun ok => tail28.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear29 : (lanes 265 9 15 fun ok => tail29.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear30 : (lanes 265 9 15 fun ok => tail30.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear31 : (lanes 265 9 15 fun ok => tail31.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear32 : (lanes 265 9 15 fun ok => tail32.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear33 : (lanes 265 9 15 fun ok => tail33.all (Strip.clear ok side)) = true := by decide +kernel

end AsIf.NormcdfInv
