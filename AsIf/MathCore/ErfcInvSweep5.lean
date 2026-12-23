import AsIf.MathCore.ErfcInvTable

namespace AsIf.ErfcInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem mid_clear14 : mid14.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear15 : mid15.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear16 : mid16.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear17 : mid17.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear18 : mid18.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear19 : mid19.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear20 : mid20.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear21 : mid21.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear22 : mid22.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear23 : mid23.all (Strip.clear blockTest side) = true := by decide +kernel
theorem mid_clear24 : (lanes 150 5 15 fun ok => mid24.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear25 : (lanes 150 5 15 fun ok => mid25.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear26 : (lanes 150 5 15 fun ok => mid26.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear27 : (lanes 150 5 15 fun ok => mid27.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear28 : (lanes 149 5 15 fun ok => mid28.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear29 : (lanes 149 5 15 fun ok => mid29.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear30 : (lanes 149 5 15 fun ok => mid30.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear31 : (lanes 149 5 15 fun ok => mid31.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear32 : (lanes 179 6 15 fun ok => mid32.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear33 : (lanes 179 6 15 fun ok => mid33.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear34 : (lanes 179 6 15 fun ok => mid34.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear35 : (lanes 179 6 15 fun ok => mid35.all (Strip.clear ok side)) = true := by decide +kernel
theorem mid_clear36 : (lanes 179 6 15 fun ok => mid36.all (Strip.clear ok side)) = true := by decide +kernel

end AsIf.ErfcInv
