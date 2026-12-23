import AsIf.MathCore.NormcdfInvTable

namespace AsIf.NormcdfInv
open ErfInv
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_clear0 : (lanes 178 6 15 fun ok => tail0.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear1 : (lanes 178 6 15 fun ok => tail1.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear2 : (lanes 178 6 15 fun ok => tail2.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear3 : (lanes 178 6 15 fun ok => tail3.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear4 : (lanes 177 6 15 fun ok => tail4.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear5 : (lanes 177 6 15 fun ok => tail5.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear6 : (lanes 179 6 15 fun ok => tail6.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear7 : (lanes 207 7 15 fun ok => tail7.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear8 : (lanes 207 7 15 fun ok => tail8.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear9 : (lanes 207 7 15 fun ok => tail9.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear10 : (lanes 207 7 15 fun ok => tail10.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear11 : (lanes 206 7 15 fun ok => tail11.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear12 : (lanes 206 7 15 fun ok => tail12.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear13 : (lanes 206 7 15 fun ok => tail13.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear14 : (lanes 206 7 15 fun ok => tail14.all (Strip.clear ok side)) = true := by decide +kernel
theorem tail_clear15 : (lanes 206 7 15 fun ok => tail15.all (Strip.clear ok side)) = true := by decide +kernel

end AsIf.NormcdfInv
