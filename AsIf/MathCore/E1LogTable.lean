import AsIf.MathCore.E1Log

/-! The table part of the logarithm for 65 entries and 150 exponents. -/

namespace AsIf.E1
open MathCore EFT EFT.Lane

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rows1 : ((List.range 22).all fun j => rowK j) = true := by decide +kernel
theorem rows2 : ((List.range 22).all fun j => rowK (22+j)) = true := by decide +kernel
theorem rows3 : ((List.range 21).all fun j => rowK (44+j)) = true := by decide +kernel

theorem lead_near {j n : Nat} (hj : j < 65) (hn : n < 150) : Lead j n (lead j (ofInt (BitVec.ofInt 32 (-(n:Int))))) := by
  refine row_sound ?_ hn
  by_cases h1 : j < 22
  · exact List.all_eq_true.mp rows1 j (List.mem_range.mpr h1)
  by_cases h2 : j < 44
  · have := List.all_eq_true.mp rows2 (j-22) (List.mem_range.mpr (by omega))
    rwa [show 22 + (j-22) = j by omega] at this
  · have := List.all_eq_true.mp rows3 (j-44) (List.mem_range.mpr (by omega))
    rwa [show 44 + (j-44) = j by omega] at this

end AsIf.E1
