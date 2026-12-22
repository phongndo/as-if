import AsIf.Float.CbrtUnit

/-!
The checks behind `CbrtUnit.right` reject wrong facts. Each case is one block of the
real computation with one thing changed, next to the unchanged block.
-/

namespace AsIf.CbrtUnit
open Packed Program CbrtGap

set_option maxRecDepth 100000
set_option exponentiation.threshold 500

/-- The separation for the block that holds the first exception, 8419767. -/
noncomputable def firstGap (l : List Nat) : Bool :=
  force powers.s0 fun s0 => force powers.s1 fun s1 =>
  force powers.s2 fun s2 => force powers.s3 fun s3 =>
  blocks ⟨s0, s1, s2, s3⟩ 80 62 (2^46) (2^235) (2^41) 4096 1 (2^23 + 3*8192)
    77383842358166573950173184 l

theorem gap_accepts : firstGap [8419767] = true := by decide +kernel
theorem gap_needs_exception : firstGap [] = false := by decide +kernel
theorem gap_needs_right_exception : firstGap [8419768] = false := by decide +kernel

/-- The error analysis of the first block, for a program that may differ. -/
noncomputable def firstError (p : List Op) : Bool :=
  check (2^110) p (CbrtCore.start 0 (2^23 + 2^18) (2^18)) (CbrtCore.close (2^110))

/-- Keep only the last product's error in `y3_lo`. Register 17 is 1 for residue 0. -/
def lostError : Op → Op
  | .fused 20 18 22 => .mul 17 22
  | op => op

/-- Divide by 2 where the kernel divides by 3. -/
def wrongFactor : Op → Op
  | .const 0x40400000 => .const 0x40000000
  | op => op

theorem error_accepts : firstError (CbrtCore.program 0) = true := by decide +kernel
theorem error_needs_low_part :
    firstError ((CbrtCore.program 0).map lostError) = false := by decide +kernel
theorem error_needs_factor :
    firstError ((CbrtCore.program 0).map wrongFactor) = false := by decide +kernel

end AsIf.CbrtUnit
