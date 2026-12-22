import AsIf.MathCore.Exp2Grid
import AsIf.MathCore.Trace

/-!
The arithmetic of `exp2f` between the reduction and the last rounding. For a table entry
`T.hi + T.lo` and a reduced argument `r`, the unrounded result is close to
`(T.hi + T.lo) * series r`, where `series` is a rational Taylor polynomial of `2^r`.
-/

namespace AsIf.Exp2
open Real32 Model Model.Model Program EFT.Lane

/-- Registers 0, 1 and 2 hold `r`, `T.hi` and `T.lo`. Written by `lean_trace.py`. -/
def program : List Op := [
  .const 0x39218489#32, .const 0x3aaec3ff#32, .fused 0 3 4,                  -- 3
  .const 0x3c1d955b#32, .fused 0 5 6, .const 0x3d635847#32,                  -- 6
  .const 0xb08fb5f4#32, .mul 0 7, .twoSum 8 10, .add 12 9, .add 11 13,       -- 9
  .sub 14 11, .sub 13 15, .const 0x3e75fdf0#32, .const 0xaf7a74e3#32,        -- 15
  .mul 14 0, .neg 19, .fused 14 0 20, .fused 16 0 21, .add 19 22,            -- 19
  .sub 23 19, .sub 22 24, .twoSum 17 23, .twoSum 18 25, .add 27 28,          -- 24
  .add 26 30, .sub 31 26, .sub 30 32, .add 33 29, .add 31 34, .sub 35 31,    -- 31
  .sub 34 36, .const 0x3f317218#32, .const 0xb102e308#32, .mul 35 0,         -- 37
  .neg 40, .fused 35 0 41, .fused 37 0 42, .add 40 43, .sub 44 40,           -- 41
  .sub 43 45, .twoSum 38 44, .twoSum 39 46, .add 48 49, .add 47 51,          -- 46
  .sub 52 47, .sub 51 53, .add 54 50, .add 52 55, .sub 56 52, .sub 55 57,    -- 53
  .mul 56 0, .neg 59, .fused 56 0 60, .fused 58 0 61, .add 59 62,            -- 59
  .sub 63 59, .sub 62 64, .mul 1 63, .neg 66, .fused 1 63 67,                -- 64
  .fused 2 63 68, .fused 1 65 69, .add 66 70, .sub 71 66, .sub 70 72,        -- 69
  .twoSum 1 71, .twoSum 2 73, .add 75 76, .add 74 78, .sub 79 74,            -- 74
  .sub 78 80, .add 81 77, .add 79 82, .sub 83 79, .sub 82 84]                -- 81

def last : Op := .add 79 82

/-- `r = 2^-7 x`, `T.hi = 3/2 + y/2` and `T.lo = 2^-24 z`. -/
def start : List Model :=
  [⟨[(2^153, 1)], [], 0⟩, ⟨[(3*2^159, 0), (2^159, 64)], [], 0⟩, ⟨[(2^136, 64^2)], [], 0⟩]

def terms : Nat → List Nat → List Term
  | _, [] => []
  | i, c::l => (c*2^(60-7*i), i) :: terms (i+1) l

/-- The unrounded result is within `gap`, in units of `2^-160`, of `(T.hi + T.lo) * series r`.
The last sum is also in the order that makes its error a word. -/
noncomputable def close (T gap : Nat) (ms : List Model) : Bool :=
  Nat.blt (at' ms 82).size (at' ms 79).least &&
  forceModel ((ideal T ms last).trimmed T) fun V =>
  forceModel ((((at' ms 1).add (at' ms 2)).mul T ⟨terms 0 coeffs, [], 0⟩).trimmed T) fun S =>
  Nat.ble (V.add S.neg').size gap

theorem analysis : check (2^90) program start (close (2^90) (2^116)) = true := by decide +kernel

end AsIf.Exp2
