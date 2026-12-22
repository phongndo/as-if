import AsIf.MathCore.Exp2Grid
import AsIf.MathCore.Trace

/-!
The arithmetic of `asif_exp_df_scaled`, in three straight-line parts. `reduction` multiplies the
argument by `1/ln 2`, `shift` subtracts the nearest multiple of 1/64, and `program` computes
`(T.hi + T.lo) * 2^(r.hi + r.lo)`. `exp10f` shares the last two.
-/

namespace AsIf.Exp
open Real32 Model Model.Model Program EFT.Lane

/-- Registers 0 and 1 hold the argument. The result is in 9 and 11. -/
def reduction : List Op := [
  .const 0x3fb8aa3b#32, .const 0x32a57060#32, .mul 2 0, .neg 4, .fused 2 0 5, .fused 3 0 6,
  .fused 2 1 7, .add 4 8, .sub 9 4, .sub 8 10]

/-- Registers 0, 1 and 2 hold `t.hi`, `t.lo` and `-n/64`. The result is in 6 and 8. -/
def shift : List Op := [.twoSum 0 2, .add 4 1, .add 3 5, .sub 6 3, .sub 5 7]

/-- Registers 0 to 3 hold `r.hi`, `r.lo`, `T.hi` and `T.lo`. Written by `lean_trace.py`. -/
def program : List Op := [
  .const 0x39218489#32, .const 0x3aaec3ff#32, .fused 0 4 5,                  -- 4
  .const 0x3c1d955b#32, .fused 0 6 7, .const 0x3d635847#32,                  -- 7
  .const 0xb08fb5f4#32, .mul 0 8, .twoSum 9 11, .add 13 10, .add 12 14,      -- 10
  .sub 15 12, .sub 14 16, .const 0x3e75fdf0#32, .const 0xaf7a74e3#32,        -- 16
  .mul 15 0, .neg 20, .fused 15 0 21, .fused 17 0 22, .fused 15 1 23,        -- 20
  .add 20 24, .sub 25 20, .sub 24 26, .twoSum 18 25, .twoSum 19 27,          -- 25
  .add 29 30, .add 28 32, .sub 33 28, .sub 32 34, .add 35 31, .add 33 36,    -- 32
  .sub 37 33, .sub 36 38, .const 0x3f317218#32, .const 0xb102e308#32,        -- 38
  .mul 37 0, .neg 42, .fused 37 0 43, .fused 39 0 44, .fused 37 1 45,        -- 42
  .add 42 46, .sub 47 42, .sub 46 48, .twoSum 40 47, .twoSum 41 49,          -- 47
  .add 51 52, .add 50 54, .sub 55 50, .sub 54 56, .add 57 53, .add 55 58,    -- 54
  .sub 59 55, .sub 58 60, .mul 59 0, .neg 62, .fused 59 0 63,                -- 60
  .fused 61 0 64, .fused 59 1 65, .add 62 66, .sub 67 62, .sub 66 68,        -- 65
  .mul 2 67, .neg 70, .fused 2 67 71, .fused 3 67 72, .fused 2 69 73,        -- 70
  .add 70 74, .sub 75 70, .sub 74 76, .twoSum 2 75, .twoSum 3 77,            -- 75
  .add 79 80, .add 78 82, .sub 83 78, .sub 82 84, .add 85 81, .add 83 86,    -- 82
  .sub 87 83, .sub 86 88]                                                    -- 88

def last : Op := .add 83 86

/-- `r.hi = 257 * 2^-15 x`, `r.lo = 2^-30 y`, `T.hi = 3/2 + z/2` and `T.lo = 2^-24 w`. -/
def start : List Model := [⟨[(257*2^145, 1)], [], 0⟩, ⟨[(2^130, 64)], [], 0⟩,
  ⟨[(3*2^159, 0), (2^159, 64^2)], [], 0⟩, ⟨[(2^136, 64^3)], [], 0⟩]

/-- A polynomial with coefficients in units of `2^-100`, at the value of a model. -/
noncomputable def horner (T : Nat) (R : Model) : List Nat → Model
  | [] => ⟨[], [], 0⟩
  | c::l => forceModel (((R.mul T (horner T R l)).add ⟨[(c*2^60, 0)], [], 0⟩).trimmed T) fun M => M

/-- The unrounded result is within `gap`, in units of `2^-160`, of
`(T.hi + T.lo) * series (r.hi + r.lo)`. The last sum is in the order that makes its error a word. -/
noncomputable def close (T gap : Nat) (ms : List Model) : Bool :=
  Nat.blt (at' ms 86).size (at' ms 83).least &&
  forceModel ((ideal T ms last).trimmed T) fun V =>
  forceModel ((((at' ms 2).add (at' ms 3)).mul T
    (horner T ((at' ms 0).add (at' ms 1)) Exp2.coeffs)).trimmed T) fun S =>
  Nat.ble (V.add S.neg').size gap

theorem analysis : check (2^90) program start (close (2^90) (2^116)) = true := by decide +kernel

/-- `1/ln 2` in units of `2^-100`. -/
def rate : Nat := 1828833234529184422442202814989

/-- `arg.hi = ±2^(A-160) * (3/4 + x/4)` and `arg.lo = 2^(A-184) y`: one binade of either sign. -/
def binade (neg : Bool) (A : Nat) : List Model :=
  [cond neg ⟨[(2^(A-2), 1)], [(3*2^(A-2), 0)], 0⟩ ⟨[(3*2^(A-2), 0), (2^(A-2), 1)], [], 0⟩,
    ⟨[(2^(A-24), 64)], [], 0⟩]

/-- The product `t` is within `7/2^48 * 2^(A-160)` of `(arg.hi + arg.lo)/ln 2`. The last sum is in
the order that makes its error a word, and `t.hi` is at most twice the bound of `arg.hi`. -/
noncomputable def productClose (neg : Bool) (A : Nat) (ms : List Model) : Bool :=
  Nat.blt (at' ms 8).size (cond neg (at' ms 4).neg' (at' ms 4)).least &&
  Nat.ble (at' ms 9).size (2^(A+1)) &&
  forceModel ((ideal (2^(A-70)) ms (.add 4 8)).trimmed (2^(A-70))) fun V =>
  forceModel ((((at' ms 0).add (at' ms 1)).mul (2^(A-70)) ⟨[(rate*2^60, 0)], [], 0⟩).trimmed (2^(A-70))) fun S =>
  Nat.ble (V.add S.neg').size (7*2^(A-48))

noncomputable def productOk (A : Nat) : Bool :=
  check (2^(A-70)) reduction (binade false A) (productClose false A) &&
  check (2^(A-70)) reduction (binade true A) (productClose true A)

theorem products : (List.range 68).all (fun i => productOk (100+i)) = true := by decide +kernel

/-- Arguments below `2^-60`: every word stays small. -/
theorem product_small : check (2^90) reduction [⟨[(2^100, 1)], [], 0⟩, ⟨[(2^100, 64)], [], 0⟩]
    (fun ms => Nat.ble (at' ms 9).size (2^104) && Nat.ble (at' ms 11).size (2^104)) = true := by
  decide +kernel

theorem shift_small : check (2^90) shift [⟨[(2^104, 1)], [], 0⟩, ⟨[(2^104, 64)], [], 0⟩, ⟨[], [], 0⟩]
    (fun ms => Nat.ble (at' ms 6).size (2^108) && Nat.ble (at' ms 8).size (2^108)) = true := by
  decide +kernel

end AsIf.Exp
