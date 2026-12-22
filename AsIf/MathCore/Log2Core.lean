import AsIf.MathCore.LogTools
import AsIf.MathCore.Trace

/-!
The arithmetic of `log2f` after the reduction. For a reduced argument `z` the program `body`
computes a double word near `log2(1+z)`. The program `tail` adds a table entry and the exponent.
-/

namespace AsIf.Log2
open Model Model.Model MathCore Program EFT.Lane LogTools

/-- The coefficients of `log2(1+z)`, in units of `2^-100`. -/
def coeffs : List Int := [
  0, 1828833234529184422442202814989, -914416617264592211221101407495,
  609611078176394807480734271663, -457208308632296105610550703747, 365766646905836884488440562998,
  -304805539088197403740367135832, 261261890647026346063171830713,
  -228604154316148052805275351874, 203203692725464935826911423888,
  -182883323452918442244220281499, 166257566775380402040200255908]

/-- Registers 0 and 1 hold `z`, 107 and 109 the result. Written by `lean_trace.py`. -/
def body : List Op := [
  .const 0x3e530bb1#32, .const 0xbe76384f#32, .fused 0 2 3,                  -- 2
  .const 0x3e93bb63#32, .const 0xb2710640#32, .mul 0 4, .twoSum 5 7,         -- 5
  .add 9 6, .add 8 10, .sub 11 8, .sub 10 12, .const 0xbeb8aa3b#32,          -- 10
  .const 0xb1a57060#32, .mul 11 0, .neg 16, .fused 11 0 17,                  -- 15
  .fused 13 0 18, .fused 11 1 19, .add 16 20, .sub 21 16, .sub 20 22,        -- 19
  .twoSum 14 21, .twoSum 15 23, .add 25 26, .add 24 28, .sub 29 24,          -- 24
  .sub 28 30, .add 31 27, .add 29 32, .sub 33 29, .sub 32 34,                -- 31
  .const 0x3ef6384f#32, .const 0xb1717f01#32, .mul 33 0, .neg 38,            -- 36
  .fused 33 0 39, .fused 35 0 40, .fused 33 1 41, .add 38 42, .sub 43 38,    -- 40
  .sub 42 44, .twoSum 36 43, .twoSum 37 45, .add 47 48, .add 46 50,          -- 45
  .sub 51 46, .sub 50 52, .add 53 49, .add 51 54, .sub 55 51, .sub 54 56,    -- 52
  .const 0xbf38aa3b#32, .const 0xb2257060#32, .mul 55 0, .neg 60,            -- 58
  .fused 55 0 61, .fused 57 0 62, .fused 55 1 63, .add 60 64, .sub 65 60,    -- 62
  .sub 64 66, .twoSum 58 65, .twoSum 59 67, .add 69 70, .add 68 72,          -- 67
  .sub 73 68, .sub 72 74, .add 75 71, .add 73 76, .sub 77 73, .sub 76 78,    -- 74
  .const 0x3fb8aa3b#32, .const 0x32a57060#32, .mul 77 0, .neg 82,            -- 80
  .fused 77 0 83, .fused 79 0 84, .fused 77 1 85, .add 82 86, .sub 87 82,    -- 84
  .sub 86 88, .twoSum 80 87, .twoSum 81 89, .add 91 92, .add 90 94,          -- 89
  .sub 95 90, .sub 94 96, .add 97 93, .add 95 98, .sub 99 95,                -- 96
  .sub 98 100, .mul 99 0, .neg 102, .fused 99 0 103, .fused 101 0 104,       -- 101
  .fused 99 1 105, .add 102 106, .sub 107 102, .sub 106 108]                 -- 106

/-- Registers 0 to 4 hold the result of `body`, the table entry and the exponent. -/
def tail : List Op := [
  .twoSum 2 0, .twoSum 3 1, .add 6 7, .add 5 9, .sub 10 5, .sub 9 11,        -- 5
  .add 12 8, .add 10 13, .sub 14 10, .sub 13 15, .twoSum 14 4,               -- 13
  .add 18 16, .add 17 19, .sub 20 17, .sub 19 21]                            -- 19

/-- `z = z.hi + z.lo` with `|z.hi| ≤ 77/2^13` and `|z.lo| ≤ 2^-30`. -/
def small : List (Int × Nat) := [(0, 77*2^147), (0, 2^130)]

/-- The polynomial is met within `gap`. -/
noncomputable def bodyOk (T gap : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 107).size (61*2^148) && Nat.ble (at' ms 109).size (2^130) &&
  gapOk T gap ms 107 109 (horner T ((at' ms 0).add (at' ms 1)) coeffs)

noncomputable def tailOk (T gap : Nat) (ms : List Model) : Bool :=
  gapOk T gap ms 20 22 ((((at' ms 0).add (at' ms 1)).add ((at' ms 2).add (at' ms 3))).add (at' ms 4))

/-- A table entry in `[0,1]`, and an exponent within `r` of `c`. -/
def wide (c : Int) (r : Nat) : List (Int × Nat) :=
  [(0, 61*2^148), (0, 2^130), (2^159, 2^159), (0, 2^135), (c, r)]

/-- The error of `tail`, in units of `2^-160`. Entry 0 is for results below 1, entry `k+1` for
results in `[2^k, 2^(k+1)]`. -/
def gaps : List Nat := [2^116, 13*2^113, 2^117, 13*2^114, 11*2^115, 5*2^117, 9*2^117, 9*2^118, 9*2^119]

end AsIf.Log2
