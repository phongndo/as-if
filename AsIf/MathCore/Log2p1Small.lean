import AsIf.MathCore.Log2p1Points
import AsIf.MathCore.Log2p1Patch

/-!
The branch `2^-51 ≤ |x| ≤ 1/8` of `log2p1f`: `ln(1+x) = x + x^2*p(x)` in double floats, times `log2 e`.
The error against the Taylor polynomial of `log2(1+x)`, per binade of `|x|`, and the arithmetic on one input
for the kernel.
-/

namespace AsIf.Log2p1
open Poly Program MathCore EFT EFT.Lane Real32 LogTools Model Model.Model

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- The pair before the last addition, as in the C function. -/
def smallC (x : W) : DF :=
  let x2 : DF := asif_df_2prod x x
  let pt : W := fmaf x 0xbd924925#32 0x3d9d89d9#32
  let pt := fmaf x pt 0xbdaaaaab#32
  let pt := fmaf x pt 0x3dba2e8c#32
  let pt := fmaf x pt 0xbdcccccd#32
  let pt := fmaf x pt 0x3de38e39#32
  let p : DF := asif_df_add_f (DF.mk 0xbe000000#32 0x00000000#32) (fmul x pt)
  let p := asif_df_add (DF.mk 0x3e124925#32 0xb1db6db7#32) (asif_df_mul_f p x)
  let p := asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul_f p x)
  let p := asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul_f p x)
  let p := asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul_f p x)
  let p := asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul_f p x)
  let p := asif_df_add (DF.mk (fneg 0x3f000000#32) 0x00000000#32) (asif_df_mul_f p x)
  let ln1p : DF := asif_df_add (DF.mk x 0x00000000#32) (asif_df_mul x2 p)
  asif_df_mul ln1p (DF.mk 0x3fb8aa3b#32 0x32a57060#32)

/-- Register 0 holds `x`; 179 and 181 the result. Written by `.local/verify/log/p1small.py`. -/
def smallP : List Op := [
  .mul 0 0, .neg 1, .fused 0 0 2, .const 0xbd924925#32, .const 0x3d9d89d9#32, .fused 0 4 5,
  .const 0xbdaaaaab#32, .fused 0 6 7, .const 0x3dba2e8c#32, .fused 0 8 9, .const 0xbdcccccd#32,
  .fused 0 10 11, .const 0x3de38e39#32, .fused 0 12 13, .const 0xbe000000#32, .const 0x00000000#32, .mul 0 14,
  .twoSum 15 17, .add 19 16, .add 18 20, .sub 21 18, .sub 20 22, .const 0x3e124925#32, .const 0xb1db6db7#32,
  .mul 21 0, .neg 26, .fused 21 0 27, .fused 23 0 28, .add 26 29, .sub 30 26, .sub 29 31, .twoSum 24 30,
  .twoSum 25 32, .add 34 35, .add 33 37, .sub 38 33, .sub 37 39, .add 40 36, .add 38 41, .sub 42 38,
  .sub 41 43, .const 0xbe2aaaab#32, .const 0x31aaaaab#32, .mul 42 0, .neg 47, .fused 42 0 48, .fused 44 0 49,
  .add 47 50, .sub 51 47, .sub 50 52, .twoSum 45 51, .twoSum 46 53, .add 55 56, .add 54 58, .sub 59 54,
  .sub 58 60, .add 61 57, .add 59 62, .sub 63 59, .sub 62 64, .const 0x3e4ccccd#32, .const 0xb14ccccd#32,
  .mul 63 0, .neg 68, .fused 63 0 69, .fused 65 0 70, .add 68 71, .sub 72 68, .sub 71 73, .twoSum 66 72,
  .twoSum 67 74, .add 76 77, .add 75 79, .sub 80 75, .sub 79 81, .add 82 78, .add 80 83, .sub 84 80,
  .sub 83 85, .const 0xbe800000#32, .const 0x00000000#32, .mul 84 0, .neg 89, .fused 84 0 90, .fused 86 0 91,
  .add 89 92, .sub 93 89, .sub 92 94, .twoSum 87 93, .twoSum 88 95, .add 97 98, .add 96 100, .sub 101 96,
  .sub 100 102, .add 103 99, .add 101 104, .sub 105 101, .sub 104 106, .const 0x3eaaaaab#32,
  .const 0xb22aaaab#32, .mul 105 0, .neg 110, .fused 105 0 111, .fused 107 0 112, .add 110 113, .sub 114 110,
  .sub 113 115, .twoSum 108 114, .twoSum 109 116, .add 118 119, .add 117 121, .sub 122 117, .sub 121 123,
  .add 124 120, .add 122 125, .sub 126 122, .sub 125 127, .const 0x3f000000#32, .neg 129,
  .const 0x00000000#32, .mul 126 0, .neg 132, .fused 126 0 133, .fused 128 0 134, .add 132 135, .sub 136 132,
  .sub 135 137, .twoSum 130 136, .twoSum 131 138, .add 140 141, .add 139 143, .sub 144 139, .sub 143 145,
  .add 146 142, .add 144 147, .sub 148 144, .sub 147 149, .const 0x00000000#32, .mul 1 148, .neg 152,
  .fused 1 148 153, .fused 3 148 154, .fused 1 150 155, .add 152 156, .sub 157 152, .sub 156 158,
  .twoSum 0 157, .twoSum 151 159, .add 161 162, .add 160 164, .sub 165 160, .sub 164 166, .add 167 163,
  .add 165 168, .sub 169 165, .sub 168 170, .const 0x3fb8aa3b#32, .const 0x32a57060#32, .mul 169 172,
  .neg 174, .fused 169 172 175, .fused 171 172 176, .fused 169 173 177, .add 174 178, .sub 179 174,
  .sub 178 180]

theorem small_eq (x : W) : smallC x = ⟨get (run smallP [x]) 179, get (run smallP [x]) 181⟩ := by
  unfold smallC
  dsimp only
  have h := steps_run (p := smallP) (l := [x]) (by rw [show [x].length = 1 from rfl]; decide)
  have h0 : x = _ := (get_run smallP (l := [x]) (i := 0) (Nat.zero_lt_succ 0)).symm
  have c := consts_run (p := smallP) (l := [x])
  rw [show [x].length = 1 from rfl] at h c
  generalize run smallP [x] = R at *
  subst h0
  simp only [smallP, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [smallP, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_mul_f, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

/-! One input for the kernel. -/

def smallM : List Macro := smallP.map .op

theorem small_macros : expand 1 smallM = smallP := rfl

theorem small_good : allGood smallM 1 = true := by decide +kernel

theorem small_size : (smallP.map width).sum = 181 := by decide +kernel

end AsIf.Log2p1
