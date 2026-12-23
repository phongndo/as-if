import AsIf.MathCore.Log2p1Small

/-!
The error of the branch `|x| ≤ 1/8` of `log2p1f`, in three parts of fewer than 128 registers: `p1` (the
polynomial up to the coefficient `-1/4`), `p` (the coefficients `1/3` and `-1/2`), and the result
`(x + x^2*p)*log2 e`. Each part is compared with the exact arithmetic on its own inputs, in units of `2^-160`.
-/

namespace AsIf.Log2p1
open Poly Program MathCore EFT EFT.Lane Real32 LogTools Model Model.Model

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-! The parts as in the C function. -/

def ptC (x : W) : W :=
  fmaf x (fmaf x (fmaf x (fmaf x (fmaf x 0xbd924925#32 0x3d9d89d9#32) 0xbdaaaaab#32) 0x3dba2e8c#32)
    0xbdcccccd#32) 0x3de38e39#32

/-- One step of Horner's scheme on pairs. -/
def stepC (c p : DF) (x : W) : DF := asif_df_add c (asif_df_mul_f p x)

def p1C (x : W) : DF :=
  stepC ⟨0xbe800000#32, 0x00000000#32⟩ (stepC ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩
    (stepC ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ (stepC ⟨0x3e124925#32, 0xb1db6db7#32⟩
      (asif_df_add_f ⟨0xbe000000#32, 0x00000000#32⟩ (fmul x (ptC x))) x) x) x) x

def p2C (x : W) (p : DF) : DF :=
  stepC ⟨fneg 0x3f000000#32, 0x00000000#32⟩ (stepC ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p x) x

def resC (x : W) (p : DF) : DF :=
  asif_df_mul (asif_df_add ⟨x, 0x00000000#32⟩ (asif_df_mul (asif_df_2prod x x) p)) ⟨0x3fb8aa3b#32, 0x32a57060#32⟩

theorem small_split (x : W) : smallC x = resC x (p2C x (p1C x)) := rfl

/-! The parts as programs. Written by `.local/verify/log/p1stages.py`. -/

/-- Register 0 holds `x`; 102 and 104 the pair `p1`. -/
def stageA1 : List Op := [
  .const 0xbd924925#32, .const 0x3d9d89d9#32, .fused 0 1 2, .const 0xbdaaaaab#32, .fused 0 3 4,
  .const 0x3dba2e8c#32, .fused 0 5 6, .const 0xbdcccccd#32, .fused 0 7 8, .const 0x3de38e39#32, .fused 0 9 10,
  .const 0xbe000000#32, .const 0x00000000#32, .mul 0 11, .twoSum 12 14, .add 16 13, .add 15 17, .sub 18 15,
  .sub 17 19, .const 0x3e124925#32, .const 0xb1db6db7#32, .mul 18 0, .neg 23, .fused 18 0 24, .fused 20 0 25,
  .add 23 26, .sub 27 23, .sub 26 28, .twoSum 21 27, .twoSum 22 29, .add 31 32, .add 30 34, .sub 35 30,
  .sub 34 36, .add 37 33, .add 35 38, .sub 39 35, .sub 38 40, .const 0xbe2aaaab#32, .const 0x31aaaaab#32,
  .mul 39 0, .neg 44, .fused 39 0 45, .fused 41 0 46, .add 44 47, .sub 48 44, .sub 47 49, .twoSum 42 48,
  .twoSum 43 50, .add 52 53, .add 51 55, .sub 56 51, .sub 55 57, .add 58 54, .add 56 59, .sub 60 56,
  .sub 59 61, .const 0x3e4ccccd#32, .const 0xb14ccccd#32, .mul 60 0, .neg 65, .fused 60 0 66, .fused 62 0 67,
  .add 65 68, .sub 69 65, .sub 68 70, .twoSum 63 69, .twoSum 64 71, .add 73 74, .add 72 76, .sub 77 72,
  .sub 76 78, .add 79 75, .add 77 80, .sub 81 77, .sub 80 82, .const 0xbe800000#32, .const 0x00000000#32,
  .mul 81 0, .neg 86, .fused 81 0 87, .fused 83 0 88, .add 86 89, .sub 90 86, .sub 89 91, .twoSum 84 90,
  .twoSum 85 92, .add 94 95, .add 93 97, .sub 98 93, .sub 97 99, .add 100 96, .add 98 101, .sub 102 98,
  .sub 101 103]

/-- Registers 0, 1 and 2 hold `x` and the pair `p1`; 43 and 45 the pair `p`. -/
def stageA2 : List Op := [
  .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 1 0, .neg 5, .fused 1 0 6, .fused 2 0 7, .add 5 8,
  .sub 9 5, .sub 8 10, .twoSum 3 9, .twoSum 4 11, .add 13 14, .add 12 16, .sub 17 12, .sub 16 18, .add 19 15,
  .add 17 20, .sub 21 17, .sub 20 22, .const 0x3f000000#32, .neg 24, .const 0x00000000#32, .mul 21 0, .neg 27,
  .fused 21 0 28, .fused 23 0 29, .add 27 30, .sub 31 27, .sub 30 32, .twoSum 25 31, .twoSum 26 33,
  .add 35 36, .add 34 38, .sub 39 34, .sub 38 40, .add 41 37, .add 39 42, .sub 43 39, .sub 42 44]

/-- Registers 0, 1 and 2 hold `x` and the pair `p`; 34 and 36 the result. -/
def stageB : List Op := [
  .mul 0 0, .neg 3, .fused 0 0 4, .const 0x00000000#32, .mul 3 1, .neg 7, .fused 3 1 8, .fused 5 1 9,
  .fused 3 2 10, .add 7 11, .sub 12 7, .sub 11 13, .twoSum 0 12, .twoSum 6 14, .add 16 17, .add 15 19,
  .sub 20 15, .sub 19 21, .add 22 18, .add 20 23, .sub 24 20, .sub 23 25, .const 0x3fb8aa3b#32,
  .const 0x32a57060#32, .mul 24 27, .neg 29, .fused 24 27 30, .fused 26 27 31, .fused 24 28 32, .add 29 33,
  .sub 34 29, .sub 33 35]

theorem a1_eq (x : W) : p1C x = ⟨get (run stageA1 [x]) 102, get (run stageA1 [x]) 104⟩ := by
  unfold p1C stepC ptC
  have h := steps_run (p := stageA1) (l := [x]) (by rw [show [x].length = 1 from rfl]; decide)
  have h0 : x = _ := (get_run stageA1 (l := [x]) (i := 0) (Nat.zero_lt_succ 0)).symm
  have c := consts_run (p := stageA1) (l := [x])
  rw [show [x].length = 1 from rfl] at h c
  generalize run stageA1 [x] = R at *
  subst h0
  simp only [stageA1, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [stageA1, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul_f, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

theorem a2_eq (x : W) (p : DF) :
    p2C x p = ⟨get (run stageA2 [x, p.hi, p.lo]) 43, get (run stageA2 [x, p.hi, p.lo]) 45⟩ := by
  obtain ⟨a, b⟩ := p
  unfold p2C stepC
  dsimp only
  have h := steps_run (p := stageA2) (l := [x, a, b]) (by rw [show [x, a, b].length = 3 from rfl]; decide)
  have old (i : Nat) (lt : i < 3) : get [x, a, b] i = get (run stageA2 [x, a, b]) i :=
    (get_run stageA2 (l := [x, a, b]) lt).symm
  have h0 : x = _ := old 0 (by decide)
  have h1 : a = _ := old 1 (by decide)
  have h2 : b = _ := old 2 (by decide)
  clear old
  have c := consts_run (p := stageA2) (l := [x, a, b])
  rw [show [x, a, b].length = 3 from rfl] at h c
  generalize run stageA2 [x, a, b] = R at *
  subst h0 h1 h2
  simp only [stageA2, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [stageA2, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul_f, asif_df_fast2sum, asif_df_2prod, h]

theorem b_eq (x : W) (p : DF) :
    resC x p = ⟨get (run stageB [x, p.hi, p.lo]) 34, get (run stageB [x, p.hi, p.lo]) 36⟩ := by
  obtain ⟨a, b⟩ := p
  unfold resC
  dsimp only
  have h := steps_run (p := stageB) (l := [x, a, b]) (by rw [show [x, a, b].length = 3 from rfl]; decide)
  have old (i : Nat) (lt : i < 3) : get [x, a, b] i = get (run stageB [x, a, b]) i :=
    (get_run stageB (l := [x, a, b]) lt).symm
  have h0 : x = _ := old 0 (by decide)
  have h1 : a = _ := old 1 (by decide)
  have h2 : b = _ := old 2 (by decide)
  clear old
  have c := consts_run (p := stageB) (l := [x, a, b])
  rw [show [x, a, b].length = 3 from rfl] at h c
  generalize run stageB [x, a, b] = R at *
  subst h0 h1 h2
  simp only [stageB, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [stageB, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_fast2sum, asif_df_2prod, h]

/-! The exact arithmetic of each part. -/

/-- A pair of words in units of `2^-160`. -/
def pairU (h l : W) : Int := (val h + val l)*2^11

/-- The words of `p1` from the constant term: the pairs `-1/4 .. 1/7`, then `-1/8` and the words of `pt`. -/
def wordsA1 : List (W × W) :=
  [(0xbe800000#32, 0x00000000#32), (0x3e4ccccd#32, 0xb14ccccd#32), (0xbe2aaaab#32, 0x31aaaaab#32),
   (0x3e124925#32, 0xb1db6db7#32), (0xbe000000#32, 0x00000000#32), (0x3de38e39#32, 0x00000000#32),
   (0xbdcccccd#32, 0x00000000#32), (0x3dba2e8c#32, 0x00000000#32), (0xbdaaaaab#32, 0x00000000#32),
   (0x3d9d89d9#32, 0x00000000#32), (0xbd924925#32, 0x00000000#32)]

/-- The coefficients of `p1` in units of `2^-100`; all are exact. -/
def coefA1 : List Int := wordsA1.map fun c => (val c.1 + val c.2)/2^49

theorem coefA1_exact : (wordsA1.all fun c => (val c.1 + val c.2) % 2^49 == 0) = true := by decide +kernel

/-- `p1` is within `r` of `-1/4`, its low word within `rl` of 0, and the pair within `gap` of the polynomial. -/
noncomputable def a1Ok (T gap r rl : Nat) (ms : List Model) : Bool :=
  Nat.ble ((at' ms 102).add (Model.const (2^158))).size r && Nat.ble (at' ms 104).size rl &&
  gapOk T gap ms 102 104 (horner T (at' ms 0) coefA1)

/-- `(c2 + x*(c3 + x*v))` for the pair `v` in registers 1 and 2. -/
noncomputable def a2Model (T : Nat) (ms : List Model) : Model :=
  ((((((at' ms 1).add (at' ms 2)).mul T (at' ms 0)).add (Model.const (pairU 0x3eaaaaab#32 0xb22aaaab#32))).trimmed T).mul
    T (at' ms 0)).add (Model.const (pairU 0xbf000000#32 0x00000000#32))

noncomputable def a2Ok (T gap r rl : Nat) (ms : List Model) : Bool :=
  Nat.ble ((at' ms 43).add (Model.const (2^159))).size r && Nat.ble (at' ms 45).size rl &&
  gapOk T gap ms 43 45 (a2Model T ms)

/-- `(x + x*x*v)*L` for the pair `v` in registers 1 and 2 and the pair `L` of `log2 e`. -/
noncomputable def bModel (T : Nat) (ms : List Model) : Model :=
  ((at' ms 0).add ((((at' ms 0).mul T (at' ms 0)).trimmed T).mul T ((at' ms 1).add (at' ms 2)))).mul T
    (Model.const (pairU 0x3fb8aa3b#32 0x32a57060#32))

/-- The ranges: `|x| ≤ 1/8`, `p1` near `-1/4`, `p` near `-1/2`, and `|x| ≤ 2^(1-k)` in the last part. -/
def rangeA1 : List (Int × Nat) := [(0, 2^157)]
def rangeA2 : List (Int × Nat) := [(0, 2^157), (-2^158, 2^155), (0, 2^135)]
def rangeB (k : Nat) : List (Int × Nat) := [(0, 2^(161-k)), (-2^159, 2^156), (0, 2^136)]

noncomputable def bOk (k T gap : Nat) : Bool :=
  analyze T stageB (rangeB k) fun ms => gapOk T gap ms 34 36 (bModel T ms)

end AsIf.Log2p1
