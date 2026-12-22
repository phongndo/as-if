import AsIf.MathCore.Trace
import AsIf.MathCore.Word

/-!
`asif_mc_sincos_reduced` in stages. With `n` the integer nearest to `64/π * r`, it computes
`d = r - n*π/64`, then `d^2`, the sine and the cosine of `d`, and combines them with the table
of `sin (n*π/64)` and `cos (n*π/64)`. Each stage is a list of operations.
-/

namespace AsIf.Sincos
open MathCore Program EFT.Lane

/-- `r - k*π/64` for a word `k`. The product is `step k`. -/
def step (k : W) : DF := asif_df_mul_f ⟨0x3d490fdb#32, 0xb0bbbd2e#32⟩ (fneg k)

def square (d : DF) : DF := asif_df_mul d d

def sinPart (d d2 : DF) : DF :=
  let sp := asif_df_add_f ⟨0x3c088889#32, 0xafeeeeef#32⟩ (fmul d2.hi 0xb9500d01#32)
  let sp := asif_df_add ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ (asif_df_mul sp d2)
  asif_df_add d (asif_df_mul (asif_df_mul d d2) sp)

def cosPart (d2 : DF) : DF :=
  let cp := asif_df_add_f ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ (fmul d2.hi 0xbab60b61#32)
  let cp := asif_df_add ⟨0xbf000000#32, 0#32⟩ (asif_df_mul cp d2)
  asif_df_add ⟨0x3f800000#32, 0x00000000#32⟩ (asif_df_mul d2 cp)

/-- `a*x + b*y`. -/
def combine (a b y x : DF) : DF := asif_df_add (asif_df_mul a x) (asif_df_mul b y)

def negate (a : DF) : DF := ⟨fneg a.hi, fneg a.lo⟩

/-- The nearest integer to `64/π * h`, as a word. -/
def nearest (h : W) : W := rintf (fmul h 0x41a2f983#32)

/-- The table index for a word `k` that holds an integer. -/
def index (k : W) : W :=
  let j := cond (BitVec.slt (toInt k) 0#32) (-toInt k) (toInt k)
  cond (BitVec.slt 32#32 j) 32#32 j

def sinEntry (k : W) : DF :=
  let s : DF := ⟨at1 ASIF_SIN64_HI (index k), at1 ASIF_SIN64_LO (index k)⟩
  cond (BitVec.slt (toInt k) 0#32) (negate s) s

def cosEntry (k : W) : DF := ⟨at1 ASIF_COS64_HI (index k), at1 ASIF_COS64_LO (index k)⟩

/-- The core after the choice of `k`. -/
def core (r : DF) (k : W) : DF × DF :=
  let d := asif_df_add r (step k)
  let d2 := square d
  (combine (sinEntry k) (cosEntry k) (sinPart d d2) (cosPart d2),
    combine (cosEntry k) (negate (sinEntry k)) (sinPart d d2) (cosPart d2))

theorem core_eq (r : DF) : asif_mc_sincos_reduced r = core r (nearest r.hi) := by
  unfold asif_mc_sincos_reduced core sinEntry cosEntry index
  dsimp only
  rw [show rintf (fmul r.hi 0x41a2f983#32) = nearest r.hi from rfl]
  generalize nearest r.hi = k
  cases BitVec.slt (toInt k) 0#32 <;> rfl

/-! The operations. Inputs come first: the two parts of each argument, in order. -/

/-- The sum of registers 0, 1 and registers 2, 3. -/
def addOps : List Op := [
  .twoSum 0 2, .twoSum 1 3, .add 5 6, .add 4 8, .sub 9 4, .sub 8 10, .add 11 7, .add 9 12,
  .sub 13 9, .sub 12 14]

/-- The square of registers 0, 1. -/
def squareOps : List Op := [
  .mul 0 0, .neg 2, .fused 0 0 3, .fused 1 0 4, .fused 0 1 5, .add 2 6, .sub 7 2, .sub 6 8]

/-- The sine of `d` in registers 0, 1, from `d^2` in registers 2, 3. -/
def sinOps : List Op := [
  .const 0x3c088889#32, .const 0xafeeeeef#32, .const 0xb9500d01#32, .mul 2 6, .twoSum 4 7,
  .add 9 5, .add 8 10, .sub 11 8, .sub 10 12, .const 0xbe2aaaab#32, .const 0x31aaaaab#32,
  .mul 11 2, .neg 16, .fused 11 2 17, .fused 13 2 18, .fused 11 3 19, .add 16 20, .sub 21 16,
  .sub 20 22, .twoSum 14 21, .twoSum 15 23, .add 25 26, .add 24 28, .sub 29 24, .sub 28 30,
  .add 31 27, .add 29 32, .sub 33 29, .sub 32 34, .mul 0 2, .neg 36, .fused 0 2 37,
  .fused 1 2 38, .fused 0 3 39, .add 36 40, .sub 41 36, .sub 40 42, .mul 41 33, .neg 44,
  .fused 41 33 45, .fused 43 33 46, .fused 41 35 47, .add 44 48, .sub 49 44, .sub 48 50,
  .twoSum 0 49, .twoSum 1 51, .add 53 54, .add 52 56, .sub 57 52, .sub 56 58, .add 59 55,
  .add 57 60, .sub 61 57, .sub 60 62]

/-- The cosine of `d`, from `d^2` in registers 0, 1. -/
def cosOps : List Op := [
  .const 0x3d2aaaab#32, .const 0xb0aaaaab#32, .const 0xbab60b61#32, .mul 0 4, .twoSum 2 5,
  .add 7 3, .add 6 8, .sub 9 6, .sub 8 10, .const 0xbf000000#32, .const 0x00000000#32, .mul 9 0,
  .neg 14, .fused 9 0 15, .fused 11 0 16, .fused 9 1 17, .add 14 18, .sub 19 14, .sub 18 20,
  .twoSum 12 19, .twoSum 13 21, .add 23 24, .add 22 26, .sub 27 22, .sub 26 28, .add 29 25,
  .add 27 30, .sub 31 27, .sub 30 32, .const 0x3f800000#32, .mul 0 31, .neg 35, .fused 0 31 36,
  .fused 1 31 37, .fused 0 33 38, .add 35 39, .sub 40 35, .sub 39 41, .twoSum 34 40,
  .twoSum 13 42, .add 44 45, .add 43 47, .sub 48 43, .sub 47 49, .add 50 46, .add 48 51,
  .sub 52 48, .sub 51 53]

/-- `a*x + b*y` for `a`, `b`, `y`, `x` in registers 0 to 7. -/
def combineOps : List Op := [
  .mul 0 6, .neg 8, .fused 0 6 9, .fused 1 6 10, .fused 0 7 11, .add 8 12, .sub 13 8,
  .sub 12 14, .mul 2 4, .neg 16, .fused 2 4 17, .fused 3 4 18, .fused 2 5 19, .add 16 20,
  .sub 21 16, .sub 20 22, .twoSum 13 21, .twoSum 15 23, .add 25 26, .add 24 28, .sub 29 24,
  .sub 28 30, .add 31 27, .add 29 32, .sub 33 29, .sub 32 34]

/-! The C expressions compute these registers. -/

theorem add_run (x0 x1 x2 x3 : W) : asif_df_add ⟨x0, x1⟩ ⟨x2, x3⟩ =
    ⟨get (run addOps [x0, x1, x2, x3]) 13, get (run addOps [x0, x1, x2, x3]) 15⟩ := by
  have s := steps_run (p := addOps) (l := [x0, x1, x2, x3])
    (by rw [show [x0, x1, x2, x3].length = 4 from rfl]; decide)
  have old (i : Nat) (lt : i < 4) : get [x0, x1, x2, x3] i = get (run addOps [x0, x1, x2, x3]) i :=
    (get_run addOps (l := [x0, x1, x2, x3]) lt).symm
  have h0 : x0 = get (run addOps [x0, x1, x2, x3]) 0 := old 0 (by decide)
  have h1 : x1 = get (run addOps [x0, x1, x2, x3]) 1 := old 1 (by decide)
  have h2 : x2 = get (run addOps [x0, x1, x2, x3]) 2 := old 2 (by decide)
  have h3 : x3 = get (run addOps [x0, x1, x2, x3]) 3 := old 3 (by decide)
  clear old
  rw [show [x0, x1, x2, x3].length = 4 from rfl] at s
  generalize run addOps [x0, x1, x2, x3] = R at *
  subst h0 h1 h2 h3
  simp only [addOps, Steps, Step, width, Nat.reduceAdd, and_true] at s
  simp only [asif_df_add, asif_df_fast2sum, s]

theorem square_run (x0 x1 : W) : square ⟨x0, x1⟩ =
    ⟨get (run squareOps [x0, x1]) 7, get (run squareOps [x0, x1]) 9⟩ := by
  have s := steps_run (p := squareOps) (l := [x0, x1])
    (by rw [show [x0, x1].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [x0, x1] i = get (run squareOps [x0, x1]) i :=
    (get_run squareOps (l := [x0, x1]) lt).symm
  have h0 : x0 = get (run squareOps [x0, x1]) 0 := old 0 (by decide)
  have h1 : x1 = get (run squareOps [x0, x1]) 1 := old 1 (by decide)
  clear old
  rw [show [x0, x1].length = 2 from rfl] at s
  generalize run squareOps [x0, x1] = R at *
  subst h0 h1
  simp only [squareOps, Steps, Step, width, Nat.reduceAdd, and_true] at s
  simp only [square, asif_df_mul, asif_df_fast2sum, asif_df_2prod, s]

theorem sin_run (x0 x1 x2 x3 : W) : sinPart ⟨x0, x1⟩ ⟨x2, x3⟩ =
    ⟨get (run sinOps [x0, x1, x2, x3]) 61, get (run sinOps [x0, x1, x2, x3]) 63⟩ := by
  have s := steps_run (p := sinOps) (l := [x0, x1, x2, x3])
    (by rw [show [x0, x1, x2, x3].length = 4 from rfl]; decide)
  have c := consts_run (p := sinOps) (l := [x0, x1, x2, x3])
  have old (i : Nat) (lt : i < 4) : get [x0, x1, x2, x3] i = get (run sinOps [x0, x1, x2, x3]) i :=
    (get_run sinOps (l := [x0, x1, x2, x3]) lt).symm
  have h0 : x0 = get (run sinOps [x0, x1, x2, x3]) 0 := old 0 (by decide)
  have h1 : x1 = get (run sinOps [x0, x1, x2, x3]) 1 := old 1 (by decide)
  have h2 : x2 = get (run sinOps [x0, x1, x2, x3]) 2 := old 2 (by decide)
  have h3 : x3 = get (run sinOps [x0, x1, x2, x3]) 3 := old 3 (by decide)
  clear old
  rw [show [x0, x1, x2, x3].length = 4 from rfl] at s c
  generalize run sinOps [x0, x1, x2, x3] = R at *
  subst h0 h1 h2 h3
  simp only [sinOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [sinOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [sinPart, asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, s]

theorem cos_run (x0 x1 : W) : cosPart ⟨x0, x1⟩ =
    ⟨get (run cosOps [x0, x1]) 52, get (run cosOps [x0, x1]) 54⟩ := by
  have s := steps_run (p := cosOps) (l := [x0, x1])
    (by rw [show [x0, x1].length = 2 from rfl]; decide)
  have c := consts_run (p := cosOps) (l := [x0, x1])
  have old (i : Nat) (lt : i < 2) : get [x0, x1] i = get (run cosOps [x0, x1]) i :=
    (get_run cosOps (l := [x0, x1]) lt).symm
  have h0 : x0 = get (run cosOps [x0, x1]) 0 := old 0 (by decide)
  have h1 : x1 = get (run cosOps [x0, x1]) 1 := old 1 (by decide)
  clear old
  rw [show [x0, x1].length = 2 from rfl] at s c
  generalize run cosOps [x0, x1] = R at *
  subst h0 h1
  simp only [cosOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [cosOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [cosPart, asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, s]

theorem combine_run (x0 x1 x2 x3 x4 x5 x6 x7 : W) : combine ⟨x0, x1⟩ ⟨x2, x3⟩ ⟨x4, x5⟩ ⟨x6, x7⟩ =
    ⟨get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 33, get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 35⟩ := by
  have s := steps_run (p := combineOps) (l := [x0, x1, x2, x3, x4, x5, x6, x7])
    (by rw [show [x0, x1, x2, x3, x4, x5, x6, x7].length = 8 from rfl]; decide)
  have old (i : Nat) (lt : i < 8) : get [x0, x1, x2, x3, x4, x5, x6, x7] i = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) i :=
    (get_run combineOps (l := [x0, x1, x2, x3, x4, x5, x6, x7]) lt).symm
  have h0 : x0 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 0 := old 0 (by decide)
  have h1 : x1 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 1 := old 1 (by decide)
  have h2 : x2 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 2 := old 2 (by decide)
  have h3 : x3 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 3 := old 3 (by decide)
  have h4 : x4 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 4 := old 4 (by decide)
  have h5 : x5 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 5 := old 5 (by decide)
  have h6 : x6 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 6 := old 6 (by decide)
  have h7 : x7 = get (run combineOps [x0, x1, x2, x3, x4, x5, x6, x7]) 7 := old 7 (by decide)
  clear old
  rw [show [x0, x1, x2, x3, x4, x5, x6, x7].length = 8 from rfl] at s
  generalize run combineOps [x0, x1, x2, x3, x4, x5, x6, x7] = R at *
  subst h0 h1 h2 h3 h4 h5 h6 h7
  simp only [combineOps, Steps, Step, width, Nat.reduceAdd, and_true] at s
  simp only [combine, asif_df_add, asif_df_mul, asif_df_fast2sum, asif_df_2prod, s]

end AsIf.Sincos
