import AsIf.MathCore.AtanCore

/-!
`1 - q/3 + q^2/5 - ...` for a pair `q` in `[0, 1/64]`: the arctangent of `u` divided by `u`, for `q = u^2`.
`atan_over_xf` and `cauchy_cdff` use it.
-/

namespace AsIf.AtOver
open MathCore Program Stage EFT.Lane Sincos Model Real32
open Atan (cut atanHalf in_within0 normal_of_regs)

set_option Elab.async false

/-- The arctangent series without its first factor. -/
def tail (q : DF) : DF :=
  let pt := fmaf q.hi 0x3d9d89d9#32 0xbdba2e8c#32
  let pt := fmaf q.hi pt 0x3de38e39#32
  let p := asif_df_add_f ⟨0xbe124925#32, 0x31db6db7#32⟩ (fmul q.hi pt)
  let p := asif_df_add ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ (asif_df_mul p q)
  let p := asif_df_add ⟨0xbeaaaaab#32, 0x322aaaab#32⟩ (asif_df_mul p q)
  asif_df_add_f (asif_df_mul p q) 0x3f800000#32

/-- The operations, with the two parts of `q` in registers 0, 1. -/
def tailOps : List Op := [
  .const 0x3d9d89d9#32, .const 0xbdba2e8c#32, .const 0x3de38e39#32, .fused 0 2 3, .fused 0 5 4,
  .const 0xbe124925#32, .const 0x31db6db7#32, .const 0x3e4ccccd#32, .const 0xb14ccccd#32,
  .const 0xbeaaaaab#32, .const 0x322aaaab#32, .mul 0 6, .twoSum 7 13, .add 15 8, .add 14 16,
  .sub 17 14, .sub 16 18, .mul 17 0, .neg 20, .fused 17 0 21, .fused 19 0 22, .fused 17 1 23,
  .add 20 24, .sub 25 20, .sub 24 26, .twoSum 9 25, .twoSum 10 27, .add 29 30, .add 28 32, .sub 33 28,
  .sub 32 34, .add 35 31, .add 33 36, .sub 37 33, .sub 36 38, .mul 37 0, .neg 40, .fused 37 0 41,
  .fused 39 0 42, .fused 37 1 43, .add 40 44, .sub 45 40, .sub 44 46, .twoSum 11 45, .twoSum 12 47,
  .add 49 50, .add 48 52, .sub 53 48, .sub 52 54, .add 55 51, .add 53 56, .sub 57 53, .sub 56 58,
  .mul 57 0, .neg 60, .fused 57 0 61, .fused 59 0 62, .fused 57 1 63, .add 60 64, .sub 65 60,
  .sub 64 66, .const 0x3f800000#32, .twoSum 65 68, .add 70 67, .add 69 71, .sub 72 69, .sub 71 73]

theorem tail_run (x0 x1 : W) : tail ⟨x0, x1⟩ =
    ⟨get (run tailOps [x0, x1]) 72, get (run tailOps [x0, x1]) 74⟩ := by
  have s := steps_run (p := tailOps) (l := [x0, x1])
    (by rw [show [x0, x1].length = 2 from rfl]; decide)
  have c := consts_run (p := tailOps) (l := [x0, x1])
  have old (i : Nat) (lt : i < 2) : get [x0, x1] i = get (run tailOps [x0, x1]) i :=
    (get_run tailOps (l := [x0, x1]) lt).symm
  have h0 : x0 = get (run tailOps [x0, x1]) 0 := old 0 (by decide)
  have h1 : x1 = get (run tailOps [x0, x1]) 1 := old 1 (by decide)
  clear old
  rw [show [x0, x1].length = 2 from rfl] at s c
  generalize run tailOps [x0, x1] = R at *
  subst h0 h1
  simp only [tailOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [tailOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [tail, asif_df_add, asif_df_add_f, asif_df_mul, asif_df_fast2sum, asif_df_2prod, s]

/-! The bounds, in units of `2^-160`. -/

def zHi : Range := (0, 257*2^146)
def zLo : Range := (0, 257*2^122)
def rHi : Range := (2^160, 2^153)
def rLo : Range := (0, 261*2^128)
def rErr : Range := (0, 4700*2^103)

theorem tail_check : analyze cut tailOps [zHi, zLo]
    [(v 72, rHi), (v 74, rLo), (.sub (pair 72 74) (.poly atanHalf (pair 0 1)), rErr),
      (v 69, rHi), (v 71, rLo)] = true := by decide +kernel

theorem tail_last (l : List W) (hl : l.length = 2) :
    get (run tailOps l) 72 = fadd (get (run tailOps l) 69) (get (run tailOps l) 71) ∧
    get (run tailOps l) 74 = fsub (get (run tailOps l) 71)
      (fsub (get (run tailOps l) 72) (get (run tailOps l) 69)) ∧
    get (run tailOps l) 73 = fsub (get (run tailOps l) 72) (get (run tailOps l) 69) := by
  have s := steps_run (p := tailOps) (l := l) (by rw [hl]; decide)
  rw [hl] at s
  generalize run tailOps l = R at *
  simp only [tailOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s
  refine ⟨?_, ?_, ?_⟩ <;> simp only [s]

/-- **The error of `tail`** is at most `4700/2^57`, and its result is normalized. -/
theorem tail_near {q : DF} (hq : Fits q zHi zLo) :
    finite (tail q).hi ∧ finite (tail q).lo ∧ fadd (tail q).hi (tail q).lo = (tail q).hi ∧
      Within (sum (tail q) - horner atanHalf (sum q)) (4700/2^57) := by
  obtain ⟨x0, x1⟩ := q
  have a := analyze_sound tail_check (ws := [x0, x1])
    (finite_get (by simp [hq.fh, hq.fl])) ⟨hq.hi, hq.lo, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run tailOps [x0, x1]) 0 = x0 := old2 _ 0 (by decide)
  have g1 : get (run tailOps [x0, x1]) 1 = x1 := old2 _ 1 (by decide)
  have z := tail_last [x0, x1] rfl
  have eq := tail_run x0 x1
  generalize run tailOps [x0, x1] = R at *
  rw [g0, g1] at a
  obtain ⟨fin, -, -, e, a69, a71, -⟩ := a
  rw [eq]
  refine ⟨fin 72, fin 74, normal_of_regs fin z.1 z.2.1 z.2.2 a69 a71 (by decide +kernel), ?_⟩
  have e := in_within0 e
  exact e.mono (by decide +kernel)

end AsIf.AtOver
