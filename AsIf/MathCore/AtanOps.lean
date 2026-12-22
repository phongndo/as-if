import AsIf.MathCore.SincosOps

/-!
The arctangent core of `atanf`, `atanpif` and `asif_atan_pos_df` in stages. For a pair `t` in `[0, 1]`
and the integer `k` nearest to `8*t`, it computes `u = (t - k/8)/(1 + t*k/8)`, the arctangent of `u`
from its series, and adds the table entry for the arctangent of `k/8`.
-/

namespace AsIf.Atan
open MathCore Program EFT.Lane Sincos

/-- The integer nearest to `8*h`, kept between 0 and 8. -/
def index (h : W) : W :=
  let k := toInt (rintf (fmul h 0x41000000#32))
  let k := cond (BitVec.slt k 0#32) 0#32 k
  cond (BitVec.slt 8#32 k) 8#32 k

/-- `k/8`. -/
def node (k : W) : W := fmul (ofInt k) 0x3e000000#32

def num (t : DF) (c : W) : DF := asif_df_add_f t (fneg c)
def den (t : DF) (c : W) : DF := asif_df_add_f (asif_df_mul_f t c) 0x3f800000#32
def entry (k : W) : DF := ⟨at1 ASIF_ATAN8_HI k, at1 ASIF_ATAN8_LO k⟩

/-- The arctangent of `u`, from `q = u^2`. -/
def series (u q : DF) : DF :=
  let pt := fmaf q.hi 0x3d9d89d9#32 0xbdba2e8c#32
  let pt := fmaf q.hi pt 0x3de38e39#32
  let p := asif_df_add_f ⟨0xbe124925#32, 0x31db6db7#32⟩ (fmul q.hi pt)
  let p := asif_df_add ⟨0x3e4ccccd#32, 0xb14ccccd#32⟩ (asif_df_mul p q)
  let p := asif_df_add ⟨0xbeaaaaab#32, 0x322aaaab#32⟩ (asif_df_mul p q)
  asif_df_add u (asif_df_mul (asif_df_mul u q) p)

/-- The core after the choice of `k`. -/
def coreAt (t : DF) (k : W) : DF :=
  let u := cond (k == 0#32) t (asif_df_div (num t (node k)) (den t (node k)))
  cond (k == 0#32) (series u (square u)) (asif_df_add (entry k) (series u (square u)))

/-- The arctangent of a pair in `[0, 1]`. -/
def core (t : DF) : DF := coreAt t (index t.hi)

/-- `π/2 - a`. -/
def complement (a : DF) : DF := asif_df_add ⟨0x3fc90fdb#32, 0xb33bbd2e#32⟩ (negate a)

/-- `1/x`. -/
def inverse (x : W) : DF := asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨x, 0#32⟩

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg rintf toInt ofInt asif_df_add asif_df_add_f
  asif_df_mul asif_df_mul_f asif_df_div in
theorem pos_eq (x : W) : asif_atan_pos_df x =
    cond (flt 0x3f800000#32 x) (complement (core (inverse x))) (core ⟨x, 0#32⟩) := by
  unfold asif_atan_pos_df
  dsimp only
  cases flt 0x3f800000#32 x with
  | true =>
    change complement (coreAt (inverse x) (index (inverse x).hi)) = _
    rfl
  | false =>
    change coreAt ⟨x, 0#32⟩ (index x) = _
    rfl

/-! The operations. Inputs come first: the two parts of each argument, in order. -/

/-- `t - c` for `t` in registers 0, 1 and `-c` in register 2. -/
def numOps : List Op := [
  .twoSum 0 2, .add 4 1, .add 3 5, .sub 6 3, .sub 5 7]

/-- `t*c + 1` for `t` in registers 0, 1 and `c` in register 2. -/
def denOps : List Op := [
  .mul 0 2, .neg 3, .fused 0 2 4, .fused 1 2 5, .add 3 6, .sub 7 3, .sub 6 8,
  .const 0x3f800000#32, .twoSum 7 10, .add 12 9, .add 11 13, .sub 14 11, .sub 13 15]

/-- The arctangent of `u` in registers 0, 1, from `u^2` in registers 2, 3. -/
def seriesOps : List Op := [
  .const 0x3d9d89d9#32, .const 0xbdba2e8c#32, .const 0x3de38e39#32, .fused 2 4 5, .fused 2 7 6,
  .const 0xbe124925#32, .const 0x31db6db7#32, .const 0x3e4ccccd#32, .const 0xb14ccccd#32,
  .const 0xbeaaaaab#32, .const 0x322aaaab#32, .mul 2 8, .twoSum 9 15, .add 17 10, .add 16 18,
  .sub 19 16, .sub 18 20, .mul 19 2, .neg 22, .fused 19 2 23, .fused 21 2 24, .fused 19 3 25,
  .add 22 26, .sub 27 22, .sub 26 28, .twoSum 11 27, .twoSum 12 29, .add 31 32, .add 30 34,
  .sub 35 30, .sub 34 36, .add 37 33, .add 35 38, .sub 39 35, .sub 38 40, .mul 39 2, .neg 42,
  .fused 39 2 43, .fused 41 2 44, .fused 39 3 45, .add 42 46, .sub 47 42, .sub 46 48,
  .twoSum 13 47, .twoSum 14 49, .add 51 52, .add 50 54, .sub 55 50, .sub 54 56, .add 57 53,
  .add 55 58, .sub 59 55, .sub 58 60, .mul 0 2, .neg 62, .fused 0 2 63, .fused 1 2 64,
  .fused 0 3 65, .add 62 66, .sub 67 62, .sub 66 68, .mul 67 59, .neg 70, .fused 67 59 71,
  .fused 69 59 72, .fused 67 61 73, .add 70 74, .sub 75 70, .sub 74 76, .twoSum 0 75,
  .twoSum 1 77, .add 79 80, .add 78 82, .sub 83 78, .sub 82 84, .add 85 81, .add 83 86,
  .sub 87 83, .sub 86 88]

/-! The C expressions compute these registers. -/

theorem num_run (x0 x1 x2 : W) : asif_df_add_f ⟨x0, x1⟩ x2 =
    ⟨get (run numOps [x0, x1, x2]) 6, get (run numOps [x0, x1, x2]) 8⟩ := by
  have s := steps_run (p := numOps) (l := [x0, x1, x2])
    (by rw [show [x0, x1, x2].length = 3 from rfl]; decide)
  have old (i : Nat) (lt : i < 3) : get [x0, x1, x2] i = get (run numOps [x0, x1, x2]) i :=
    (get_run numOps (l := [x0, x1, x2]) lt).symm
  have h0 : x0 = get (run numOps [x0, x1, x2]) 0 := old 0 (by decide)
  have h1 : x1 = get (run numOps [x0, x1, x2]) 1 := old 1 (by decide)
  have h2 : x2 = get (run numOps [x0, x1, x2]) 2 := old 2 (by decide)
  clear old
  rw [show [x0, x1, x2].length = 3 from rfl] at s
  generalize run numOps [x0, x1, x2] = R at *
  subst h0 h1 h2
  simp only [numOps, Steps, Step, width, Nat.reduceAdd, and_true] at s
  simp only [asif_df_add_f, asif_df_fast2sum, s]

theorem den_run (x0 x1 x2 : W) : den ⟨x0, x1⟩ x2 =
    ⟨get (run denOps [x0, x1, x2]) 14, get (run denOps [x0, x1, x2]) 16⟩ := by
  have s := steps_run (p := denOps) (l := [x0, x1, x2])
    (by rw [show [x0, x1, x2].length = 3 from rfl]; decide)
  have c := consts_run (p := denOps) (l := [x0, x1, x2])
  have old (i : Nat) (lt : i < 3) : get [x0, x1, x2] i = get (run denOps [x0, x1, x2]) i :=
    (get_run denOps (l := [x0, x1, x2]) lt).symm
  have h0 : x0 = get (run denOps [x0, x1, x2]) 0 := old 0 (by decide)
  have h1 : x1 = get (run denOps [x0, x1, x2]) 1 := old 1 (by decide)
  have h2 : x2 = get (run denOps [x0, x1, x2]) 2 := old 2 (by decide)
  clear old
  rw [show [x0, x1, x2].length = 3 from rfl] at s c
  generalize run denOps [x0, x1, x2] = R at *
  subst h0 h1 h2
  simp only [denOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [denOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [den, asif_df_add_f, asif_df_mul_f, asif_df_fast2sum, asif_df_2prod, s]

theorem series_run (x0 x1 x2 x3 : W) : series ⟨x0, x1⟩ ⟨x2, x3⟩ =
    ⟨get (run seriesOps [x0, x1, x2, x3]) 87, get (run seriesOps [x0, x1, x2, x3]) 89⟩ := by
  have s := steps_run (p := seriesOps) (l := [x0, x1, x2, x3])
    (by rw [show [x0, x1, x2, x3].length = 4 from rfl]; decide)
  have c := consts_run (p := seriesOps) (l := [x0, x1, x2, x3])
  have old (i : Nat) (lt : i < 4) : get [x0, x1, x2, x3] i = get (run seriesOps [x0, x1, x2, x3]) i :=
    (get_run seriesOps (l := [x0, x1, x2, x3]) lt).symm
  have h0 : x0 = get (run seriesOps [x0, x1, x2, x3]) 0 := old 0 (by decide)
  have h1 : x1 = get (run seriesOps [x0, x1, x2, x3]) 1 := old 1 (by decide)
  have h2 : x2 = get (run seriesOps [x0, x1, x2, x3]) 2 := old 2 (by decide)
  have h3 : x3 = get (run seriesOps [x0, x1, x2, x3]) 3 := old 3 (by decide)
  clear old
  rw [show [x0, x1, x2, x3].length = 4 from rfl] at s c
  generalize run seriesOps [x0, x1, x2, x3] = R at *
  subst h0 h1 h2 h3
  simp only [seriesOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [seriesOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [series, asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, s]

end AsIf.Atan
