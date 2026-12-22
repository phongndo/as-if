import AsIf.MathCore.SincosCore
import AsIf.MathCore.SincosGrid

/-!
The argument `r = π*t` of the core in `sinpif`, `cospif` and `tanpif`, as a pair. `sinpif` uses
three words of `π`, the others two.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane Real32 Model

/-- `π*t`, from three words of `π` or from two. -/
def argOf (three : Bool) (t : W) : DF :=
  let r := asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ t
  cond three (asif_df_add_f r (fmul t 0xa7772ced#32)) r

/-- Register 0 holds `t`. -/
def argOps2 : List Op := [
  .const 0x40490fdb#32, .const 0xb3bbbd2e#32, .mul 1 0, .neg 3, .fused 1 0 4, .fused 2 0 5,
  .add 3 6, .sub 7 3, .sub 6 8]

def argOps3 : List Op := argOps2 ++ [
  .const 0xa7772ced#32, .mul 0 10, .twoSum 7 11, .add 13 9, .add 12 14, .sub 15 12, .sub 14 16]

theorem arg2_run (t : W) : argOf false t =
      ⟨get (run argOps2 [t]) 7, get (run argOps2 [t]) 9⟩ ∧
    get (run argOps2 [t]) 7 = fadd (get (run argOps2 [t]) 3) (get (run argOps2 [t]) 6) ∧
    get (run argOps2 [t]) 8 = fsub (get (run argOps2 [t]) 7) (get (run argOps2 [t]) 3) ∧
    get (run argOps2 [t]) 9 = fsub (get (run argOps2 [t]) 6) (get (run argOps2 [t]) 8) := by
  have s := steps_run (p := argOps2) (l := [t]) (by rw [show [t].length = 1 from rfl]; decide)
  have c := consts_run (p := argOps2) (l := [t])
  have h0 : t = get (run argOps2 [t]) 0 := (get_run argOps2 (l := [t]) (Nat.zero_lt_one)).symm
  rw [show [t].length = 1 from rfl] at s c
  generalize run argOps2 [t] = R at *
  subst h0
  simp only [argOps2, Consts, Nat.reduceAdd, and_true] at c
  simp only [argOps2, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [argOf, Bool.cond_false, asif_df_mul_f, asif_df_fast2sum, asif_df_2prod, s]

theorem arg3_run (t : W) : argOf true t =
      ⟨get (run argOps3 [t]) 15, get (run argOps3 [t]) 17⟩ ∧
    get (run argOps3 [t]) 15 = fadd (get (run argOps3 [t]) 12) (get (run argOps3 [t]) 14) ∧
    get (run argOps3 [t]) 16 = fsub (get (run argOps3 [t]) 15) (get (run argOps3 [t]) 12) ∧
    get (run argOps3 [t]) 17 = fsub (get (run argOps3 [t]) 14) (get (run argOps3 [t]) 16) := by
  have s := steps_run (p := argOps3) (l := [t]) (by rw [show [t].length = 1 from rfl]; decide)
  have c := consts_run (p := argOps3) (l := [t])
  have h0 : t = get (run argOps3 [t]) 0 := (get_run argOps3 (l := [t]) (Nat.zero_lt_one)).symm
  rw [show [t].length = 1 from rfl] at s c
  generalize run argOps3 [t] = R at *
  subst h0
  simp only [argOps3, argOps2, List.cons_append, List.nil_append, Consts, width, Nat.reduceAdd,
    and_true] at c
  simp only [argOps3, argOps2, List.cons_append, List.nil_append, Steps, Step, width,
    Nat.reduceAdd, and_true, true_and, c] at s
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [argOf, Bool.cond_true, asif_df_mul_f, asif_df_add_f, asif_df_fast2sum,
      asif_df_2prod, s]

/-- `π`, in units of `2^-160`. -/
def piInt : Int := 4591442807048218921384805199743311128454155024418
def piRat : Rat := (piInt : Rat)/unit

/-! ### The range of a run -/

namespace Run

/-- The largest input. -/
def top (u : Run) : Nat := (u.m1 - 1)*2^(160-u.g)

/-- The smallest input that is not zero. -/
def first (u : Run) : Nat := max u.m0 1

/-- The inputs `|t|`, and `π*|t|` with room for a rounding. -/
def mid (u : Run) : Int := ((u.first + u.m1 - 1)*2^(159-u.g) : Nat)
def rad (u : Run) : Nat := (u.m1 - 1 - u.first)*2^(159-u.g)
def piMid (u : Run) : Int := piInt*u.mid/2^160
def piRad (u : Run) : Nat := piInt.toNat*u.rad/2^160 + u.top/2^21

/-- The error of the product with `π`. -/
def argErr (u : Run) : Nat := 75*u.top/2^49 + 1
def low (u : Run) : Range := (0, u.top/2^21)

/-- The error of the core. -/
def coreErr (u : Run) : Nat :=
  let x := u.piMid.toNat + u.piRad
  if u.cos then 29*2^112 else
    if 41*x ≤ 2^160 then 5*x/2^44+1 else 27*(x+2^157)/2^48+1

def cut (u : Run) : Nat := 2^(144-2*u.g)

abbrev product (i j : Nat) : Ex := .sub (pair i j) (.mul (.const piInt) (v 0))

noncomputable def argCheck2 (s : Int) (u : Run) : Bool :=
  analyze u.cut argOps2 [(s*u.mid, u.rad)]
    [(product 7 9, (0, u.argErr)), (v 7, (s*u.piMid, u.piRad)), (v 3, (s*u.piMid, u.piRad)),
      (v 6, u.low)]

noncomputable def argCheck3 (s : Int) (u : Run) : Bool :=
  analyze u.cut argOps3 [(s*u.mid, u.rad)]
    [(product 15 17, (0, u.argErr)), (v 15, (s*u.piMid, u.piRad)), (v 12, (s*u.piMid, u.piRad)),
      (v 14, u.low)]

/-- The error of the result against the polynomial in `t`, with room for `2^-80`. Variables:
`|t|`, and the errors of the product and the core. -/
noncomputable def total (u : Run) : Bool :=
  relate u.cut [(u.mid, u.rad), (0, u.argErr), (0, u.coreErr)]
    [(.sub (.add (.poly (if u.cos then cosCoeffs else sinCoeffs)
        (.add (.mul (.const piInt) (v 0)) (v 1))) (v 2)) (.poly (piPoly u.cos) (v 0)),
      (0, u.d*2^(160-u.e) - 2^81))]

/-- The conditions of the core, and the shape of the run. -/
def shape (u : Run) : Bool :=
  decide (2^120 + u.piRad ≤ u.piMid.toNat) && decide (u.piMid.toNat + u.piRad ≤ 51*2^154) &&
    decide (u.piRad + u.top/2^21 < u.piMid.toNat) && decide (2^81 < u.d*2^(160-u.e)) &&
    decide (u.g ≤ 48) && decide (u.e ≤ 160) && decide (u.m1 ≤ u.m0 + u.blocks*2^u.k) &&
    decide (71 + u.h ≤ 200) && decide (u.m0 < u.m1)

noncomputable def rangeCheck (u : Run) : Bool :=
  argCheck2 1 u && argCheck2 (-1) u && argCheck3 1 u && argCheck3 (-1) u && total u && shape u

end Run
end AsIf.Sincos
