import AsIf.MathCore.LogfExact
import AsIf.MathCore.Log2Link

/-!
The arithmetic of `log10f`. The reduction and the polynomial are those of `log2f`. The program `tail` adds the
table entry and the exponent and multiplies the sum by `log10 2`.
-/

namespace AsIf.Log10
open Real32 Model Model.Model MathCore Program EFT.Lane LogTools

set_option maxRecDepth 100000
set_option Elab.async false

/-- `log10 2`, in units of `2^-100`. -/
def lg2 : Int := 381600854690147056244358827360

/-- Registers 0 to 4 hold the polynomial, the table entry and the exponent, 30 and 32 the result. -/
def tail : List Op := [
  .twoSum 2 0, .twoSum 3 1, .add 6 7, .add 5 9, .sub 10 5, .sub 9 11,        -- 5
  .add 12 8, .add 10 13, .sub 14 10, .sub 13 15, .twoSum 14 4,               -- 13
  .add 18 16, .add 17 19, .sub 20 17, .sub 19 21,                            -- 19
  .const 0x3e9a209b#32, .const 0xb2760860#32, .mul 20 23, .neg 25,           -- 23
  .fused 20 23 26, .fused 22 23 27, .fused 20 24 28, .add 25 29,             -- 27
  .sub 30 25, .sub 29 31]                                                    -- 31

/-- `tail` with its exact residuals, for a sum that is not small. -/
def tailM : List Macro := [
  .op (.twoSum 2 0), .op (.twoSum 3 1), .op (.add 6 7), .op (.add 5 9), .op (.sub 10 5), .op (.sub 9 11),
  .op (.add 12 8), .op (.add 10 13), .op (.sub 14 10), .op (.sub 13 15), .op (.twoSum 14 4),
  .op (.add 18 16), .fast 17 19,
  .op (.const 0x3e9a209b#32), .op (.const 0xb2760860#32), .prod 20 23,
  .op (.fused 22 23 27), .op (.fused 20 24 28), .fast 25 29]

theorem tail_macros : expand 5 tailM = tail := rfl

noncomputable def tailOk (T gap : Nat) (ms : List Model) : Bool :=
  gapOk T gap ms 30 32 (((((at' ms 0).add (at' ms 1)).add ((at' ms 2).add (at' ms 3))).add (at' ms 4)).mul T
    (Model.const (lg2*2^60)))

/-- The table entry has a high word within `x.2` of `x.1`. -/
def wide (e : Int) (x : Int × Nat) : List (Int × Nat) :=
  [(0, 61*2^148), (0, 2^130), x, (0, 2^135), (e*2^160, 0)]

/-- The table entries that occur with the exponent `e`, and the program with or without exact residuals.
The sum is small in cell 0 for `e = 0`, and in the cells 63 and 64 for `e = -1`. -/
def forms (e : Int) : List (List Macro × Int × Nat) :=
  if e = 0 then [(tail.map .op, 0, 0), (tailM, 51*2^160/100, 49*2^160/100+1)] else
  if e = -1 then [(tailM, 49*2^160/100, 49*2^160/100), (tail.map .op, 98*2^160/100, 2*2^160/100+1)] else
    [(tailM, 2^159, 2^159)]

theorem forms_expand {e : Int} {x : List Macro × Int × Nat} (h : x ∈ forms e) : expand 5 x.1 = tail := by
  unfold forms at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; rfl

/-- One more than the largest size of `T+e` for `0 ≤ T ≤ 1`. -/
def reach (e : Int) : Nat := if 0 ≤ e then e.toNat+2 else (1-e).toNat

/-- The error of `tail` for the exponent `e`, in units of `2^-160`. -/
def gap (e : Int) : Nat := reach e*(3*2^112) + 2^113

/-- The analysis for one exponent. -/
noncomputable def tailFine (e : Int) : Bool :=
  (forms e).all fun x => analyzeM (2^90) x.1 (wide e x.2) (tailOk (2^90) (gap e))

theorem tail_part0 : ((List.range 40).all fun i => tailFine (-149+i)) = true := by decide +kernel
theorem tail_part1 : ((List.range 40).all fun i => tailFine (-109+i)) = true := by decide +kernel
theorem tail_part2 : ((List.range 40).all fun i => tailFine (-69+i)) = true := by decide +kernel
theorem tail_part3 : ((List.range 40).all fun i => tailFine (-29+i)) = true := by decide +kernel
theorem tail_part4 : ((List.range 40).all fun i => tailFine (11+i)) = true := by decide +kernel
theorem tail_part5 : ((List.range 40).all fun i => tailFine (51+i)) = true := by decide +kernel
theorem tail_part6 : ((List.range 40).all fun i => tailFine (91+i)) = true := by decide +kernel

theorem tail_analysis {e : Int} (lo : -149 ≤ e) (hi : e < 128) : tailFine e = true := by
  have go {c : Int} (h : ((List.range 40).all fun i => tailFine (c+i)) = true) (a : c ≤ e) (b : e < c+40) :
      tailFine e = true := by
    have := List.all_eq_true.mp h (e-c).toNat (List.mem_range.mpr (by omega))
    rwa [show c + ((e-c).toNat : Int) = e by omega] at this
  by_cases h0 : e < -109
  · exact go tail_part0 (by omega) (by omega)
  by_cases h1 : e < -69
  · exact go tail_part1 (by omega) (by omega)
  by_cases h2 : e < -29
  · exact go tail_part2 (by omega) (by omega)
  by_cases h3 : e < 11
  · exact go tail_part3 (by omega) (by omega)
  by_cases h4 : e < 51
  · exact go tail_part4 (by omega) (by omega)
  by_cases h5 : e < 91
  · exact go tail_part5 (by omega) (by omega)
  exact go tail_part6 (by omega) (by omega)

theorem tail_near {a b c d w : W} {e : Int} (lo : -149 ≤ e) (hi : e < 128) {x : List Macro × Int × Nat}
    (hx : x ∈ forms e) (h : Inside [a, b, c, d, w] (wide e x.2)) :
    let R := run tail [a, b, c, d, w]
    finite (get R 30) ∧ finite (get R 32) ∧
      Within ((rv (get R 30) + rv (get R 32) - (((rv a + rv b) + (rv c + rv d)) + rv w)*((lg2:Rat)/2^100))*unit)
        (gap e) := by
  have ok := List.all_eq_true.mp (tail_analysis lo hi) x hx
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyzeM_sound ok (show 5 ≤ 128 by decide) h
  rw [show (wide e x.2).length = 5 from rfl, forms_expand hx] at f
  have old (k : Nat) (lt : k < 5) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  have h4 := old 4 (by decide)
  clear old
  rw [get_run tail (by simp)] at h0 h1 h2 h3 h4
  have l2 := const_sound (ρ := ρ) (lg2*2^60)
  rw [show ((lg2*2^60 : Int) : Rat)/unit = (lg2:Rat)/2^100 by decide +kernel] at l2
  exact ⟨(f.2 30).1, (f.2 32).1, gap_sound bd f (mul_sound bd _ (Model.add_sound (Model.add_sound
    (Model.add_sound h0 h1) (Model.add_sound h2 h3)) h4) l2) ok⟩

/-- The table entry, the exponent and the factor, as in the C function. -/
def tailC (p L : DF) (e : W) : DF := asif_df_mul (Log2.tailC p L e) (DF.mk 0x3e9a209b#32 0xb2760860#32)

theorem tail_eq (p L : DF) (e : W) :
    tailC p L e = ⟨get (run tail [p.hi, p.lo, L.hi, L.lo, e]) 30,
      get (run tail [p.hi, p.lo, L.hi, L.lo, e]) 32⟩ := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := L
  unfold tailC Log2.tailC
  dsimp only
  have h := steps_run (p := tail) (l := [a, b, c, d, e])
    (by rw [show [a, b, c, d, e].length = 5 from rfl]; decide)
  have old (i : Nat) (lt : i < 5) : get [a, b, c, d, e] i = get (run tail [a, b, c, d, e]) i :=
    (get_run tail (l := [a, b, c, d, e]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  have h2 : c = _ := old 2 (by decide)
  have h3 : d = _ := old 3 (by decide)
  have h4 : e = _ := old 4 (by decide)
  have k := consts_run (p := tail) (l := [a, b, c, d, e])
  rw [show [a, b, c, d, e].length = 5 from rfl] at h k
  clear old
  generalize run tail [a, b, c, d, e] = R at *
  subst h0 h1 h2 h3 h4
  simp only [tail, Consts, width, Nat.reduceAdd, and_true] at k
  simp only [tail, Steps, Step, width, Nat.reduceAdd, and_true, true_and, k] at h
  simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

end AsIf.Log10
