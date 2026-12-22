import AsIf.MathCore.LogfCore
import AsIf.MathCore.Log2Near

/-! The C definition of `logf` computes the registers of `body` and `tail`, and what the error
analysis says about them. -/

namespace AsIf.Logf
open Real32 Model Model.Model MathCore Program EFT.Lane LogTools

set_option maxRecDepth 10000
set_option Elab.async false

/-- The polynomial, as in the C function. -/
def bodyC (z : DF) : DF :=
  let zh : W := z.hi
  let pt : W := (fmaf zh 0x3de38e39#32 0xbe000000#32)
  let pt := (fmaf zh pt 0x3e124925#32)
  let pt := (fmaf zh pt 0xbe2aaaab#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (fmul zh pt))
  let p := (asif_df_add (DF.mk 0xbe800000#32 0x00000000#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0xbf000000#32 0x00000000#32) (asif_df_mul p z))
  asif_df_add z (asif_df_mul p (asif_df_mul z z))

/-- The table entry and the exponent, as in the C function. -/
def tailC (p T : DF) (e : W) : DF :=
  let e_plus_T : DF := (asif_df_add_f T e)
  let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
  asif_df_add_f (asif_df_add (asif_df_mul e_plus_T ln2) p) (fmul e_plus_T.hi 0xa4ca86c4#32)

theorem body_eq (z : DF) :
    bodyC z = ⟨get (run body [z.hi, z.lo]) 108, get (run body [z.hi, z.lo]) 110⟩ := by
  obtain ⟨a, b⟩ := z
  unfold bodyC
  dsimp only
  have h := steps_run (p := body) (l := [a, b]) (by rw [show [a, b].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [a, b] i = get (run body [a, b]) i :=
    (get_run body (l := [a, b]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := body) (l := [a, b])
  rw [show [a, b].length = 2 from rfl] at h c
  generalize run body [a, b] = R at *
  subst h0 h1
  simp only [body, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [body, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

theorem tail_eq (p T : DF) (e : W) :
    tailC p T e = ⟨get (run tail [p.hi, p.lo, T.hi, T.lo, e]) 38,
      get (run tail [p.hi, p.lo, T.hi, T.lo, e]) 40⟩ := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := T
  unfold tailC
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

/-! Error bounds, in units of `2^-160`. -/

/-- One more than the largest size of `T+e` for `0 ≤ T ≤ 1`. -/
def reach (e : Int) : Nat := if 0 ≤ e then e.toNat+2 else (1-e).toNat

/-- The error of `tail` for the exponent `e`. -/
def gap (e : Int) : Nat := reach e*(15*2^111)

theorem body_analysis : analyze (2^90) body small (bodyOk (2^90) (2^109)) = true := by decide +kernel

/-- The analysis for one exponent. -/
noncomputable def tailFine (e : Int) : Bool := analyzeM (2^90) tailM (wide e) (tailOk (2^90) (gap e))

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

theorem body_near {a b : W} (h : Inside [a, b] small) :
    let R := run body [a, b]
    finite (get R 108) ∧ finite (get R 110) ∧ Within (rv (get R 108)*unit) (78*2^147 : Nat) ∧
      Within (rv (get R 110)*unit) (2^130 : Nat) ∧
      Within ((rv (get R 108) + rv (get R 110) - series coeffs (rv a + rv b))*unit) (2^109 : Nat) := by
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound body_analysis (by decide) h
  simp only [bodyOk, Bool.and_eq_true] at ok
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run body (by simp)] at a0 b0
  exact ⟨(f.2 108).1, (f.2 110).1, reg_bound bd f ok.1.1, reg_bound bd f ok.1.2,
    gap_sound bd f (horner_sound bd _ (Model.add_sound a0 b0) coeffs) ok.2⟩

theorem tail_near {a b c d w : W} {e : Int} (lo : -149 ≤ e) (hi : e < 128) (h : Inside [a, b, c, d, w] (wide e)) :
    let R := run tail [a, b, c, d, w]
    finite (get R 38) ∧ finite (get R 40) ∧
      Within ((rv (get R 38) + rv (get R 40) - ((rv a + rv b) + ((rv c + rv d) + rv w)*((ln2:Rat)/2^100)))*unit)
        (gap e) := by
  have ok := tail_analysis lo hi
  unfold tailFine at ok
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyzeM_sound ok (show 5 ≤ 128 by decide) h
  rw [show (wide e).length = 5 from rfl, tail_macros] at f
  have old (k : Nat) (lt : k < 5) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  have h4 := old 4 (by decide)
  clear old
  rw [get_run tail (by simp)] at h0 h1 h2 h3 h4
  have l2 := const_sound (ρ := ρ) (ln2*2^60)
  rw [show ((ln2*2^60 : Int) : Rat)/unit = (ln2:Rat)/2^100 by decide +kernel] at l2
  exact ⟨(f.2 38).1, (f.2 40).1, gap_sound bd f (Model.add_sound (Model.add_sound h0 h1)
    (mul_sound bd _ (Model.add_sound (Model.add_sound h2 h3) h4) l2)) ok⟩

end AsIf.Logf
