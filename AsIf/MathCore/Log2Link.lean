import AsIf.MathCore.Log2Core

/-! The C definition of `log2f` computes the registers of `body` and `tail`, and what the error
analysis says about them. -/

namespace AsIf.Log2
open Real32 Model Model.Model MathCore Program EFT.Lane LogTools

set_option maxRecDepth 10000

/-- The polynomial, as in the C function. -/
def bodyC (z : DF) : DF :=
  let zh : W := z.hi
  let p_tail : W := (fmaf zh 0x3e530bb1#32 0xbe76384f#32)
  let p : DF := (asif_df_add_f (DF.mk 0x3e93bb63#32 0xb2710640#32) (fmul zh p_tail))
  let p := (asif_df_add (DF.mk 0xbeb8aa3b#32 0xb1a57060#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0x3ef6384f#32 0xb1717f01#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0xbf38aa3b#32 0xb2257060#32) (asif_df_mul p z))
  let p := (asif_df_add (DF.mk 0x3fb8aa3b#32 0x32a57060#32) (asif_df_mul p z))
  asif_df_mul p z

/-- The table entry and the exponent, as in the C function. -/
def tailC (p L : DF) (e : W) : DF := asif_df_add_f (asif_df_add L p) e

theorem body_eq (z : DF) :
    bodyC z = ⟨get (run body [z.hi, z.lo]) 107, get (run body [z.hi, z.lo]) 109⟩ := by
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

theorem tail_eq (p L : DF) (e : W) :
    tailC p L e = ⟨get (run tail [p.hi, p.lo, L.hi, L.lo, e]) 20,
      get (run tail [p.hi, p.lo, L.hi, L.lo, e]) 22⟩ := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := L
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
  rw [show [a, b, c, d, e].length = 5 from rfl] at h
  clear old
  generalize run tail [a, b, c, d, e] = R at *
  subst h0 h1 h2 h3 h4
  simp only [tail, Steps, Step, width, Nat.reduceAdd, and_true] at h
  simp only [asif_df_add, asif_df_add_f, asif_df_fast2sum, h]

/-! Error bounds, in units of `2^-160`. -/

theorem body_analysis : analyze (2^90) body small (bodyOk (2^90) (3*2^109)) = true := by
  decide +kernel

/-- An exponent of a result in class `i`, up to its sign: 0 or -1 at first, then at most `2^i`. -/
def exponents (i : Nat) : List (Int × Nat) := if i = 0 then [(0, 0), (-2^160, 0)] else [(0, 2^(160+i))]

theorem tail_analysis : ((List.range 9).all fun i => (exponents i).all fun e =>
    analyze (2^90) tail (wide e.1 e.2) (tailOk (2^90) (gaps.getD i 0))) = true := by decide +kernel

theorem body_near {a b : W} (h : Inside [a, b] small) :
    let R := run body [a, b]
    finite (get R 107) ∧ finite (get R 109) ∧ Within (rv (get R 107)*unit) (61*2^148 : Nat) ∧
      Within (rv (get R 109)*unit) (2^130 : Nat) ∧
      Within ((rv (get R 107) + rv (get R 109) - series coeffs (rv a + rv b))*unit) (3*2^109 : Nat) := by
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound body_analysis (by decide) h
  simp only [bodyOk, Bool.and_eq_true] at ok
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run body (by simp)] at a0 b0
  exact ⟨(f.2 107).1, (f.2 109).1, reg_bound bd f ok.1.1, reg_bound bd f ok.1.2,
    gap_sound bd f (horner_sound bd _ (Model.add_sound a0 b0) coeffs) ok.2⟩

theorem tail_near {a b c d e : W} {i : Nat} (hi : i < 9) {x : Int × Nat} (hx : x ∈ exponents i)
    (h : Inside [a, b, c, d, e] (wide x.1 x.2)) :
    let R := run tail [a, b, c, d, e]
    finite (get R 20) ∧ finite (get R 22) ∧
      Within ((rv (get R 20) + rv (get R 22) - ((rv a + rv b) + (rv c + rv d) + rv e))*unit)
        (gaps.getD i 0) := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp tail_analysis i (List.mem_range.mpr hi)) x hx
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound ok (show 5 ≤ 128 by decide) h
  have old (k : Nat) (lt : k < 5) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  have h4 := old 4 (by decide)
  clear old
  rw [get_run tail (by simp)] at h0 h1 h2 h3 h4
  exact ⟨(f.2 20).1, (f.2 22).1, gap_sound bd f (Model.add_sound (Model.add_sound
    (Model.add_sound h0 h1) (Model.add_sound h2 h3)) h4) ok⟩

end AsIf.Log2
