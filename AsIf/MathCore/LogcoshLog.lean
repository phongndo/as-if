import AsIf.MathCore.LogcoshMain
import AsIf.MathCore.LogfLink
import AsIf.MathCore.TanhfTail

/-!
The logarithm that `as_if_logcoshf_cr` uses, `asif_lgamma_log1p_df`: the error of its two polynomials, of its table and of
the last sum. The unit of the errors is `2^-160`.
-/

namespace AsIf.Logcosh
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Hyp
open AsIf.Logf (small)

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 500

/-- The operations of `logBody`. The argument is in registers 0 and 1, the result in registers 53 and 55. -/
def bodyOps : List Op := [
  .const 0x3e124925#32, .const 0xbe2aaaab#32, .fused 0 2 3, .const 0x3e4ccccd#32, .fused 0 4 5,
  .const 0xbe800000#32, .fused 0 6 7, .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 0 8,
  .twoSum 9 11, .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .mul 15 0, .neg 18,
  .fused 15 0 19, .fused 17 0 20, .fused 15 1 21, .add 18 22, .sub 23 18, .sub 22 24,
  .const 0xbf000000#32, .twoSum 23 26, .add 28 25, .add 27 29, .sub 30 27, .sub 29 31, .mul 30 0,
  .neg 33, .fused 30 0 34, .fused 32 0 35, .fused 30 1 36, .add 33 37, .sub 38 33, .sub 37 39,
  .const 0x3f800000#32, .twoSum 38 41, .add 43 40, .add 42 44, .sub 45 42, .sub 44 46, .mul 45 0,
  .neg 48, .fused 45 0 49, .fused 47 0 50, .fused 45 1 51, .add 48 52, .sub 53 48, .sub 52 54]

/-- The operations of the last sum. Its arguments are in registers 0 to 3, the result in registers 13 and 15. -/
def sumOps : List Op := [
  .twoSum 0 2, .twoSum 1 3, .add 5 6, .add 4 8, .sub 9 4, .sub 8 10, .add 11 7, .add 9 12,
  .sub 13 9, .sub 12 14]

/-- The operations of `slope`. The argument is in registers 0 and 1, the result in registers 71 and 73. -/
def slopeOps : List Op := [
  .const 0x3e124925#32, .const 0xbe2aaaab#32, .fused 0 2 3, .const 0x3e4ccccd#32, .fused 0 4 5,
  .const 0x00000000#32, .mul 6 0, .neg 8, .fused 6 0 9, .fused 7 0 10, .add 8 11, .sub 12 8,
  .sub 11 13, .const 0xbe800000#32, .twoSum 12 15, .add 17 14, .add 16 18, .sub 19 16, .sub 18 20,
  .mul 19 0, .neg 22, .fused 19 0 23, .fused 21 0 24, .fused 19 1 25, .add 22 26, .sub 27 22,
  .sub 26 28, .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .twoSum 27 30, .twoSum 29 31,
  .add 33 34, .add 32 36, .sub 37 32, .sub 36 38, .add 39 35, .add 37 40, .sub 41 37, .sub 40 42,
  .mul 41 0, .neg 44, .fused 41 0 45, .fused 43 0 46, .fused 41 1 47, .add 44 48, .sub 49 44,
  .sub 48 50, .const 0xbf000000#32, .twoSum 49 52, .add 54 51, .add 53 55, .sub 56 53, .sub 55 57,
  .mul 56 0, .neg 59, .fused 56 0 60, .fused 58 0 61, .fused 56 1 62, .add 59 63, .sub 64 59,
  .sub 63 65, .const 0x3f800000#32, .twoSum 64 67, .add 69 66, .add 68 70, .sub 71 68, .sub 70 72]

theorem logBody_eq (z : DF) :
    logBody z = ⟨get (run bodyOps [z.hi, z.lo]) 53, get (run bodyOps [z.hi, z.lo]) 55⟩ := by
  obtain ⟨a, b⟩ := z
  unfold logBody
  rw [show fneg 0x3e2aaaab#32 = 0xbe2aaaab#32 by decide, show fneg 0x3e800000#32 = 0xbe800000#32 by decide,
    show fneg 0x3f000000#32 = 0xbf000000#32 by decide]
  dsimp only
  have h := steps_run (p := bodyOps) (l := [a, b]) (by rw [show [a, b].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [a, b] i = get (run bodyOps [a, b]) i := (get_run bodyOps (l := [a, b]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := bodyOps) (l := [a, b])
  rw [show [a, b].length = 2 from rfl] at h c
  generalize run bodyOps [a, b] = R at *
  subst h0 h1
  simp only [bodyOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [bodyOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

theorem slope_eq (z : DF) :
    slope z = ⟨get (run slopeOps [z.hi, z.lo]) 71, get (run slopeOps [z.hi, z.lo]) 73⟩ := by
  obtain ⟨a, b⟩ := z
  unfold slope
  rw [show fneg 0x3e2aaaab#32 = 0xbe2aaaab#32 by decide, show fneg 0x3e800000#32 = 0xbe800000#32 by decide,
    show fneg 0x3f000000#32 = 0xbf000000#32 by decide]
  dsimp only
  have h := steps_run (p := slopeOps) (l := [a, b]) (by rw [show [a, b].length = 2 from rfl]; decide)
  have old (i : Nat) (lt : i < 2) : get [a, b] i = get (run slopeOps [a, b]) i := (get_run slopeOps (l := [a, b]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  clear old
  have c := consts_run (p := slopeOps) (l := [a, b])
  rw [show [a, b].length = 2 from rfl] at h c
  generalize run slopeOps [a, b] = R at *
  subst h0 h1
  simp only [slopeOps, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_mul_f, asif_df_fast2sum, asif_df_2prod, h]

/-- The last step of the sum is a fast two-sum. -/
theorem sum_eq (x y : DF) : asif_df_add x y =
      ⟨get (run sumOps [x.hi, x.lo, y.hi, y.lo]) 13, get (run sumOps [x.hi, x.lo, y.hi, y.lo]) 15⟩ ∧
    asif_df_add x y = asif_df_fast2sum (get (run sumOps [x.hi, x.lo, y.hi, y.lo]) 9)
      (get (run sumOps [x.hi, x.lo, y.hi, y.lo]) 12) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  dsimp only
  have h := steps_run (p := sumOps) (l := [a, b, c, d]) (by rw [show [a, b, c, d].length = 4 from rfl]; decide)
  have old (i : Nat) (lt : i < 4) : get [a, b, c, d] i = get (run sumOps [a, b, c, d]) i :=
    (get_run sumOps (l := [a, b, c, d]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  have h2 : c = _ := old 2 (by decide)
  have h3 : d = _ := old 3 (by decide)
  clear old
  rw [show [a, b, c, d].length = 4 from rfl] at h
  generalize run sumOps [a, b, c, d] = R at *
  subst h0 h1 h2 h3
  simp only [sumOps, Steps, Step, width, Nat.reduceAdd, and_true] at h
  constructor <;> simp only [asif_df_add, asif_df_fast2sum, h]

/-! The polynomial for a reduced argument. -/

noncomputable def bodyOk (T gap : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 53).size (78*2^147) && Nat.ble (at' ms 55).size (2^130) &&
  gapOk T gap ms 53 55 (horner T ((at' ms 0).add (at' ms 1)) Logf.coeffs)

theorem body_analysis : analyze (2^90) bodyOps small (bodyOk (2^90) (5*2^108)) = true := by decide +kernel

theorem body_near {z : DF} (h : Inside [z.hi, z.lo] small) :
    finite (logBody z).hi ∧ finite (logBody z).lo ∧ Within (rv (logBody z).hi*unit) (78*2^147 : Nat) ∧
      Within (rv (logBody z).lo*unit) (2^130 : Nat) ∧
      Within ((rv (logBody z).hi + rv (logBody z).lo - LogTools.series Logf.coeffs (rv z.hi + rv z.lo))*unit) (5*2^108 : Nat) := by
  rw [logBody_eq]
  obtain ⟨a, b⟩ := z
  dsimp only at h ⊢
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound body_analysis (by decide) h
  simp only [bodyOk, Bool.and_eq_true] at ok
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run bodyOps (by simp)] at a0 b0
  exact ⟨(f.2 53).1, (f.2 55).1, reg_bound bd f ok.1.1, reg_bound bd f ok.1.2,
    gap_sound bd f (horner_sound bd _ (Model.add_sound a0 b0) Logf.coeffs) ok.2⟩

/-! The table. -/

/-- The sum of both words is within `10*2^108` of the logarithm. -/
def centerFine (j : Nat) (c : DF) : Bool :=
  decide (c.hi.toNat % F.sign < F.inf) && decide (c.lo.toNat % F.sign < F.inf) &&
    decide ((val c.hi*2^11 - 355*2^150).natAbs ≤ 355*2^150) && decide ((val c.lo*2^11 - 0).natAbs ≤ 2^135) &&
    decide (((val c.hi + val c.lo)*2^11 - Logf.centers.getD j 0*2^60).natAbs ≤ 10*2^108)

theorem centers_fine : ((List.range 65).all fun j => centerF j (centerFine j)) = true := by decide +kernel

theorem center_near {j : Nat} (h : j < 65) : (finite (center j).hi ∧ finite (center j).lo) ∧
    ((val (center j).hi*2^11 - 355*2^150).natAbs ≤ 355*2^150 ∧ (val (center j).lo*2^11 - 0).natAbs ≤ 2^135) ∧
    ((val (center j).hi + val (center j).lo)*2^11 - Logf.centers.getD j 0*2^60).natAbs ≤ 10*2^108 := by
  have := List.all_eq_true.mp centers_fine j (List.mem_range.mpr h)
  rw [centerF_eq] at this
  simp only [centerFine, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨⟨this.1.1.1.1, this.1.1.1.2⟩, ⟨this.1.1.2, this.1.2⟩, this.2⟩

/-! The last sum. -/

noncomputable def sumOk (gap : Nat) (ms : List Model) : Bool :=
  gapOk (2^90) gap ms 13 15 (((at' ms 0).add (at' ms 1)).add ((at' ms 2).add (at' ms 3))) &&
    Nat.ble (at' ms 12).size (2^150) && Nat.ble (at' ms 9).size (2^170)

/-- Any entry of the table, and the result of the polynomial. -/
def sumInputs : List (Int × Nat) := [(355*2^150, 355*2^150), (0, 2^135), (0, 78*2^147), (0, 2^130)]

theorem sum_analysis : analyze (2^90) sumOps sumInputs (sumOk (107*2^108)) = true := by decide +kernel

/-- **The logarithm after the reduction.** -/
theorem rest_near {z : DF} (hz : Inside [z.hi, z.lo] small) {j : Nat} (hj : j < 65) :
    let r := asif_df_add (center j) (logBody z)
    (∃ S c : W, r = asif_df_fast2sum S c ∧ finite S ∧ finite c ∧ Within (rv c*unit) (2^150 : Nat) ∧
      Within (rv S*unit) (2^170 : Nat)) ∧
    Within ((rv r.hi + rv r.lo - (LogTools.series Logf.coeffs (rv z.hi + rv z.lo) + (Logf.centers.getD j 0 : Rat)/2^100))*unit)
      (107*2^108 + 5*2^108 + 10*2^108 : Nat) := by
  dsimp only
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, tab⟩ := center_near hj
  obtain ⟨b1, b2, b3, b4, near⟩ := body_near hz
  generalize center j = x at *
  generalize logBody z = y at *
  generalize Logf.centers.getD j 0 = t at *
  have ins : Inside [x.hi, x.lo, y.hi, y.lo] sumInputs := by
    refine ⟨Log2.inside_of c1 c3, Log2.inside_of c2 c4, ⟨b1, ?_⟩, ⟨b2, ?_⟩, trivial⟩
    · rwa [show rv y.hi*unit - ((0:Int) : Rat) = rv y.hi*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv y.lo*unit - ((0:Int) : Rat) = rv y.lo*unit by rw [Rat.intCast_zero]; grind]
  obtain ⟨e1, e2⟩ := sum_eq x y
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound sum_analysis (by decide) ins
  have old (k : Nat) (lt : k < 4) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  clear old
  rw [get_run sumOps (by simp)] at h0 h1 h2 h3
  unfold sumOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  have tn := gap_sound bd f (Model.add_sound (Model.add_sound h0 h1) (Model.add_sound h2 h3)) ok.1.1
  refine ⟨⟨_, _, e2, (f.2 9).1, (f.2 12).1, reg_bound bd f ok.1.2, reg_bound bd f ok.2⟩, ?_⟩
  rw [e1]
  dsimp only
  change Within ((_ - ((rv x.hi + rv x.lo) + (rv y.hi + rv y.lo)))*unit) _ at tn
  have w := Log2.within_int tab
  rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow, Rat.intCast_pow] at w
  have w : Within ((rv x.hi + rv x.lo - (t:Rat)/2^100)*unit) (10*2^108 : Nat) := by
    rwa [show (rv x.hi + rv x.lo - (t:Rat)/2^100)*unit =
      ((val x.hi : Rat) + val x.lo)*((2:Int) : Rat)^11 - t*((2:Int) : Rat)^60 by
        unfold rv unit; rw [show ((2:Int) : Rat) = 2 from rfl]; grind]
  have all := (tn.add near).add w
  rw [Rat.natCast_add, Rat.natCast_add]
  unfold Within at all ⊢
  generalize LogTools.series Logf.coeffs (rv z.hi + rv z.lo) = s at *
  constructor <;> grind

/-! The series for small arguments. -/

/-- `1/n` in units of `2^-100`. -/
def slopes : List Nat := [
  1267650600228229401496703205376,
  633825300114114700748351602688,
  422550200076076467165567735125,
  316912650057057350374175801344,
  253530120045645880299340641075,
  211275100038038233582783867563,
  181092942889747057356671886482,
  158456325028528675187087900672]

theorem slope_analysis : check (2^90) slopeOps (start 154 130)
    (closeNeg (2^90) (1000*2^106) (2^160*102/100) 68 70 71 slopes false) = true := by decide +kernel

/-- `slope t` is `1 - t/2 + t^2/3 - ...`. -/
theorem slope_near {t : DF} (fh : finite t.hi) (fl : finite t.lo) (hh : Within (rv t.hi) (2^154/2^160))
    (hl : Within (rv t.lo) (2^130/2^160)) : Exp.Pair (slope t).hi (slope t).lo ∧
      Within (rv (slope t).hi + rv (slope t).lo - Exp2.series slopes (-(rv t.hi + rv t.lo))) (1000/64/2^48) := by
  rw [slope_eq]
  obtain ⟨h, l⟩ := t
  dsimp only at *
  have s := steps_run (p := slopeOps) (l := [h, l]) (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_neg (b := 72) (c := 73) fh fl hh hl slope_analysis
    (by generalize run slopeOps [h, l] = R at *
        simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run slopeOps [h, l] = R at *
        simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run slopeOps [h, l] = R at *
        simp only [slopeOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  exact ⟨key.1, key.2.2.mono (by decide +kernel)⟩

end AsIf.Logcosh
