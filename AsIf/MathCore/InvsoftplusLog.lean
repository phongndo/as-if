import AsIf.MathCore.SoftplusLog
import AsIf.MathCore.LogfNear
import AsIf.MathCore.Expm1Eval

/-!
`asif_lgamma_log_df_pos`, the natural logarithm of a positive pair with any exponent. The reduction is the one of `log2f`,
and the polynomial the one of `logf` with fewer coefficients in pairs. The unit of the errors is `2^-160`.
-/

namespace AsIf.Invsoftplus
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Alg Hyp
open Softplus (reduced)

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 500

/-- `log(1 + z)` for the reduced argument. -/
def lnBody (z : DF) : DF :=
  let zh : W := z.hi
  let pt : W := (fmaf zh 0x3e124925#32 (fneg 0x3e2aaaab#32))
  let pt := (fmaf zh pt 0x3e4ccccd#32)
  let pt := (fmaf zh pt (fneg 0x3e800000#32))
  let p : DF := (asif_df_add_f (DF.mk 0x3eaaaaab#32 0xb22aaaab#32) (fmul zh pt))
  let p := (asif_df_add_f (asif_df_mul p z) (fneg 0x3f000000#32))
  let p := (asif_df_add_f (asif_df_mul p z) 0x3f800000#32)
  (asif_df_mul p z)

/-- `(T + e)*ln 2` for a table entry and an exponent. -/
def lnTable (T : DF) (e : W) : DF :=
  let base : DF := (asif_df_add_f T e)
  let m : DF := (asif_df_mul base (DF.mk 0x3f317218#32 0xb102e308#32))
  ⟨m.hi, fmaf base.hi 0xa4ca86c4#32 m.lo⟩

/-- The result for a reduced argument, a cell and an exponent. -/
def lnRest (z : DF) (j : Nat) (e : W) : DF := asif_df_add (lnTable ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ e) (lnBody z)

/-- The exponent and the significand of a pair. -/
def expOf (h : W) : W := cond (BitVec.ult h 0x800000#32) ((-126#32) - ((clz h) - 8#32)) ((h >>> 23) - 127#32)

def sigOf (y : DF) : DF := cond (BitVec.ult y.hi 0x800000#32)
  ⟨0x3f800000#32 ||| ((y.hi <<< ((clz y.hi) - 8#32).toNat) &&& 0x7fffff#32), 0x00000000#32⟩
  ⟨fmul y.hi ((127#32 - ((y.hi >>> 23) - 127#32)) <<< 23), fmul y.lo ((127#32 - ((y.hi >>> 23) - 127#32)) <<< 23)⟩

/-- The logarithm of `m*2^e`. -/
def lnAt (m : DF) (e : W) : DF :=
  lnRest (reduced m (ASIF_LOG2_INVC.getD (((m.hi &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat 0))
    (((m.hi &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat (ofInt e)

theorem ln_eq (y : DF) : asif_lgamma_log_df_pos y = lnAt (sigOf y) (expOf y.hi) := by
  unfold asif_lgamma_log_df_pos sigOf expOf
  dsimp only
  cases BitVec.ult y.hi 0x800000#32 <;> rfl

/-! The error analysis. -/

/-- The operations of `lnBody`. The argument is in registers 0 and 1, the result in registers 53 and 55. -/
def bodyOps : List Op := [
  .const 0x3e124925#32, .const 0xbe2aaaab#32, .fused 0 2 3, .const 0x3e4ccccd#32, .fused 0 4 5,
  .const 0xbe800000#32, .fused 0 6 7, .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 0 8,
  .twoSum 9 11, .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .mul 15 0, .neg 18,
  .fused 15 0 19, .fused 17 0 20, .fused 15 1 21, .add 18 22, .sub 23 18, .sub 22 24,
  .const 0xbf000000#32, .twoSum 23 26, .add 28 25, .add 27 29, .sub 30 27, .sub 29 31, .mul 30 0,
  .neg 33, .fused 30 0 34, .fused 32 0 35, .fused 30 1 36, .add 33 37, .sub 38 33, .sub 37 39,
  .const 0x3f800000#32, .twoSum 38 41, .add 43 40, .add 42 44, .sub 45 42, .sub 44 46, .mul 45 0,
  .neg 48, .fused 45 0 49, .fused 47 0 50, .fused 45 1 51, .add 48 52, .sub 53 48, .sub 52 54]

theorem body_eq (z : DF) : lnBody z = ⟨get (run bodyOps [z.hi, z.lo]) 53, get (run bodyOps [z.hi, z.lo]) 55⟩ := by
  obtain ⟨a, b⟩ := z
  unfold lnBody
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
  simp only [asif_df_add_f, asif_df_mul, asif_df_fast2sum, asif_df_2prod, h]

noncomputable def bodyOk (T gap : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 53).size (78*2^147) && Nat.ble (at' ms 55).size (2^130) &&
  gapOk T gap ms 53 55 (horner T ((at' ms 0).add (at' ms 1)) Logf.coeffs)

theorem body_analysis : analyze (2^90) bodyOps Logf.small (bodyOk (2^90) (2^111)) = true := by decide +kernel

theorem body_near {z : DF} (h : Inside [z.hi, z.lo] Logf.small) :
    finite (lnBody z).hi ∧ finite (lnBody z).lo ∧ Within (rv (lnBody z).hi*unit) (78*2^147 : Nat) ∧
      Within (rv (lnBody z).lo*unit) (2^130 : Nat) ∧
      Within ((rv (lnBody z).hi + rv (lnBody z).lo - series Logf.coeffs (rv z.hi + rv z.lo))*unit) (2^111 : Nat) := by
  rw [body_eq]
  obtain ⟨a, b⟩ := z
  dsimp only at h ⊢
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound body_analysis (by decide) h
  simp only [bodyOk, Bool.and_eq_true] at ok
  have a0 := (f.2 0).2
  have b0 := (f.2 1).2
  rw [get_run bodyOps (by simp)] at a0 b0
  exact ⟨(f.2 53).1, (f.2 55).1, reg_bound bd f ok.1.1, reg_bound bd f ok.1.2,
    gap_sound bd f (horner_sound bd _ (Model.add_sound a0 b0) Logf.coeffs) ok.2⟩

/-- The operations of the last sum. Registers 0 and 1 hold `lnBody`, 2 and 3 the table entry, 4 the exponent. The result
is in registers 32 and 34. -/
def tailOps : List Op := [
  .twoSum 2 4, .add 6 3, .add 5 7, .sub 8 5, .sub 7 9, .const 0x3f317218#32, .const 0xb102e308#32,
  .mul 8 11, .neg 13, .fused 8 11 14, .fused 10 11 15, .fused 8 12 16, .add 13 17, .sub 18 13, .sub 17 19,
  .const 0xa4ca86c4#32, .fused 8 21 20, .twoSum 18 0, .twoSum 22 1, .add 24 25, .add 23 27, .sub 28 23, .sub 27 29,
  .add 30 26, .add 28 31, .sub 32 28, .sub 31 33]

/-- `tailOps` with its exact residuals. -/
def tailM : List Macro := [
  .op (.twoSum 2 4), .op (.add 6 3), .fast 5 7, .op (.const 0x3f317218#32), .op (.const 0xb102e308#32),
  .prod 8 11, .op (.fused 10 11 15), .op (.fused 8 12 16), .fast 13 17,
  .op (.const 0xa4ca86c4#32), .op (.fused 8 21 20), .op (.twoSum 18 0), .op (.twoSum 22 1), .op (.add 24 25), .fast 23 27,
  .op (.add 30 26), .fast 28 31]

theorem tail_macros : expand 5 tailM = tailOps := rfl

/-- The last step is a fast two-sum. -/
theorem tail_eq (p T : DF) (e : W) : asif_df_add (lnTable T e) p =
      ⟨get (run tailOps [p.hi, p.lo, T.hi, T.lo, e]) 32, get (run tailOps [p.hi, p.lo, T.hi, T.lo, e]) 34⟩ ∧
    asif_df_add (lnTable T e) p = asif_df_fast2sum (get (run tailOps [p.hi, p.lo, T.hi, T.lo, e]) 28)
      (get (run tailOps [p.hi, p.lo, T.hi, T.lo, e]) 31) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := T
  unfold lnTable
  dsimp only
  have h := steps_run (p := tailOps) (l := [a, b, c, d, e])
    (by rw [show [a, b, c, d, e].length = 5 from rfl]; decide)
  have old (i : Nat) (lt : i < 5) : get [a, b, c, d, e] i = get (run tailOps [a, b, c, d, e]) i :=
    (get_run tailOps (l := [a, b, c, d, e]) lt).symm
  have h0 : a = _ := old 0 (by decide)
  have h1 : b = _ := old 1 (by decide)
  have h2 : c = _ := old 2 (by decide)
  have h3 : d = _ := old 3 (by decide)
  have h4 : e = _ := old 4 (by decide)
  have k := consts_run (p := tailOps) (l := [a, b, c, d, e])
  rw [show [a, b, c, d, e].length = 5 from rfl] at h k
  clear old
  generalize run tailOps [a, b, c, d, e] = R at *
  subst h0 h1 h2 h3 h4
  simp only [tailOps, Consts, width, Nat.reduceAdd, and_true] at k
  simp only [tailOps, Steps, Step, width, Nat.reduceAdd, and_true, true_and, k] at h
  constructor <;> simp only [asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, h]

/-- The result is near the exact sum, and the words of the last fast two-sum are small. -/
noncomputable def tailOk (T gap : Nat) (ms : List Model) : Bool :=
  gapOk T gap ms 32 34 (((at' ms 0).add (at' ms 1)).add
    ((((at' ms 2).add (at' ms 3)).add (at' ms 4)).mul T (Model.const (Logf.ln2*2^60)))) &&
  Nat.ble (at' ms 31).size (2^150) && Nat.ble (at' ms 28).size (2^170)

/-- The analysis for one exponent, away from 1. -/
noncomputable def tailFine (e : Int) : Bool := analyzeM (2^90) tailM (Logf.wide e) (tailOk (2^90) (Logf.gap e))

theorem tail_part0 : ((List.range 40).all fun i => tailFine (-149+i)) = true := by decide +kernel
theorem tail_part1 : ((List.range 40).all fun i => tailFine (-109+i)) = true := by decide +kernel
theorem tail_part2 : ((List.range 40).all fun i => tailFine (-69+i)) = true := by decide +kernel
theorem tail_part3 : ((List.range 29).all fun i => tailFine (-29+i)) = true := by decide +kernel

theorem tail_analysis {e : Int} (lo : -149 ≤ e) (hi : e < 0) : tailFine e = true := by
  have go {c : Int} {n : Nat} (h : ((List.range n).all fun i => tailFine (c+i)) = true) (a : c ≤ e) (b : e < c+n) :
      tailFine e = true := by
    have := List.all_eq_true.mp h (e-c).toNat (List.mem_range.mpr (by omega))
    rwa [show c + ((e-c).toNat : Int) = e by omega] at this
  by_cases h0 : e < -109
  · exact go tail_part0 (by omega) (by omega)
  by_cases h1 : e < -69
  · exact go tail_part1 (by omega) (by omega)
  by_cases h2 : e < -29
  · exact go tail_part2 (by omega) (by omega)
  exact go tail_part3 (by omega) (by omega)

/-- The last two entries of the table with the exponent -1: the sum of both is exact, and may be 0. -/
def closeTable (h l : W) : List (Int × Nat) := [(0, 78*2^147), (0, 2^130), (val h*2^11, 0), (val l*2^11, 0), (-2^160, 0)]

theorem close_analysis : ∀ j < 65, 63 ≤ j → analyze (2^90) tailOps (closeTable (ASIF_LOG2_HI.getD j 0) (ASIF_LOG2_LO.getD j 0))
    (tailOk (2^90) (Logf.gap (-1))) = true := by decide +kernel

/-- What the last steps give. `T` is the table entry and `E` the exponent. -/
structure Tail (r : DF) (v : Rat) (gap : Nat) : Prop where
  parts : ∃ S c : W, r = asif_df_fast2sum S c ∧ finite S ∧ finite c ∧ Within (rv c*unit) (2^150 : Nat) ∧
    Within (rv S*unit) (2^170 : Nat)
  hi : finite r.hi
  lo : finite r.lo
  near : Within ((rv r.hi + rv r.lo - v)*unit) gap

theorem tail_run {p T : DF} {w : W} {gap : Nat} {ρ : Nat → Rat} {ms : List Model} (bd : Bounded ρ)
    (f : Follows ρ ms (run tailOps [p.hi, p.lo, T.hi, T.lo, w])) (ok : tailOk (2^90) gap ms = true) :
    Tail (asif_df_add (lnTable T w) p) ((rv p.hi + rv p.lo) + ((rv T.hi + rv T.lo) + rv w)*((Logf.ln2:Rat)/2^100)) gap := by
  have old (k : Nat) (lt : k < 5) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  have h4 := old 4 (by decide)
  clear old
  rw [get_run tailOps (by simp)] at h0 h1 h2 h3 h4
  unfold tailOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  have l2 := const_sound (ρ := ρ) (Logf.ln2*2^60)
  rw [show ((Logf.ln2*2^60 : Int) : Rat)/unit = (Logf.ln2:Rat)/2^100 by decide +kernel] at l2
  have tn := gap_sound bd f (Model.add_sound (Model.add_sound h0 h1)
    (mul_sound bd _ (Model.add_sound (Model.add_sound h2 h3) h4) l2)) ok.1.1
  have k1 : finite (get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 32) := (f.2 32).1
  have k2 : finite (get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 34) := (f.2 34).1
  have k3 : finite (get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 28) := (f.2 28).1
  have k4 : finite (get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 31) := (f.2 31).1
  have b3 := reg_bound bd f ok.1.2
  have b4 := reg_bound bd f ok.2
  obtain ⟨e, s⟩ := tail_eq p T w
  clear f bd h0 h1 h2 h3 h4
  generalize get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 28 = S at *
  generalize get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 31 = c at *
  generalize get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 32 = y at *
  generalize get (run tailOps [p.hi, p.lo, T.hi, T.lo, w]) 34 = z at *
  refine ⟨⟨S, c, s, k3, k4, b3, b4⟩, ?_, ?_, ?_⟩ <;> rw [e] <;> assumption

theorem tail_of {p T : DF} {w : W} {ranges : List (Int × Nat)} {gap : Nat} (len : ranges.length = 5)
    (ok : analyzeM (2^90) tailM ranges (tailOk (2^90) gap) = true) (h : Inside [p.hi, p.lo, T.hi, T.lo, w] ranges) :
    Tail (asif_df_add (lnTable T w) p) ((rv p.hi + rv p.lo) + ((rv T.hi + rv T.lo) + rv w)*((Logf.ln2:Rat)/2^100)) gap := by
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyzeM_sound ok (by rw [len]; decide) h
  rw [len, tail_macros] at f
  exact tail_run bd f ok

/-- The error for the exponent `e`, in units of `2^-160`. -/
def total (e : Int) : Nat := Logf.gap e + 2^111 + 2^110 + 2^63

/-- **The logarithm after the reduction**, for a negative exponent. -/
theorem rest_near {z : DF} (hz : Inside [z.hi, z.lo] Logf.small) {j : Nat} (hj : j < 65) {e : Int} {w : W}
    (e1 : -149 ≤ e) (e2 : e < 0) (fw : finite w) (vw : val w = e*2^149) :
    Tail (lnRest z j w) (series Logf.coeffs (rv z.hi + rv z.lo) + (Logf.centers.getD j 0 : Rat)/2^100 +
      e*((Logf.ln2:Rat)/2^100)) (total e) := by
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near hz
  have ct := Logf.centers_table j hj
  obtain ⟨fc, fhi, flo, vc, I1, I2, hi_in, lo_in, sum, -, -⟩ := Log2.cell hj
  have cl := close_analysis j hj
  have th := Logf.table_high j
  unfold lnRest total
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = l at *
  generalize Log2.table.getD j 0 = t at *
  generalize Logf.centers.getD j 0 = u at *
  generalize lnBody z = p at *
  have tail : Tail (asif_df_add (lnTable ⟨h, l⟩ w) p) ((rv p.hi + rv p.lo) + ((rv h + rv l) + rv w)*((Logf.ln2:Rat)/2^100)) (Logf.gap e) := by
    have i1 : finite p.hi ∧ Within (rv p.hi*unit - ((0:Int) : Rat)) (78*2^147 : Nat) :=
      ⟨g1, by rwa [show rv p.hi*unit - ((0:Int) : Rat) = rv p.hi*unit by rw [Rat.intCast_zero]; grind]⟩
    have i2 : finite p.lo ∧ Within (rv p.lo*unit - ((0:Int) : Rat)) (2^130 : Nat) :=
      ⟨g2, by rwa [show rv p.lo*unit - ((0:Int) : Rat) = rv p.lo*unit by rw [Rat.intCast_zero]; grind]⟩
    by_cases c : e = -1 ∧ 63 ≤ j
    · have iw : (val w*2^11 - (-2^160 : Int)).natAbs ≤ 0 := by rw [vw, c.1]; decide +kernel
      rw [c.1]
      obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound (ws := [p.hi, p.lo, h, l, w]) (cl c.2) (by change 5 ≤ symbols; decide)
        ⟨i1, i2, Log2.inside_of fhi (by simp), Log2.inside_of flo (by simp), Log2.inside_of fw iw, trivial⟩
      exact tail_run (T := ⟨h, l⟩) bd f ok
    · have mid : Within (rv h*unit - ((Logf.wide e).getD 2 (0, 0)).1) ((Logf.wide e).getD 2 (0, 0)).2 := by
        rw [Log2.rv_unit, ← Rat.intCast_sub]
        apply Log2.within_int
        unfold Logf.wide
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [ite_eq_right (show ¬e = 0 by omega)]
        by_cases o : e = -1
        · rw [ite_eq_left o]; exact th (by omega)
        · rw [ite_eq_right o]; exact hi_in
      refine tail_of (T := ⟨h, l⟩) rfl (tail_analysis e1 e2) ⟨i1, i2, ⟨fhi, mid⟩, Log2.inside_of flo lo_in,
        Log2.inside_of fw ?_, trivial⟩
      rw [vw]; omega
  generalize Logf.gap e = gap at *
  obtain ⟨parts, k1, k2, tn⟩ := tail
  refine ⟨parts, k1, k2, ?_⟩
  generalize asif_df_add (lnTable ⟨h, l⟩ w) p = r at *
  have tab : Within ((rv h + rv l - (t:Rat)/2^100)*unit) (2^110 : Nat) := by
    have w := Log2.within_int sum
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow,
      Rat.intCast_pow] at w
    rwa [show (rv h + rv l - (t:Rat)/2^100)*unit =
      ((val h : Rat) + val l)*((2:Int) : Rat)^11 - t*((2:Int) : Rat)^60 by
        unfold rv unit; rw [show ((2:Int) : Rat) = 2 from rfl]; grind]
  have tab2 : Within (((rv h + rv l)*((Logf.ln2:Rat)/2^100) - (u:Rat)/2^100)*unit) ((2^110 + 2^63 : Nat) : Rat) := by
    have c := Log2.within_int ct
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow] at c
    have L : Within ((Logf.ln2:Rat)/2^100) ((1 : Nat) : Rat) := by constructor <;> decide +kernel
    have a := tab.mul L
    have b := c.mul (within_nat (n := 1))
    have k : ((2^102 : Nat) : Rat) = 2^63*2^39 := by decide +kernel
    have k2 : ((2^110 + 2^63 : Nat) : Rat) = ((2^110 : Nat) : Rat) + 2^63 := by decide +kernel
    have k3 : (0:Rat) < 2^63 := by decide +kernel
    have k4 : unit = 2^160 := rfl
    rw [k] at c
    rw [k2]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.mul_one] at a
    rw [show ((2:Int) : Rat) = 2 from rfl] at c
    have eq : ((rv h + rv l)*((Logf.ln2:Rat)/2^100) - (u:Rat)/2^100)*unit =
        (rv h + rv l - (t:Rat)/2^100)*unit*((Logf.ln2:Rat)/2^100) + (t*Logf.ln2 - u*2^100)/2^40 := by
      rw [k4]; grind
    rw [eq]
    clear eq tn pn th ct sum b
    generalize (Logf.ln2 : Rat) = L at *
    generalize ((2^110 : Nat) : Rat) = K at *
    unfold Within at *
    constructor <;> grind
  have ev : rv w = e := by unfold rv; rw [vw]; push_cast; grind
  rw [ev] at tn
  have all := (tn.add pn).add tab2
  rw [show gap + 2^111 + 2^110 + 2^63 = gap + 2^111 + (2^110 + 2^63) by omega, Rat.natCast_add, Rat.natCast_add]
  unfold Within at all ⊢
  generalize series Logf.coeffs (rv z.hi + rv z.lo) = s at *
  constructor <;> grind

/-! The fast evaluation. -/

noncomputable def lnBodyF (z : DF) (f : DF → Bool) : Bool :=
  fmaF z.hi 0x3e124925#32 (fneg 0x3e2aaaab#32) fun p => fmaF z.hi p 0x3e4ccccd#32 fun p =>
  fmaF z.hi p (fneg 0x3e800000#32) fun p => mulF z.hi p fun p => dfAddWordF ⟨0x3eaaaaab#32, 0xb22aaaab#32⟩ p fun p =>
  dfMulF p z fun p => dfAddWordF p (fneg 0x3f000000#32) fun p => dfMulF p z fun p => dfAddWordF p 0x3f800000#32 fun p =>
  dfMulF p z f

theorem lnBodyF_eq (z : DF) (f : DF → Bool) : lnBodyF z f = f (lnBody z) := by
  simp only [lnBodyF, lnBody, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq]

noncomputable def lnAtF (m : DF) (e : W) (f : DF → Bool) : Bool :=
  forceNat (((m.hi &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat fun j => forceWord (ASIF_LOG2_INVC.getD j 0) fun c =>
  dfMulWordF m c fun z => dfAddWordF z (fneg 0x3f800000#32) fun z => lnBodyF z fun p =>
  forceWord (ASIF_LOG2_HI.getD j 0) fun a => forceWord (ASIF_LOG2_LO.getD j 0) fun b => forceWord (ofInt e) fun w =>
  dfAddWordF ⟨a, b⟩ w fun s => dfMulF s ⟨0x3f317218#32, 0xb102e308#32⟩ fun m =>
  fmaF s.hi 0xa4ca86c4#32 m.lo fun l => dfAddF ⟨m.hi, l⟩ p f

theorem lnAtF_eq (m : DF) (e : W) (f : DF → Bool) : lnAtF m e f = f (lnAt m e) := by
  simp only [lnAtF, lnAt, lnRest, lnTable, reduced, forceNat_eq, forceWord_eq, dfMulWordF_eq, dfAddWordF_eq, lnBodyF_eq,
    dfMulF_eq, fmaF_eq, dfAddF_eq]

noncomputable def lnF (y : DF) (f : DF → Bool) : Bool := cond (BitVec.ult y.hi 0x800000#32)
  (forceWord ((clz y.hi) - 8#32) fun lz =>
    forceWord (0x3f800000#32 ||| ((y.hi <<< lz.toNat) &&& 0x7fffff#32)) fun h => forceWord ((-126#32) - lz) fun e =>
    lnAtF ⟨h, 0x00000000#32⟩ e f)
  (forceWord ((y.hi >>> 23) - 127#32) fun e => forceWord ((127#32 - e) <<< 23) fun s => mulF y.hi s fun h => mulF y.lo s fun l =>
    lnAtF ⟨h, l⟩ e f)

theorem lnF_eq (y : DF) (f : DF → Bool) : lnF y f = f (asif_lgamma_log_df_pos y) := by
  rw [ln_eq]
  unfold lnF sigOf expOf
  cases BitVec.ult y.hi 0x800000#32
  · simp only [cond_f, forceWord_eq, mulF_eq, lnAtF_eq]
  · simp only [cond_t, forceWord_eq, lnAtF_eq]

end AsIf.Invsoftplus
