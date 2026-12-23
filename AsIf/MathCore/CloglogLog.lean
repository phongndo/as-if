import AsIf.MathCore.InvsoftplusLog

/-! `asif_lgamma_log_df_pos` for the exponents 0 to 4: the last steps of `AsIf/MathCore/InvsoftplusLog.lean` for numbers from 1 to 32. -/

namespace AsIf.Cloglog
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Alg Hyp Invsoftplus

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 500

/-- The error of the last steps for the exponent `e`, in units of `2^-160`. -/
def gapTop (e : Int) : Nat := (e.toNat+1)*(15*2^111)

theorem top_analysis : ∀ i : Nat, i < 5 → analyzeM (2^90) tailM (Logf.wide i) (tailOk (2^90) (gapTop i)) = true := by decide +kernel

/-- For the exponent 0 the first table entry is 0, and the analysis for the other entries does not cover it. -/
theorem zero_mid : ∀ j : Nat, j < 65 → 0 < j → (val (ASIF_LOG2_HI.getD j 0)*2^11 - 51*2^160/100).natAbs ≤ 49*2^160/100+1 := by
  decide +kernel

theorem zero_analysis : analyze (2^90) tailOps [(0, 78*2^147), (0, 2^130), (val (ASIF_LOG2_HI.getD 0 0)*2^11, 0),
    (val (ASIF_LOG2_LO.getD 0 0)*2^11, 0), (0, 0)] (tailOk (2^90) (gapTop 0)) = true := by decide +kernel

/-- The error for the exponent `e`, in units of `2^-160`. -/
def lossTop (e : Int) : Nat := gapTop e + 2^111 + 2^110 + 2^63

/-- The logarithm after the reduction, for an exponent from 0 to 4. -/
theorem log_rest {z : DF} (hz : Inside [z.hi, z.lo] Logf.small) {j : Nat} (hj : j < 65) {e : Int} {w : W}
    (e1 : 0 ≤ e) (e2 : e < 5) (fw : finite w) (vw : val w = e*2^149) :
    Tail (lnRest z j w) (series Logf.coeffs (rv z.hi + rv z.lo) + (Logf.centers.getD j 0 : Rat)/2^100 +
      e*((Logf.ln2:Rat)/2^100)) (lossTop e) := by
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near hz
  have ct := Logf.centers_table j hj
  have cl : j = 0 → analyze (2^90) tailOps [(0, 78*2^147), (0, 2^130), (val (ASIF_LOG2_HI.getD j 0)*2^11, 0),
      (val (ASIF_LOG2_LO.getD j 0)*2^11, 0), (0, 0)] (tailOk (2^90) (gapTop 0)) = true := fun h => by rw [h]; exact zero_analysis
  have cm := zero_mid j hj
  obtain ⟨fc, fhi, flo, vc, I1, I2, hi_in, lo_in, sum, -, -⟩ := Log2.cell hj
  unfold lnRest lossTop
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = l at *
  generalize Log2.table.getD j 0 = t at *
  generalize Logf.centers.getD j 0 = u at *
  generalize lnBody z = p at *
  have tail : Tail (asif_df_add (lnTable ⟨h, l⟩ w) p) ((rv p.hi + rv p.lo) + ((rv h + rv l) + rv w)*((Logf.ln2:Rat)/2^100)) (gapTop e) := by
    have i1 : finite p.hi ∧ Within (rv p.hi*unit - ((0:Int) : Rat)) (78*2^147 : Nat) :=
      ⟨g1, by rwa [show rv p.hi*unit - ((0:Int) : Rat) = rv p.hi*unit by rw [Rat.intCast_zero]; grind]⟩
    have i2 : finite p.lo ∧ Within (rv p.lo*unit - ((0:Int) : Rat)) (2^130 : Nat) :=
      ⟨g2, by rwa [show rv p.lo*unit - ((0:Int) : Rat) = rv p.lo*unit by rw [Rat.intCast_zero]; grind]⟩
    by_cases c : e = 0 ∧ j = 0
    · obtain ⟨c, c'⟩ := c
      have iw : (val w*2^11 - (0 : Int)).natAbs ≤ 0 := by rw [vw, c]; decide +kernel
      rw [c]
      obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound (ws := [p.hi, p.lo, h, l, w]) (cl c') (by change 5 ≤ symbols; decide)
        ⟨i1, i2, Log2.inside_of fhi (by simp), Log2.inside_of flo (by simp), Log2.inside_of fw iw, trivial⟩
      exact tail_run (T := ⟨h, l⟩) bd f ok
    · have mid : Within (rv h*unit - ((Logf.wide e).getD 2 (0, 0)).1) ((Logf.wide e).getD 2 (0, 0)).2 := by
        rw [Log2.rv_unit, ← Rat.intCast_sub]
        apply Log2.within_int
        unfold Logf.wide
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        by_cases z : e = 0
        · rw [ite_eq_left z]; exact cm (by omega)
        · rw [ite_eq_right z, ite_eq_right (show ¬e = -1 by omega)]; exact hi_in
      have ok := top_analysis e.toNat (by omega)
      rw [show ((e.toNat : Nat) : Int) = e by omega] at ok
      refine tail_of (T := ⟨h, l⟩) rfl ok ⟨i1, i2, ⟨fhi, mid⟩, Log2.inside_of flo lo_in, Log2.inside_of fw ?_, trivial⟩
      rw [vw]; omega
  generalize gapTop e = gap at *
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
    clear eq tn pn ct sum b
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

end AsIf.Cloglog
