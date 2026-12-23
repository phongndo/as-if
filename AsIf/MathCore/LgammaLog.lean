import AsIf.MathCore.InvsoftplusLog

/-! `asif_lgamma_log_df_pos` for the exponents 3 to 123: the last steps of `AsIf/MathCore/InvsoftplusLog.lean` for larger numbers. -/

namespace AsIf.Lgamma
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools Alg Hyp Invsoftplus

set_option maxRecDepth 10000
set_option Elab.async false
set_option exponentiation.threshold 500

/-- The error of the last steps for the exponent `e`, in units of `2^-160`. -/
def gapTop (e : Int) : Nat := (e.toNat+1)*(15*2^111)

noncomputable def tailTop (e : Int) : Bool := analyzeM (2^90) tailM (Logf.wide e) (tailOk (2^90) (gapTop e))

theorem top_part0 : ((List.range 31).all fun i => tailTop (3+i)) = true := by decide +kernel
theorem top_part1 : ((List.range 30).all fun i => tailTop (34+i)) = true := by decide +kernel
theorem top_part2 : ((List.range 30).all fun i => tailTop (64+i)) = true := by decide +kernel
theorem top_part3 : ((List.range 30).all fun i => tailTop (94+i)) = true := by decide +kernel

theorem top_analysis {e : Int} (lo : 3 ≤ e) (hi : e < 124) : tailTop e = true := by
  have get {a : Int} {n : Nat} (h : ((List.range n).all fun i => tailTop (a+i)) = true) (h0 : a ≤ e) (h1 : e < a+n) : tailTop e = true := by
    have := List.all_eq_true.mp h (e-a).toNat (List.mem_range.mpr (by omega))
    rwa [show a + ((e-a).toNat : Int) = e by omega] at this
  by_cases a : e < 34
  · exact get top_part0 lo a
  by_cases b : e < 64
  · exact get top_part1 (by omega) b
  by_cases c : e < 94
  · exact get top_part2 (by omega) c
  · exact get top_part3 (by omega) hi

/-- The error for the exponent `e`, in units of `2^-160`. -/
def lossTop (e : Int) : Nat := gapTop e + 2^111 + 2^110 + 2^63

/-- The logarithm after the reduction, for an exponent from 3 to 123. -/
theorem log_rest {z : DF} (hz : Inside [z.hi, z.lo] Logf.small) {j : Nat} (hj : j < 65) {e : Int} {w : W}
    (e1 : 3 ≤ e) (e2 : e < 124) (fw : finite w) (vw : val w = e*2^149) :
    Tail (lnRest z j w) (series Logf.coeffs (rv z.hi + rv z.lo) + (Logf.centers.getD j 0 : Rat)/2^100 +
      e*((Logf.ln2:Rat)/2^100)) (lossTop e) := by
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near hz
  have ct := Logf.centers_table j hj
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
    have mid : Within (rv h*unit - ((Logf.wide e).getD 2 (0, 0)).1) ((Logf.wide e).getD 2 (0, 0)).2 := by
      rw [Log2.rv_unit, ← Rat.intCast_sub]
      apply Log2.within_int
      unfold Logf.wide
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ite_eq_right (show ¬e = 0 by omega)]
      rw [ite_eq_right (show ¬e = -1 by omega)]; exact hi_in
    refine tail_of (T := ⟨h, l⟩) rfl (top_analysis e1 e2) ⟨i1, i2, ⟨fhi, mid⟩, Log2.inside_of flo lo_in,
      Log2.inside_of fw ?_, trivial⟩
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

end AsIf.Lgamma
