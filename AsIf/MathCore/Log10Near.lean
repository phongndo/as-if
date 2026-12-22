import AsIf.MathCore.Log10Core
import AsIf.MathCore.Log2Side

/-! The unrounded result of `log10f` is close to `log10 2` times the polynomial of `log2f`. -/

namespace AsIf.Log10
open Program MathCore EFT EFT.Lane Real32 Model Model.Model LogTools
open Log2 (reciprocals table raised coeffs cellLo cellHi bodyC reduceC significand cell reduction line body_near body_eq body)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- `log10` of an input, from the polynomial of `log2f`, in units of `2^-448`, rounded down. -/
def target (j m : Nat) (e : Int) : Int := Log2.target j m e*lg2/2^100

/-- The unrounded result. -/
def sumC (j m : Nat) (e : W) : DF :=
  tailC (bodyC (reduceC (significand m) (ASIF_LOG2_INVC.getD j 0)))
    ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ e

/-- The error analysis and the last bits of the comparison, in units of `2^-448`. -/
def margin (e : Int) : Nat := (gap e + 2^110 + 2^101)*2^288

theorem table_zero : val (ASIF_LOG2_HI.getD 0 0)*2^11 = 0 := by decide +kernel
theorem table_low : ∀ j < 65, 1 ≤ j → (val (ASIF_LOG2_HI.getD j 0)*2^11 - 51*2^160/100).natAbs ≤ 49*2^160/100+1 := by
  decide +kernel
theorem table_high : ∀ j < 63, (val (ASIF_LOG2_HI.getD j 0)*2^11 - 49*2^160/100).natAbs ≤ 49*2^160/100 := by
  decide +kernel
theorem table_top : ∀ j < 65, 63 ≤ j → (val (ASIF_LOG2_HI.getD j 0)*2^11 - 98*2^160/100).natAbs ≤ 2*2^160/100+1 := by
  decide +kernel

theorem form (e : Int) {j : Nat} (hj : j < 65) :
    ∃ x ∈ forms e, (val (ASIF_LOG2_HI.getD j 0)*2^11 - x.2.1).natAbs ≤ x.2.2 := by
  unfold forms
  by_cases z : e = 0
  · rw [ite_eq_left z]
    by_cases j0 : j = 0
    · exact ⟨_, List.mem_cons_self, by rw [j0, table_zero]; decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, table_low j hj (by omega)⟩
  rw [ite_eq_right z]
  by_cases o : e = -1
  · rw [ite_eq_left o]
    by_cases top : j < 63
    · exact ⟨_, List.mem_cons_self, table_high j top⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, table_top j hj (by omega)⟩
  · rw [ite_eq_right o]
    exact ⟨_, List.mem_cons_self, (cell hj).hi_in⟩

/-- **The unrounded result is close to the target.** -/
theorem sum_near {j m : Nat} (hj : j < 65) (lo : cellLo j ≤ m) (hi : m < cellHi j) {e : Int} {w : W}
    (e1 : -149 ≤ e) (e2 : e < 128) (fw : finite w) (vw : val w = e*2^149) :
    let s := sumC j m w
    finite s.hi ∧ finite s.lo ∧ ((val s.hi + val s.lo)*((2^299 : Nat) : Int) - target j m e).natAbs + 2^368 <
      margin e := by
  have m23 : m < 2^23 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have near := Log2.near_center hj lo hi
  obtain ⟨k, hk, th⟩ := form e hj
  obtain ⟨fc, fhi, flo, vc, I1, I2, -, lo_in, sum, -, -⟩ := cell hj
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  unfold target Log2.target margin
  rw [Log2.eval_line]
  unfold sumC
  rw [Log2.reduce_eq]
  generalize significand m = s at *
  generalize ASIF_LOG2_INVC.getD j 0 = c at *
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = l at *
  generalize reciprocals.getD j 0 = I at *
  generalize table.getD j 0 = t at *
  obtain ⟨f8, f10, zs, z1, z2⟩ := Log2.reduce_exact fs fc vs vc (by omega) (by omega) I1 I2 near
  generalize get (run reduction [s, c]) 8 = u at *
  generalize get (run reduction [s, c]) 10 = v at *
  generalize (((2^23+m)*I : Nat) - 2^31 : Int) = X at *
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near (a := u) (b := v)
    ⟨Log2.inside_of f8 (by omega), Log2.inside_of f10 (by omega), trivial⟩
  rw [body_eq]
  dsimp only
  generalize get (run body [u, v]) 107 = p at *
  generalize get (run body [u, v]) 109 = q at *
  have ins : Inside [p, q, h, l, w] (wide e k.2) := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, Log2.inside_of fhi th, Log2.inside_of flo lo_in, Log2.inside_of fw ?_, trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
    · rw [vw]; omega
  obtain ⟨k1, k2, tn⟩ := tail_near e1 e2 hk ins
  rw [tail_eq]
  dsimp only
  generalize get (run tail [p, q, h, l, w]) 30 = y at *
  generalize get (run tail [p, q, h, l, w]) 32 = z at *
  refine ⟨k1, k2, ?_⟩
  -- Collect the errors as rational numbers.
  have arg : rv u + rv v = (X:Rat)/2^31 := by
    have : ((val u + val v : Int) : Rat) = ((X*2^118 : Int) : Rat) := congrArg _ zs
    unfold rv
    push_cast at this
    grind
  rw [arg] at pn
  have tab : Within ((rv h + rv l - (t:Rat)/2^100)*unit) (2^110 : Nat) := by
    have w := Log2.within_int sum
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow,
      Rat.intCast_pow] at w
    rwa [show (rv h + rv l - (t:Rat)/2^100)*unit =
      ((val h : Rat) + val l)*((2:Int) : Rat)^11 - t*((2:Int) : Rat)^60 by
        unfold rv unit; rw [show ((2:Int) : Rat) = 2 from rfl]; grind]
  have ser := Log2.raised_series X coeffs 0 (by decide)
  have ev : rv w = e := by unfold rv; rw [vw]; push_cast; grind
  rw [ev] at tn
  have hL : Within ((lg2:Rat)/2^100) (2/5) := by constructor <;> decide +kernel
  have all := tn.add ((pn.add tab).mul hL)
  generalize series coeffs ((X:Rat)/2^31) = f at *
  generalize Poly.eval (raised 0 coeffs) X = P at *
  generalize gap e = g at *
  generalize lg2 = L at *
  clear tn pn tab arg zs z1 z2 near k1 k2 ins p1 p2 g1 g2 f8 f10 sum lo_in vs vc th hk k
  have K : ((((val y + val z)*((2^299 : Nat) : Int)*2^100 - (t*2^348 + P + e*2^448)*L : Int)) : Rat) =
      2^388*((rv y + rv z - (((rv p + rv q) + (rv h + rv l)) + e)*((L:Rat)/2^100))*unit +
        ((rv p + rv q - f)*unit + (rv h + rv l - (t:Rat)/2^100)*unit)*((L:Rat)/2^100)) := by
    have a1 : (2:Rat)^299 = 2^288*2^11 := rat_pow_add 2 288 11
    have a2 : (2:Rat)^348 = 2^288*2^60 := rat_pow_add 2 288 60
    have a3 : (2:Rat)^448 = 2^288*2^160 := rat_pow_add 2 288 160
    have a4 : (2:Rat)^388 = 2^288*2^100 := rat_pow_add 2 288 100
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_add,
      Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, ser, Rat.intCast_natCast, Rat.natCast_pow, Rat.intCast_pow,
      Rat.intCast_pow, Rat.intCast_pow]
    change _*(2:Rat)^299*(2:Rat)^100 - (_*(2:Rat)^348 + (2:Rat)^448*_ + _*(2:Rat)^448)*_ = _
    rw [a1, a2, a3, a4]
    unfold rv unit
    generalize (2:Rat)^288 = K
    grind
  -- Back to integers.
  generalize (val y + val z)*((2^299 : Nat) : Int) = Y at *
  generalize (t*2^348 + P + e*2^448)*L = Q at *
  have bound : Within ((Y*2^100 - Q : Int):Rat) (((g + 2^110)*2^388 : Nat) : Rat) := by
    rw [K, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add]
    have k0 := pow_two_pos 388
    have c : (((3*2^109 : Nat) : Rat) + ((2^110 : Nat) : Rat))*(2/5) = ((2^110 : Nat) : Rat) := by decide +kernel
    rw [c] at all
    change Within _ (_*(2:Rat)^388)
    generalize (2:Rat)^388 = k at *
    have a := Rat.mul_le_mul_of_nonneg_left all.1 (Rat.le_of_lt k0)
    have b := Rat.mul_le_mul_of_nonneg_left all.2 (Rat.le_of_lt k0)
    constructor <;> grind
  have low : -(((g + 2^110)*2^388 : Nat) : Int) ≤ Y*2^100 - Q := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg, Rat.intCast_natCast]; exact bound.1
  have high : Y*2^100 - Q ≤ (((g + 2^110)*2^388 : Nat) : Int) := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_natCast]; exact bound.2
  clear bound K all
  omega

end AsIf.Log10
