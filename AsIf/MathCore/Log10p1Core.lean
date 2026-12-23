import AsIf.MathCore.Log2p1Link
import AsIf.MathCore.Log10Near

/-!
The main branch of `as_if_log10p1f_cr`, `1/8 < |x|`: the pair `asif_mc_log2_df (1 + x)` of `log2p1f` times the pair of
`log10 2`. The unrounded result is compared with `log10 2` times the exact polynomial of `log2p1f`.
-/

namespace AsIf.Log10p1
open Program MathCore EFT EFT.Lane Real32 Model Model.Model LogTools Grid
open Log2 (reciprocals table cellLo cellHi coeffs significand)
open Log2p1 (reduceC zArg serInt inMain hiOf pairOf downWord huge)
open Log10 (lg2)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- `log10` of a pair, from the exact polynomial of `log2p1f`, in units of `2^-448`, rounded down. -/
def target (j m : Nat) (v e : Int) : Int := Log2p1.target j m v e*lg2/2^100

/-- The unrounded result for the significand `1 + m/2^23`, the low word `l` and the exponent word `w`. -/
def sumC (j m : Nat) (l w : W) : DF :=
  Log10.tailC (Log2.bodyC (reduceC (significand m) l (ASIF_LOG2_INVC.getD j 0)))
    ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ w

/-- The distance from the target that the walks allow, in units of `2^-448`. -/
def margin (e : Int) : Nat := (Log10.gap e + 2^115)*2^288

/-- **The unrounded result is close to the target.** -/
theorem sum_near {j m : Nat} (hj : j < 65) (lo : cellLo j ≤ m) (hi : m < cellHi j) {l : W}
    (fl : finite l) (hl : (val l).natAbs ≤ 2^125) {e : Int} {w : W} (e1 : -149 ≤ e) (e2 : e < 128) (fw : finite w)
    (vw : val w = e*2^149) :
    let s := sumC j m l w
    finite s.hi ∧ finite s.lo ∧
      ((val s.hi + val s.lo)*((2^299 : Nat) : Int) - target j m (val l) e).natAbs + 2^368 < margin e := by
  have m23 : m < 2^23 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  obtain ⟨k, hk, th⟩ := Log10.form e hj
  obtain ⟨fc, fhi, flo, vc, I1, I2, -, lo_in, sum, -, -⟩ := Log2.cell hj
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  obtain ⟨⟨⟨f14, w14⟩, ⟨f16, w16⟩, -⟩, red⟩ := Log2p1.reduce_near hj lo hi fl hl
  unfold sumC target Log2p1.target margin
  generalize reduceC (significand m) l (ASIF_LOG2_INVC.getD j 0) = z at *
  obtain ⟨u, v⟩ := z
  dsimp only at *
  have zr : (rv (significand m) + rv l)*rv (ASIF_LOG2_INVC.getD j 0) + ((-2^160 : Int) : Rat)/unit =
      ((zArg j m (val l) : Int) : Rat)/2^157 := by
    have two : ((2:Int) : Rat) = 2 := rfl
    have a : ((val (significand m) : Int) : Rat) = ((2^23+m : Nat) : Rat)*2^126 := by
      rw [vs, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_pow, two]
    have b : ((val (ASIF_LOG2_INVC.getD j 0) : Int) : Rat) = ((reciprocals.getD j 0 : Nat) : Rat)*2^141 := by
      rw [vc, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_pow, two]
    have c : ((zArg j m (val l) : Int) : Rat) =
        (((2^23+m : Nat) : Rat)*2^126 + (val l : Rat))*((reciprocals.getD j 0 : Nat) : Rat) - 2^157 := by
      unfold zArg
      rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast,
        Rat.intCast_natCast, Rat.intCast_pow, Rat.intCast_pow, two]
    have n : ((-2^160 : Int) : Rat) = -2^160 := by rw [Rat.intCast_neg, Rat.intCast_pow, two]
    unfold rv unit
    rw [a, b, c, n]
    generalize ((2^23+m : Nat) : Rat) = A
    generalize (val l : Rat) = B
    generalize ((reciprocals.getD j 0 : Nat) : Rat) = C
    grind
  rw [zr] at red
  generalize zArg j m (val l) = Z at *
  obtain ⟨g1, g2, p1, p2, pn⟩ := Log2.body_near (a := u) (b := v) ⟨⟨f14, w14⟩, ⟨f16, w16⟩, trivial⟩
  rw [Log2.body_eq]
  dsimp only
  generalize get (run Log2.body [u, v]) 107 = p at *
  generalize get (run Log2.body [u, v]) 109 = q at *
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = c at *
  have ins : Inside [p, q, h, c, w] (Log10.wide e k.2) := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, Log2.inside_of fhi th, Log2.inside_of flo lo_in, Log2.inside_of fw ?_, trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
    · rw [vw]; omega
  obtain ⟨k1, k2, tn⟩ := Log10.tail_near e1 e2 hk ins
  rw [Log10.tail_eq]
  dsimp only
  generalize get (run Log10.tail [p, q, h, c, w]) 30 = y at *
  generalize get (run Log10.tail [p, q, h, c, w]) 32 = y' at *
  refine ⟨k1, k2, ?_⟩
  -- The argument moves the polynomial by at most `3/2*redGap`.
  have wz : Within (rv u + rv v) (77/2^13 + 1/2^30) := by
    have w14' : Within (rv u*unit - ((0:Int) : Rat)) ((77*2^147 : Nat) : Rat) := w14
    have w16' : Within (rv v*unit - ((0:Int) : Rat)) ((2^130 : Nat) : Rat) := w16
    rw [show rv u*unit - ((0:Int) : Rat) = rv u*unit by rw [Rat.intCast_zero]; grind] at w14'
    rw [show rv v*unit - ((0:Int) : Rat) = rv v*unit by rw [Rat.intCast_zero]; grind] at w16'
    exact ((Log2p1.within_div w14').add (Log2p1.within_div w16')).mono (by unfold unit; decide +kernel)
  have dz : Within (rv u + rv v - (Z:Rat)/2^157) (Log2p1.redGap/unit) := Log2p1.within_div red
  have wr : Within ((Z:Rat)/2^157) Log2p1.reach := by
    have := wz.add dz.neg
    rw [show rv u + rv v + -(rv u + rv v - (Z:Rat)/2^157) = (Z:Rat)/2^157 by grind] at this
    exact this.mono (by unfold Log2p1.reach Log2p1.redGap unit; decide +kernel)
  have lip := Log2p1.series_slope (wz.mono (by unfold Log2p1.reach; decide +kernel)) wr dz coeffs
  have lip : Within ((series coeffs (rv u + rv v) - series coeffs ((Z:Rat)/2^157))*unit) ((3*2^115 : Nat) : Rat) := by
    have := lip.mul (show Within unit unit from ⟨by unfold unit; decide +kernel, Rat.le_refl⟩)
    refine this.mono ?_
    have s := Rat.mul_le_mul_of_nonneg_right Log2p1.slope_small
      (show (0:Rat) ≤ Log2p1.redGap by unfold Log2p1.redGap; decide +kernel)
    have up := unit_pos
    have e : Log2p1.slopeQ Log2p1.reach coeffs * (Log2p1.redGap/unit) * unit =
        Log2p1.slopeQ Log2p1.reach coeffs * Log2p1.redGap := by grind
    rw [e]
    refine Rat.le_trans s ?_
    unfold Log2p1.redGap; decide +kernel
  -- The other errors.
  have tab : Within ((rv h + rv c - (table.getD j 0 : Rat)/2^100)*unit) (2^110 : Nat) := by
    have w := Log2.within_int sum
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow,
      Rat.intCast_pow] at w
    rwa [show (rv h + rv c - (table.getD j 0 : Rat)/2^100)*unit =
      ((val h : Rat) + val c)*((2:Int) : Rat)^11 - table.getD j 0*((2:Int) : Rat)^60 by
        unfold rv unit; rw [show ((2:Int) : Rat) = 2 from rfl]; grind]
  have ev : rv w = e := by unfold rv; rw [vw]; push_cast; grind
  rw [ev] at tn
  have ser := Log2p1.serInt_near Z
  have hL : Within ((lg2:Rat)/2^100) (31/100) := by constructor <;> decide +kernel
  have hL' : Within (lg2:Rat) (2^100) := by constructor <;> decide +kernel
  have all := tn.add (((pn.add tab).add lip).mul hL)
  have ser := ser.mul hL'
  generalize series coeffs (rv u + rv v) = f at *
  generalize series coeffs ((Z:Rat)/2^157) = f' at *
  generalize serInt Z = S at *
  generalize table.getD j 0 = t at *
  generalize Log10.gap e = g at *
  generalize lg2 = L at *
  clear tn pn tab red dz wz wr ins zr sum lo_in lip hL hL' th hk k
  have K : ((((val y + val y')*((2^299 : Nat) : Int)*2^100 - (t*2^348 + S + e*2^448)*L : Int)) : Rat) =
      2^388*((rv y + rv y' - (((rv p + rv q) + (rv h + rv c)) + e)*((L:Rat)/2^100))*unit +
        ((rv p + rv q - f)*unit + (rv h + rv c - (t:Rat)/2^100)*unit + (f - f')*unit)*((L:Rat)/2^100)) -
      ((S:Rat) - 2^448*f')*L := by
    have a1 : (2:Rat)^299 = 2^288*2^11 := rat_pow_add 2 288 11
    have a2 : (2:Rat)^348 = 2^288*2^60 := rat_pow_add 2 288 60
    have a3 : (2:Rat)^448 = 2^288*2^160 := rat_pow_add 2 288 160
    have a4 : (2:Rat)^388 = 2^288*2^100 := rat_pow_add 2 288 100
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_add,
      Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.intCast_pow,
      Rat.intCast_pow, Rat.intCast_pow]
    change _*(2:Rat)^299*(2:Rat)^100 - (_*(2:Rat)^348 + _ + _*(2:Rat)^448)*_ = _
    rw [a1, a2, a3, a4]
    unfold rv unit
    generalize (2:Rat)^288 = K
    grind
  -- Back to integers.
  generalize (val y + val y')*((2^299 : Nat) : Int) = Y at *
  generalize (t*2^348 + S + e*2^448)*L = Q at *
  have bound : Within ((Y*2^100 - Q : Int):Rat) (((g + 62*2^109)*2^388 : Nat) : Rat) := by
    rw [K, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add]
    have k0 := pow_two_pos 388
    have c : (((3*2^109 : Nat) : Rat) + ((2^110 : Nat) : Rat) + ((3*2^115 : Nat) : Rat))*(31/100) + 1 ≤
        ((62*2^109 : Nat) : Rat) := by decide +kernel
    have d : (2:Rat)^100 ≤ 2^388 := by decide +kernel
    rw [show (1:Rat)*2^100 = 2^100 by grind] at ser
    change Within _ (_*(2:Rat)^388)
    generalize (2:Rat)^388 = k at *
    generalize (2:Rat)^100 = o at *
    have a := Rat.mul_le_mul_of_nonneg_left all.1 (Rat.le_of_lt k0)
    have b := Rat.mul_le_mul_of_nonneg_left all.2 (Rat.le_of_lt k0)
    have c := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt k0)
    obtain ⟨s1, s2⟩ := ser
    constructor <;> grind
  have low : -(((g + 62*2^109)*2^388 : Nat) : Int) ≤ Y*2^100 - Q := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg, Rat.intCast_natCast]; exact bound.1
  have high : Y*2^100 - Q ≤ (((g + 62*2^109)*2^388 : Nat) : Int) := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_natCast]; exact bound.2
  clear bound K all ser
  omega

/-! The main branch. -/

/-- `log10 2` as the C function stores it. -/
def lg2DF : DF := ⟨0x3e9a209b#32, 0xb2760860#32⟩

/-- The pair before the last addition. -/
def mainPair (x : W) : DF := asif_df_mul (asif_mc_log2_df (pairOf x)) lg2DF

def mainC (x : W) : W := fadd (mainPair x).hi (mainPair x).lo

/-- The rounded result of the main branch, without the table of hard cases. -/
def roundC (m : Nat) (l : W) (e : Int) : W :=
  fadd (sumC ((m+2^16)/2^17) m l (Log2.expWord e)).hi (sumC ((m+2^16)/2^17) m l (Log2.expWord e)).lo

theorem pair_hi {x : W} (hx : inMain x) : (pairOf x).hi = hiOf x := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; unfold inMain at hx; omega
  obtain ⟨vc1, vc2, vc3⟩ := val_code x
  unfold pairOf hiOf
  cases h : huge x
  · rw [Log2p1.huge_iff, decide_eq_false_iff_not] at h
    unfold inMain at hx
    have v2 : value F.n 0x3f7fffff = 2^149 - 2^125 := by decide +kernel
    have v3 : value F.n 0x7effffff = 2^276 - 2^252 := by decide +kernel
    have r : 2^125 ≤ 2^149 + val x ∧ val x ≤ 2^276 - 2^252 := by
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩
      · have p := vc2 (by omega)
        have s2 := value_le.mpr (show x.toNat % 2^31 ≤ 0x7effffff by omega)
        omega
      · have q := vc3 (by omega)
        have s2 := value_le.mpr (show x.toNat % 2^31 ≤ 0x3f7fffff by omega)
        omega
    exact (Log2p1.pair_facts fx r.1 r.2).1
  · rfl

/-- **The main branch** on the fields of the pair `1 + x`. -/
theorem main_round {x : W} (hx : inMain x) : mainC x = roundC ((hiOf x).toNat % 2^23)
    (fmul (pairOf x).lo (downWord ((((hiOf x).toNat/2^23 : Nat) : Int) - 127))) ((((hiOf x).toNat/2^23 : Nat) : Int) - 127) := by
  have sp := Log2p1.main_split hx
  have h1 := sp.lo
  have h2 := sp.hi
  unfold mainC mainPair
  rw [Log2p1.log2_main (y := pairOf x) (E := (((hiOf x).toNat/2^23 : Nat) : Int) - 127) (m := (hiOf x).toNat % 2^23)
    (by rw [pair_hi hx]; omega) (Nat.mod_lt _ (by decide)) (by omega) (by omega)]
  rfl

end AsIf.Log10p1
