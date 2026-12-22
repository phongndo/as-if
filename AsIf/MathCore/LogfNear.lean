import AsIf.MathCore.LogfLink

/-! The unrounded result of `logf` is close to the polynomial, for every significand and exponent. -/

namespace AsIf.Logf
open Program MathCore EFT EFT.Lane Real32 Model Model.Model LogTools
open Log2 (reciprocals table raised cellLo cellHi reduceC significand cell reduction)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- `m*I - 2^8` for the significand `2^23+m`: the reduced argument in units of `2^-31`. -/
def arg (j m : Nat) : Int := (((2^23+m)*reciprocals.getD j 0 : Nat) : Int) - 2^31

/-- The logarithm of an input, in units of `2^-448`. -/
def target (j m : Nat) (e : Int) : Int :=
  centers.getD j 0*2^348 + Poly.eval (raised 0 coeffs) (arg j m) + e*(ln2*2^348)

/-- The unrounded result. -/
def sumC (j m : Nat) (e : W) : DF :=
  tailC (bodyC (reduceC (significand m) (ASIF_LOG2_INVC.getD j 0)))
    ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ e

/-- The error analysis and the last bits of the comparison, in units of `2^-448`. -/
def margin (e : Int) : Nat := (gap e + 2^109 + 2^110 + 2^101)*2^288

/-- `centers` is `log 2` times `table`. -/
theorem centers_table : ∀ j < 65, (table.getD j 0*ln2 - centers.getD j 0*2^100).natAbs ≤ 2^102 := by
  decide +kernel

theorem table_low : ∀ j < 65, 1 ≤ j → (val (ASIF_LOG2_HI.getD j 0)*2^11 - 51*2^160/100).natAbs ≤ 49*2^160/100+1 := by
  decide +kernel

theorem table_high : ∀ j < 63, (val (ASIF_LOG2_HI.getD j 0)*2^11 - 49*2^160/100).natAbs ≤ 49*2^160/100 := by
  decide +kernel

/-- Close to 1 the C function takes another path. -/
def Away (j : Nat) (e : Int) : Prop := (e = 0 → 1 ≤ j) ∧ (e = -1 → j < 63)

/-- **The unrounded result is close to the polynomial.** -/
theorem sum_near {j m : Nat} (hj : j < 65) (lo : cellLo j ≤ m) (hi : m < cellHi j) {e : Int} {w : W}
    (e1 : -149 ≤ e) (e2 : e < 128) (away : Away j e) (fw : finite w) (vw : val w = e*2^149) :
    let s := sumC j m w
    finite s.hi ∧ finite s.lo ∧ ((val s.hi + val s.lo)*((2^299 : Nat) : Int) - target j m e).natAbs + 2^368 <
      margin e := by
  have m23 : m < 2^23 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have near : (arg j m).natAbs ≤ 77*2^18 := Log2.near_center hj lo hi
  have th : Within (rv (ASIF_LOG2_HI.getD j 0)*unit - ((wide e).getD 2 (0, 0)).1) ((wide e).getD 2 (0, 0)).2 := by
    have c := (cell hj).hi_in
    rw [Log2.rv_unit, ← Rat.intCast_sub]
    apply Log2.within_int
    unfold wide
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases z : e = 0
    · rw [ite_eq_left z]; exact table_low j hj (away.1 z)
    · rw [ite_eq_right z]
      by_cases o : e = -1
      · rw [ite_eq_left o]; exact table_high j (away.2 o)
      · rw [ite_eq_right o]; exact c
  have ct := centers_table j hj
  obtain ⟨fc, fhi, flo, vc, I1, I2, -, lo_in, sum, -, -⟩ := cell hj
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  unfold sumC margin target
  rw [Log2.reduce_eq]
  unfold arg at *
  generalize significand m = s at *
  generalize ASIF_LOG2_INVC.getD j 0 = c at *
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = l at *
  generalize reciprocals.getD j 0 = I at *
  generalize table.getD j 0 = t at *
  generalize centers.getD j 0 = u at *
  obtain ⟨f8, f10, zs, z1, z2⟩ := Log2.reduce_exact fs fc vs vc (by omega) (by omega) I1 I2 near
  generalize get (run reduction [s, c]) 8 = x at *
  generalize get (run reduction [s, c]) 10 = v at *
  generalize (((2^23+m)*I : Nat) - 2^31 : Int) = X at *
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near (a := x) (b := v)
    ⟨Log2.inside_of f8 (by omega), Log2.inside_of f10 (by omega), trivial⟩
  rw [body_eq]
  dsimp only
  generalize get (run body [x, v]) 108 = p at *
  generalize get (run body [x, v]) 110 = q at *
  have ins : Inside [p, q, h, l, w] (wide e) := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, ⟨fhi, th⟩, Log2.inside_of flo lo_in, Log2.inside_of fw ?_, trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
    · rw [vw]; omega
  obtain ⟨k1, k2, tn⟩ := tail_near e1 e2 ins
  rw [tail_eq]
  dsimp only
  generalize get (run tail [p, q, h, l, w]) 38 = y at *
  generalize get (run tail [p, q, h, l, w]) 40 = z at *
  refine ⟨k1, k2, ?_⟩
  -- Collect the errors as rational numbers.
  have arg : rv x + rv v = (X:Rat)/2^31 := by
    have : ((val x + val v : Int) : Rat) = ((X*2^118 : Int) : Rat) := congrArg _ zs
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
  have tab2 : Within (((rv h + rv l)*((ln2:Rat)/2^100) - (u:Rat)/2^100)*unit) ((2^110 + 2^63 : Nat) : Rat) := by
    have c := Log2.within_int ct
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_pow] at c
    have L : Within ((ln2:Rat)/2^100) ((1 : Nat) : Rat) := by constructor <;> decide +kernel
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
    have eq : ((rv h + rv l)*((ln2:Rat)/2^100) - (u:Rat)/2^100)*unit =
        (rv h + rv l - (t:Rat)/2^100)*unit*((ln2:Rat)/2^100) + (t*ln2 - u*2^100)/2^40 := by
      rw [k4]; grind
    rw [eq]
    clear eq tn pn th ct sum b
    generalize (ln2 : Rat) = L at *
    generalize ((2^110 : Nat) : Rat) = K at *
    unfold Within at *
    constructor <;> grind
  have ser := Log2.raised_series X coeffs 0 (by decide)
  have ev : rv w = e := by unfold rv; rw [vw]; push_cast; grind
  rw [ev] at tn
  have all := (tn.add pn).add tab2
  generalize series coeffs ((X:Rat)/2^31) = f at *
  generalize Poly.eval (raised 0 coeffs) X = P at *
  generalize gap e = g at *
  generalize ln2 = L at *
  clear tn pn tab tab2 arg zs z1 z2 near k1 k2 ins p1 p2 g1 g2 f8 f10 sum lo_in vs vc th ct
  have K : ((((val y + val z)*((2^299 : Nat) : Int) - (u*2^348 + P + e*(L*2^348)) : Int)) : Rat) =
      2^288*((rv y + rv z - ((rv p + rv q) + ((rv h + rv l) + e)*((L:Rat)/2^100)))*unit + (rv p + rv q - f)*unit +
        ((rv h + rv l)*((L:Rat)/2^100) - (u:Rat)/2^100)*unit) := by
    have a1 : (2:Rat)^299 = 2^288*2^11 := rat_pow_add 2 288 11
    have a2 : (2:Rat)^348 = 2^288*2^60 := rat_pow_add 2 288 60
    have a3 : (2:Rat)^448 = 2^288*2^160 := rat_pow_add 2 288 160
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_add, Rat.intCast_add,
      Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, ser, Rat.intCast_natCast, Rat.natCast_pow, Rat.intCast_pow]
    change _*(2:Rat)^299 - (_*(2:Rat)^348 + (2:Rat)^448*_ + _*(_*(2:Rat)^348)) = _
    rw [a1, a2, a3]
    unfold rv unit
    generalize (2:Rat)^288 = K
    grind
  -- Back to integers.
  generalize (val y + val z)*((2^299 : Nat) : Int) - (u*2^348 + P + e*(L*2^348)) = d at *
  have bound : Within (d:Rat) (((g + 2^109 + (2^110 + 2^63))*2^288 : Nat) : Rat) := by
    rw [K, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add, Rat.natCast_add]
    have k0 := pow_two_pos 288
    change Within _ (_*(2:Rat)^288)
    generalize (2:Rat)^288 = k at *
    have a := Rat.mul_le_mul_of_nonneg_left all.1 (Rat.le_of_lt k0)
    have b := Rat.mul_le_mul_of_nonneg_left all.2 (Rat.le_of_lt k0)
    constructor <;> grind
  obtain ⟨N, hN⟩ : ∃ N, N = (g + 2^109 + (2^110 + 2^63))*2^288 := ⟨_, rfl⟩
  rw [← hN] at bound
  have low : -(N : Int) ≤ d := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg, Rat.intCast_natCast]; exact bound.1
  have high : d ≤ (N : Int) := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_natCast]; exact bound.2
  omega

end AsIf.Logf
