import AsIf.MathCore.Log2Near

/-!
`asif_mc_log2_df` for a pair `y = y.hi + y.lo`. The reduction multiplies the pair `(mh, ml)`, the
significand of `y.hi` and `y.lo` scaled alike, by the reciprocal of a cell. Its error is bounded per
cell. The polynomial and the last additions are those of `log2f`.
-/

namespace AsIf.Log2p1
open Program MathCore EFT EFT.Lane Real32 Model Model.Model LogTools
open Log2 (reciprocals table cellLo cellHi coeffs gaps exponents significand)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- Registers 0, 1 and 2 hold `mh`, `ml` and the reciprocal; 14 and 16 the reduced argument. -/
def reduction : List Op := [
  .const 0xbf800000#32, .mul 0 2, .neg 4, .fused 0 2 5, .fused 1 2 6, .add 4 7, .sub 8 4,
  .sub 7 9, .twoSum 8 3, .add 12 10, .add 11 13, .sub 14 11, .sub 13 15]

/-- The reduced argument, as in the C function. -/
def reduceC (h l c : W) : DF := asif_df_add_f (asif_df_mul_f ⟨h, l⟩ c) (fneg 0x3f800000#32)

set_option maxHeartbeats 4000000 in
theorem reduce_eq (h l c : W) :
    reduceC h l c = ⟨get (run reduction [h, l, c]) 14, get (run reduction [h, l, c]) 16⟩ := rfl

/-- The significands of cell `j`, `|ml| ≤ 2^-24`, and the reciprocal, in units of `2^-160`. -/
def ranges (j : Nat) : List (Int × Nat) :=
  [((2^24 + cellLo j + cellHi j : Nat)*2^136, (cellHi j - cellLo j)*2^136), (0, 2^136),
    ((reciprocals.getD j 0 : Nat)*2^152, 0)]

/-- The error of the reduction, in units of `2^-160`. -/
def redGap : Nat := 2^116

/-- The reduced argument is small and within `redGap` of `(mh + ml)*c - 1`. -/
noncomputable def reduceOk (T : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 14).size (77*2^147) && Nat.ble (at' ms 16).size (2^130) &&
  gapOk T redGap ms 14 16 ((((at' ms 0).add (at' ms 1)).mul T (at' ms 2)).add (Model.const (-2^160)))

theorem reduction_analysis :
    (List.range 65).all (fun j => analyze (2^90) reduction (ranges j) (reduceOk (2^90))) = true := by
  decide +kernel

/-- **The reduction**, for a significand of cell `j` and `|ml| ≤ 2^-24`. -/
theorem reduce_near {j m : Nat} (hj : j < 65) (lo : cellLo j ≤ m) (hi : m < cellHi j) {l : W}
    (fl : finite l) (hl : (val l).natAbs ≤ 2^125) :
    let z := reduceC (significand m) l (ASIF_LOG2_INVC.getD j 0)
    Inside [z.hi, z.lo] Log2.small ∧
      Within ((rv z.hi + rv z.lo - ((rv (significand m) + rv l)*rv (ASIF_LOG2_INVC.getD j 0) +
        ((-2^160 : Int) : Rat)/unit))*unit) redGap := by
  have m23 : m < 2^23 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := Log2.cell hj
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  have ins : Inside [significand m, l, ASIF_LOG2_INVC.getD j 0] (ranges j) := by
    have ch : cellHi j ≤ 2^23 := Nat.min_le_right _ _
    refine ⟨Log2.inside_of fs ?_, Log2.inside_of fl ?_, Log2.inside_of fc ?_, trivial⟩
    · rw [vs]
      have e : ((2^23+m : Nat) : Int)*2^126*2^11 - ((2^24 + cellLo j + cellHi j : Nat) : Int)*2^136 =
          (2*(m : Int) - cellLo j - cellHi j)*2^136 := by omega
      have key : (2*(m : Int) - cellLo j - cellHi j).natAbs ≤ cellHi j - cellLo j := by omega
      rw [e, Int.natAbs_mul, show ((2:Int)^136).natAbs = 2^136 from rfl]
      exact Nat.mul_le_mul_right _ key
    · omega
    · rw [vc]; omega
  have ok := List.all_eq_true.mp reduction_analysis j (List.mem_range.mpr hj)
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound ok (by rw [show (ranges j).length = 3 from rfl]; decide) ins
  simp only [reduceOk, Bool.and_eq_true] at ok
  obtain ⟨⟨s14, s16⟩, gap⟩ := ok
  have h0 := (f.2 0).2
  have h1 := (f.2 1).2
  have h2 := (f.2 2).2
  rw [get_run reduction (by simp)] at h0 h1 h2
  have g := gap_sound bd f (Model.add_sound (mul_sound bd (2^90) (Model.add_sound h0 h1) h2)
    (const_sound (-2^160))) gap
  dsimp only
  rw [reduce_eq]
  dsimp only
  refine ⟨⟨⟨(f.2 14).1, ?_⟩, ⟨(f.2 16).1, ?_⟩, trivial⟩, g⟩
  · have := reg_bound bd f s14
    rwa [show rv (get (run reduction [significand m, l, ASIF_LOG2_INVC.getD j 0]) 14)*unit - ((0:Int) : Rat) =
      rv (get (run reduction [significand m, l, ASIF_LOG2_INVC.getD j 0]) 14)*unit by rw [Rat.intCast_zero]; grind]
  · have := reg_bound bd f s16
    rwa [show rv (get (run reduction [significand m, l, ASIF_LOG2_INVC.getD j 0]) 16)*unit - ((0:Int) : Rat) =
      rv (get (run reduction [significand m, l, ASIF_LOG2_INVC.getD j 0]) 16)*unit by rw [Rat.intCast_zero]; grind]

/-! The polynomial moves little when its argument does. -/

/-- A bound for `|series l x|` when `|x| ≤ B`. -/
def sizeQ (B : Rat) : List Int → Rat
  | [] => 0
  | c::l => (c.natAbs : Rat)/2^100 + B*sizeQ B l

/-- A bound for `(series l a - series l b)/(a - b)` when `|a|, |b| ≤ B`. -/
def slopeQ (B : Rat) : List Int → Rat
  | [] => 0
  | _::l => sizeQ B l + B*slopeQ B l

theorem series_size {B x : Rat} (hx : Within x B) (l : List Int) : Within (series l x) (sizeQ B l) := by
  induction l with
  | nil => simp only [series, sizeQ]; exact ⟨by decide, by decide⟩
  | cons c l ih =>
    simp only [series, sizeQ]
    have a : Within ((c:Rat)/2^100) ((c.natAbs:Rat)/2^100) := by
      have c1 : (((-(c.natAbs : Int)) : Int) : Rat) ≤ (c : Rat) := Rat.intCast_le_intCast.mpr (by omega)
      have c2 : (c : Rat) ≤ ((c.natAbs : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
      rw [Rat.intCast_neg, Rat.intCast_natCast] at c1
      rw [Rat.intCast_natCast] at c2
      have w2 : Within ((1:Rat)/2^100) ((1:Rat)/2^100) := ⟨by decide +kernel, Rat.le_refl⟩
      have := (show Within (c:Rat) (c.natAbs:Rat) from ⟨c1, c2⟩).mul w2
      rwa [show (c:Rat)*(1/2^100) = c/2^100 by grind,
        show (c.natAbs:Rat)*(1/2^100) = c.natAbs/2^100 by grind] at this
    exact a.add (hx.mul ih)

theorem series_slope {B a b d : Rat} (ha : Within a B) (hb : Within b B) (hd : Within (a - b) d)
    (l : List Int) : Within (series l a - series l b) (slopeQ B l * d) := by
  induction l with
  | nil => simp only [series, slopeQ]; constructor <;> grind
  | cons c l ih =>
    have e : series (c::l) a - series (c::l) b = (a - b)*series l a + b*(series l a - series l b) := by
      simp only [series]; grind
    rw [e]
    have := (hd.mul (series_size ha l)).add (hb.mul ih)
    exact this.mono (by simp only [slopeQ]; grind)

/-- A bound for the reduced arguments, exact or computed. -/
def reach : Rat := 77/2^13 + 1/2^28

theorem slope_small : slopeQ reach coeffs ≤ 3/2 := by decide +kernel

/-! The exact polynomial, in units of `2^-448`. -/

/-- The coefficients of `p(X/2^157)` times `2^1827`, for `p` in units of `2^-100`. -/
def deep : Nat → List Int → List Int
  | _, [] => []
  | i, c::l => c*2^(157*(11-i)) :: deep (i+1) l

theorem deep_series (X : Int) (l : List Int) (i : Nat) (h : i + l.length ≤ 12) :
    (Poly.eval (deep i l) X : Rat) = 2^(157*(11-i)+100)*series l ((X:Rat)/2^157) := by
  induction l generalizing i with
  | nil => simp [deep, Poly.eval, series]
  | cons c l ih =>
    rw [List.length_cons] at h
    simp only [deep, Poly.eval, series]
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, ih (i+1) (by omega), Rat.intCast_pow]
    have a : (2:Rat)^(157*(11-i)+100) = 2^(157*(11-i))*2^100 := rat_pow_add 2 _ 100
    rw [Rat.mul_add]
    congr 1
    · rw [a]; push_cast; grind
    · cases l with
      | nil => simp only [series, Rat.mul_zero]
      | cons d l =>
        simp only [List.length_cons] at h
        have b : (2:Rat)^(157*(11-i)+100) = 2^(157*(11-(i+1))+100)*2^157 := by
          rw [← rat_pow_add]; congr 1; omega
        rw [b]; have p := pow_two_pos 157; grind

/-- `2^448` times the polynomial at `X/2^157`, rounded down. -/
def serInt (X : Int) : Int := Poly.eval (deep 0 coeffs) X / 2^1379

theorem serInt_near (X : Int) : Within ((serInt X : Rat) - 2^448*series coeffs ((X:Rat)/2^157)) 1 := by
  have d := deep_series X coeffs 0 (by decide)
  have k : (2:Rat)^(157*(11-0)+100) = 2^1379*2^448 := by rw [← rat_pow_add]
  rw [k] at d
  unfold serInt
  generalize Poly.eval (deep 0 coeffs) X = N at *
  have lo := Int.ediv_mul_le N (show (2:Int)^1379 ≠ 0 by
    set_option exponentiation.threshold 2000 in decide)
  have hi := Int.lt_ediv_add_one_mul_self N (show (0:Int) < 2^1379 by
    set_option exponentiation.threshold 2000 in decide)
  generalize N / 2^1379 = q at *
  have p := pow_two_pos 1379
  have lo : ((q*2^1379 : Int) : Rat) ≤ N := Rat.intCast_le_intCast.mpr lo
  have hi : (N : Rat) ≤ (((q+1)*2^1379 : Int) : Rat) := Rat.intCast_le_intCast.mpr (Int.le_of_lt hi)
  have two : ((2:Int) : Rat) = 2 := rfl
  rw [Rat.intCast_mul, Rat.intCast_pow, two] at lo
  rw [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_one, Rat.intCast_pow, two] at hi
  generalize series coeffs ((X:Rat)/2^157) = s at *
  rw [d] at lo hi
  generalize (2:Rat)^1379 = P at *
  constructor
  · have : 2^448*s*P ≤ (q+1)*P := by grind
    have := Rat.le_of_mul_le_mul_right this p
    grind
  · have : q*P ≤ 2^448*s*P := by grind
    have := Rat.le_of_mul_le_mul_right this p
    grind

/-- The reduced argument `z = Z/2^157` of the significand `1 + m/2^23` and the low word `v/2^149`. -/
def zArg (j m : Nat) (v : Int) : Int := (((2^23+m : Nat) : Int)*2^126 + v)*(reciprocals.getD j 0 : Nat) - 2^157

/-- The exact polynomial for a pair, in units of `2^-448`. -/
def target (j m : Nat) (v e : Int) : Int := table.getD j 0*2^348 + serInt (zArg j m v) + e*2^448

/-- The unrounded result for the significand `1 + m/2^23`, the low word `l` and the exponent word `w`. -/
def sumC (j m : Nat) (l w : W) : DF :=
  Log2.tailC (Log2.bodyC (reduceC (significand m) l (ASIF_LOG2_INVC.getD j 0)))
    ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ w

theorem within_div {x r : Rat} (h : Within (x*unit) r) : Within x (r/unit) := by
  have up := unit_pos
  constructor
  · have : -(r/unit)*unit ≤ x*unit := by rw [show -(r/unit)*unit = -r by grind]; exact h.1
    exact Rat.le_of_mul_le_mul_right this up
  · have : x*unit ≤ r/unit*unit := by rw [show r/unit*unit = r by grind]; exact h.2
    exact Rat.le_of_mul_le_mul_right this up

/-- The distance from the target that the walks allow, in units of `2^-448`. -/
def margin (i : Nat) : Nat := (gaps.getD i 0 + 3*2^109 + 2^110 + 3*2^115)*2^288 + 2^368 + 2

/-- **The unrounded result is close to the exact polynomial.** -/
theorem sum_near {j m : Nat} (hj : j < 65) (lo : cellLo j ≤ m) (hi : m < cellHi j) {l : W}
    (fl : finite l) (hl : (val l).natAbs ≤ 2^125) {e : Int} {w : W} (fw : finite w) (vw : val w = e*2^149)
    {i : Nat} (hi9 : i < 9) {x : Int × Nat} (hx : x ∈ exponents i) (he : (e*2^160 - x.1).natAbs ≤ x.2) :
    let s := sumC j m l w
    finite s.hi ∧ finite s.lo ∧
      ((val s.hi + val s.lo)*((2^299 : Nat) : Int) - target j m (val l) e).natAbs + 2^368 < margin i := by
  have m23 : m < 2^23 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  obtain ⟨fc, fhi, flo, vc, I1, I2, hi_in, lo_in, sum, -, -⟩ := Log2.cell hj
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  obtain ⟨⟨⟨f14, w14⟩, ⟨f16, w16⟩, -⟩, red⟩ := reduce_near hj lo hi fl hl
  unfold sumC target margin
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
  have ins : Inside [p, q, h, c, w] (Log2.wide x.1 x.2) := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, Log2.inside_of fhi hi_in, Log2.inside_of flo lo_in, Log2.inside_of fw ?_, trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
    · rw [vw]; omega
  obtain ⟨k1, k2, tn⟩ := Log2.tail_near hi9 hx ins
  rw [Log2.tail_eq]
  dsimp only
  generalize get (run Log2.tail [p, q, h, c, w]) 20 = y at *
  generalize get (run Log2.tail [p, q, h, c, w]) 22 = y' at *
  refine ⟨k1, k2, ?_⟩
  -- The argument moves the polynomial by at most `3/2*redGap`.
  have up := unit_pos
  have wz : Within (rv u + rv v) (77/2^13 + 1/2^30) := by
    have w14' : Within (rv u*unit - ((0:Int) : Rat)) ((77*2^147 : Nat) : Rat) := w14
    have w16' : Within (rv v*unit - ((0:Int) : Rat)) ((2^130 : Nat) : Rat) := w16
    rw [show rv u*unit - ((0:Int) : Rat) = rv u*unit by rw [Rat.intCast_zero]; grind] at w14'
    rw [show rv v*unit - ((0:Int) : Rat) = rv v*unit by rw [Rat.intCast_zero]; grind] at w16'
    exact ((within_div w14').add (within_div w16')).mono (by unfold unit; decide +kernel)
  have dz : Within (rv u + rv v - (Z:Rat)/2^157) (redGap/unit) := within_div red
  have wr : Within ((Z:Rat)/2^157) reach := by
    have := wz.add dz.neg
    rw [show rv u + rv v + -(rv u + rv v - (Z:Rat)/2^157) = (Z:Rat)/2^157 by grind] at this
    exact this.mono (by unfold reach redGap unit; decide +kernel)
  have lip := series_slope (wz.mono (by unfold reach; decide +kernel)) wr dz coeffs
  have lip : Within ((series coeffs (rv u + rv v) - series coeffs ((Z:Rat)/2^157))*unit) ((3*2^115 : Nat) : Rat) := by
    have := lip.mul (show Within unit unit from ⟨by unfold unit; decide +kernel, Rat.le_refl⟩)
    refine this.mono ?_
    have s := Rat.mul_le_mul_of_nonneg_right slope_small
      (show (0:Rat) ≤ redGap by unfold redGap; decide +kernel)
    have e : slopeQ reach coeffs * (redGap/unit) * unit = slopeQ reach coeffs * redGap := by grind
    rw [e]
    refine Rat.le_trans s ?_
    unfold redGap; decide +kernel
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
  have ser := serInt_near Z
  have all := ((tn.add pn).add tab).add lip
  generalize series coeffs (rv u + rv v) = f at *
  generalize series coeffs ((Z:Rat)/2^157) = f' at *
  generalize serInt Z = S at *
  generalize table.getD j 0 = t at *
  generalize gaps.getD i 0 = g at *
  clear tn pn tab red dz wz wr ins zr sum hi_in lo_in
  have K : ((((val y + val y')*((2^299 : Nat) : Int) - (t*2^348 + S + e*2^448) : Int)) : Rat) =
      2^288*((rv y + rv y' - (rv p + rv q + (rv h + rv c) + e))*unit + (rv p + rv q - f)*unit +
        (rv h + rv c - (t:Rat)/2^100)*unit + (f - f')*unit) - ((S:Rat) - 2^448*f') := by
    have a1 : (2:Rat)^299 = 2^288*2^11 := rat_pow_add 2 288 11
    have a2 : (2:Rat)^348 = 2^288*2^60 := rat_pow_add 2 288 60
    have a3 : (2:Rat)^448 = 2^288*2^160 := rat_pow_add 2 288 160
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_add, Rat.intCast_add,
      Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.intCast_pow,
      Rat.intCast_pow]
    change _*(2:Rat)^299 - (_*(2:Rat)^348 + _ + _*(2:Rat)^448) = _
    rw [a1, a2, a3]
    unfold rv unit
    generalize (2:Rat)^288 = K
    grind
  generalize (val y + val y')*((2^299 : Nat) : Int) - (t*2^348 + S + e*2^448) = d at *
  have bound : Within (d:Rat) (((g + 3*2^109 + 2^110 + 3*2^115)*2^288 + 1 : Nat) : Rat) := by
    rw [K, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add, Rat.natCast_add,
      Rat.natCast_add]
    have k0 := pow_two_pos 288
    obtain ⟨c1, c2⟩ := ser
    change Within _ ((_ + _ + _ + _)*(2:Rat)^288 + ((1:Nat):Rat))
    rw [show ((1:Nat):Rat) = 1 from rfl]
    have a := Rat.mul_le_mul_of_nonneg_left all.1 (Rat.le_of_lt k0)
    have b := Rat.mul_le_mul_of_nonneg_left all.2 (Rat.le_of_lt k0)
    generalize (2:Rat)^288 = k at *
    constructor <;> grind
  obtain ⟨N, hN⟩ : ∃ N, N = (g + 3*2^109 + 2^110 + 3*2^115)*2^288 + 1 := ⟨_, rfl⟩
  rw [← hN] at bound
  have low : -(N : Int) ≤ d := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg, Rat.intCast_natCast]; exact bound.1
  have high : d ≤ (N : Int) := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_natCast]; exact bound.2
  omega

end AsIf.Log2p1
