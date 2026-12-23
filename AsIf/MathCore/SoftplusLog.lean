import AsIf.MathCore.Log2Near

/-!
`asif_mc_log2_df` for a pair `y` with `1 ≤ y.hi ≤ 2`. After the reduction the arithmetic is that of `log2f`. Here the
reduced argument is any small pair, and the result is shown to be normalized.
-/

namespace AsIf.Softplus
open Real32 Model Model.Model MathCore Program EFT EFT.Lane LogTools
open AsIf.Log2 (bodyC tailC body tail wide small coeffs reciprocals tailOk body_near body_eq tail_eq table significand)

set_option maxRecDepth 10000
set_option Elab.async false

/-- The reduced argument `m*c - 1` for a pair `m`. -/
def reduced (m : DF) (c : W) : DF := asif_df_add_f (asif_df_mul_f m c) (fneg 0x3f800000#32)

/-- The result for a significand, a cell and an exponent. -/
def rest (z : DF) (j : Nat) (e : W) : DF := tailC (bodyC z) ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ e

theorem log2_parts {y : DF} {e mant : W} (he : (y.hi >>> 23) - 127#32 = e) (hm : y.hi &&& 0x7fffff#32 = mant)
    (r : (BitVec.sle (-126#32) e && BitVec.sle e 127#32) = true) : asif_mc_log2_df y =
      rest (reduced ⟨0x3f800000#32 ||| mant, fmul y.lo ((127#32 - e) <<< 23)⟩
        (ASIF_LOG2_INVC.getD ((mant + 0x10000#32) >>> 17).toNat 0)) ((mant + 0x10000#32) >>> 17).toNat (ofInt e) := by
  unfold asif_mc_log2_df
  dsimp only
  rw [he, hm, r]
  rfl

/-- `1 ≤ y.hi < 2`. -/
theorem log2_low {y : DF} {m : Nat} (code : y.hi.toNat = 127*2^23 + m) (m23 : m < 2^23) :
    asif_mc_log2_df y = rest (reduced ⟨significand m, fmul y.lo 0x3f800000#32⟩
      (ASIF_LOG2_INVC.getD ((m+2^16)/2^17) 0)) ((m+2^16)/2^17) 0#32 := by
  have he : (y.hi >>> 23) - 127#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hm : y.hi &&& 0x7fffff#32 = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq
    rw [frac_eq, toNat_small (by omega)]; omega
  have hs : 0x3f800000#32 ||| BitVec.ofNat 32 m = significand m := by
    apply BitVec.eq_of_toNat_eq
    unfold significand
    rw [or_eq_add (k := 23) (by rw [toNat_small (by omega)]; exact m23) (by decide), toNat_small (by omega),
      toNat_small (by omega)]
    exact (toNat_small (by omega)).symm
  have hj : ((BitVec.ofNat 32 m + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, toNat_small (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [log2_parts he hm (by decide), hs, hj, show (127#32 - 0#32) <<< 23 = 0x3f800000#32 by decide,
    show ofInt 0#32 = 0#32 by decide +kernel]

/-- `y.hi = 2`. -/
theorem log2_two {y : DF} (h : y.hi = 0x40000000#32) : asif_mc_log2_df y =
    rest (reduced ⟨0x3f800000#32, fmul y.lo 0x3f000000#32⟩ (ASIF_LOG2_INVC.getD 0 0)) 0 0x3f800000#32 := by
  rw [log2_parts (e := 1#32) (mant := 0#32) (by rw [h]; decide) (by rw [h]; decide) (by decide),
    show 0x3f800000#32 ||| 0#32 = 0x3f800000#32 by decide, show (127#32 - 1#32) <<< 23 = 0x3f000000#32 by decide,
    show ((0#32 + 0x10000#32) >>> 17).toNat = 0 by decide, show ofInt 1#32 = 0x3f800000#32 by decide +kernel]

/-- The first entry of the table belongs to the reciprocal 1. -/
theorem first_entry : ASIF_LOG2_INVC.getD 0 0 = 0x3f800000#32 ∧ ASIF_LOG2_HI.getD 0 0 = 0#32 ∧
    ASIF_LOG2_LO.getD 0 0 = 0#32 := by decide +kernel

/-- The center of a cell, with room for the low word. -/
theorem centers_room : ∀ j < 65,
    ((((2^23+Log2.cellLo j)*reciprocals.getD j 0 : Nat) : Int) - 2^31).natAbs ≤ 77*2^18 - 2^12 ∧
    ((((2^23+Log2.cellHi j)*reciprocals.getD j 0 : Nat) : Int) - 2^31).natAbs ≤ 77*2^18 - 2^12 := by decide +kernel

theorem near_center {m : Nat} (m23 : m < 2^23) :
    ((((2^23+m)*reciprocals.getD ((m+2^16)/2^17) 0 : Nat) : Int) - 2^31).natAbs ≤ 77*2^18 - 2^12 := by
  obtain ⟨a, b⟩ := centers_room ((m+2^16)/2^17) (by omega)
  have lo : Log2.cellLo ((m+2^16)/2^17) ≤ m := by unfold Log2.cellLo; omega
  have hi : m ≤ Log2.cellHi ((m+2^16)/2^17) := by unfold Log2.cellHi; omega
  generalize reciprocals.getD ((m+2^16)/2^17) 0 = I at *
  have a' := Nat.mul_le_mul_right I (show 2^23+Log2.cellLo ((m+2^16)/2^17) ≤ 2^23+m by omega)
  have b' := Nat.mul_le_mul_right I (show 2^23+m ≤ 2^23+Log2.cellHi ((m+2^16)/2^17) by omega)
  omega

/-! The sum. -/

/-- The words of the last fast two-sum are finite, and the second is small. -/
noncomputable def lastOk (gap : Nat) (ms : List Model) : Bool :=
  tailOk (2^90) gap ms && Nat.ble (at' ms 19).size (2^150) && Nat.ble (at' ms 17).size (2^170)

/-- Exponent 0, with any table entry. -/
theorem last_low : analyze (2^90) tail (wide 0 0) (lastOk (2^116)) = true := by decide +kernel

/-- Exponent 1, with the first table entry. -/
def wide1 : List (Int × Nat) := [(0, 61*2^148), (0, 2^130), (0, 0), (0, 0), (2^160, 0)]
theorem last_two : analyze (2^90) tail wide1 (lastOk (2^117)) = true := by decide +kernel

/-- The last step of `tailC` is a fast two-sum. -/
theorem tail_last (p T : DF) (e : W) : tailC p T e =
    asif_df_fast2sum (get (run tail [p.hi, p.lo, T.hi, T.lo, e]) 17)
      (get (run tail [p.hi, p.lo, T.hi, T.lo, e]) 19) := by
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
  rw [show [a, b, c, d, e].length = 5 from rfl] at h
  clear old
  generalize run tail [a, b, c, d, e] = R at *
  subst h0 h1 h2 h3 h4
  simp only [tail, Steps, Step, width, Nat.reduceAdd, and_true] at h
  simp only [asif_df_add, asif_df_add_f, asif_df_fast2sum, h]

/-- What the last steps give. `T` is the table entry and `E` the exponent. -/
structure Last (r : DF) (v : Rat) (gap : Nat) : Prop where
  parts : ∃ S c : W, r = asif_df_fast2sum S c ∧ finite S ∧ finite c ∧ Within (rv c*unit) (2^150 : Nat) ∧
    Within (rv S*unit) (2^170 : Nat)
  hi : finite r.hi
  lo : finite r.lo
  near : Within ((rv r.hi + rv r.lo - v)*unit) gap

theorem last_of {p q h l w : W} {ranges : List (Int × Nat)} {gap : Nat} (len : ranges.length = 5)
    (ok : analyze (2^90) tail ranges (lastOk gap) = true) (ins : Inside [p, q, h, l, w] ranges) :
    Last (tailC ⟨p, q⟩ ⟨h, l⟩ w) ((rv p + rv q) + (rv h + rv l) + rv w) gap := by
  obtain ⟨ρ, ms, bd, f, ok⟩ := analyze_sound ok (by rw [len]; decide) ins
  have old (k : Nat) (lt : k < 5) := (f.2 k).2
  have h0 := old 0 (by decide)
  have h1 := old 1 (by decide)
  have h2 := old 2 (by decide)
  have h3 := old 3 (by decide)
  have h4 := old 4 (by decide)
  clear old
  rw [get_run tail (by simp)] at h0 h1 h2 h3 h4
  unfold lastOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  have tn := gap_sound bd f (Model.add_sound (Model.add_sound
    (Model.add_sound h0 h1) (Model.add_sound h2 h3)) h4) ok.1.1
  have k1 : finite (get (run tail [p, q, h, l, w]) 20) := (f.2 20).1
  have k2 : finite (get (run tail [p, q, h, l, w]) 22) := (f.2 22).1
  have k3 : finite (get (run tail [p, q, h, l, w]) 17) := (f.2 17).1
  have k4 : finite (get (run tail [p, q, h, l, w]) 19) := (f.2 19).1
  have b3 := reg_bound bd f ok.1.2
  have b4 := reg_bound bd f ok.2
  have e := tail_eq ⟨p, q⟩ ⟨h, l⟩ w
  have s := tail_last ⟨p, q⟩ ⟨h, l⟩ w
  dsimp only at e s
  clear f bd h0 h1 h2 h3 h4
  generalize get (run tail [p, q, h, l, w]) 17 = S at *
  generalize get (run tail [p, q, h, l, w]) 19 = c at *
  generalize get (run tail [p, q, h, l, w]) 20 = y at *
  generalize get (run tail [p, q, h, l, w]) 22 = z at *
  refine ⟨⟨S, c, s, k3, k4, b3, b4⟩, ?_, ?_, ?_⟩ <;> rw [e] <;> assumption

theorem rv_zero : rv 0#32 = 0 := by decide +kernel
theorem rv_one : rv 0x3f800000#32 = 1 := by decide +kernel

/-- **The logarithm after the reduction**, for exponent 0. The unit of the error is `2^-160`. -/
theorem rest_low {z : DF} (hz : Inside [z.hi, z.lo] small) {j : Nat} (hj : j < 65) :
    Last (rest z j 0#32) (series coeffs (rv z.hi + rv z.lo) + (table.getD j 0 : Rat)/2^100) (2^116 + 3*2^109 + 2^110) := by
  obtain ⟨fc, fhi, flo, vc, I1, I2, hi_in, lo_in, sum, -, -⟩ := Log2.cell hj
  obtain ⟨x, v⟩ := z
  dsimp only at hz ⊢
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near (a := x) (b := v) hz
  unfold rest
  rw [body_eq]
  dsimp only
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = l at *
  generalize table.getD j 0 = t at *
  generalize get (run body [x, v]) 107 = p at *
  generalize get (run body [x, v]) 109 = q at *
  have ins : Inside [p, q, h, l, 0#32] (wide 0 0) := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, Log2.inside_of fhi hi_in, Log2.inside_of flo lo_in,
      Log2.inside_of (by unfold finite; decide) (by decide +kernel), trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
  obtain ⟨parts, k1, k2, tn⟩ := last_of rfl last_low ins
  refine ⟨parts, k1, k2, ?_⟩
  generalize tailC ⟨p, q⟩ ⟨h, l⟩ 0#32 = r at *
  have tab : Within ((rv h + rv l - (t:Rat)/2^100)*unit) (2^110 : Nat) := by
    have w := Log2.within_int sum
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow,
      Rat.intCast_pow] at w
    rwa [show (rv h + rv l - (t:Rat)/2^100)*unit =
      ((val h : Rat) + val l)*((2:Int) : Rat)^11 - t*((2:Int) : Rat)^60 by
        unfold rv unit; rw [show ((2:Int) : Rat) = 2 from rfl]; grind]
  rw [rv_zero] at tn
  have all := (tn.add pn).add tab
  rw [Rat.natCast_add, Rat.natCast_add]
  unfold Within at all ⊢
  generalize series coeffs (rv x + rv v) = s at *
  constructor <;> grind

/-- The same for exponent 1 and the first table entry. -/
theorem rest_two {z : DF} (hz : Inside [z.hi, z.lo] small) :
    Last (rest z 0 0x3f800000#32) (series coeffs (rv z.hi + rv z.lo) + 1) (2^117 + 3*2^109) := by
  obtain ⟨-, e2, e3⟩ := first_entry
  obtain ⟨x, v⟩ := z
  dsimp only at hz ⊢
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near (a := x) (b := v) hz
  unfold rest
  rw [body_eq, e2, e3]
  dsimp only
  generalize get (run body [x, v]) 107 = p at *
  generalize get (run body [x, v]) 109 = q at *
  have ins : Inside [p, q, 0#32, 0#32, 0x3f800000#32] wide1 := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, Log2.inside_of (by unfold finite; decide) (by decide +kernel),
      Log2.inside_of (by unfold finite; decide) (by decide +kernel),
      Log2.inside_of (by unfold finite; decide) (by decide +kernel), trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
  obtain ⟨parts, k1, k2, tn⟩ := last_of rfl last_two ins
  refine ⟨parts, k1, k2, ?_⟩
  generalize tailC ⟨p, q⟩ ⟨0#32, 0#32⟩ 0x3f800000#32 = r at *
  rw [rv_zero, rv_one] at tn
  have all := tn.add pn
  rw [Rat.natCast_add]
  unfold Within at all ⊢
  generalize series coeffs (rv x + rv v) = s at *
  constructor <;> grind

end AsIf.Softplus
