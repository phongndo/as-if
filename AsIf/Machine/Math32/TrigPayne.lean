import AsIf.Machine.Math32.Cases
import AsIf.MathCore.Source

/-!
`asif_mc_payne_hanek` as the machine code computes it. The definition has three loops over lists
of five words. `form` has none: it takes the bits of `2/pi` that count for the exponent of `x`, and
its integer steps are those of the binary. `form_eq` says that both are the same for every `x`.

The place of the first word depends on the exponent. `by_index` makes the five cases, so that every
read of the table has a constant address.
-/

namespace AsIf.Machine.TrigPayne

open AsIf.MathCore Grid Format Fused EFT EFT.Lane

/-- Word `i` of the table, zero behind its end. -/
def word (i : W) : W := cond (BitVec.slt i 10#32) (at1 ASIF_TWO_OVER_PI_WORDS i) 0#32

/-- 32 bits of `a, b` from bit `s`, as in the definition. -/
def piece (s a b : W) : W := cond (s == 0#32) a ((a <<< s.toNat) ||| (b >>> (32#32 - s).toNat))

/-- 32 bits of `a, b` from bit `s`, as in the binary. -/
def part (s a b : W) : W :=
  cond (s == 0#32) a (a <<< s.toNat ||| lo (up b >>> 1 >>> ((31#64 - up s).toNat % 64)))

def prod (p m : W) (c : W64) : W64 := BitVec.setWidth 64 p * BitVec.setWidth 64 m + c

/-- The definition behind its loops. -/
def tail (sign b1 b2 b3 : W) : W × DF :=
  let q : W := ((b1 >>> 30) &&& 3#32)
  let frac64 : W64 := ((((BitVec.setWidth 64 (b1 &&& 0x3fffffff#32)) <<< 34) |||
    ((BitVec.setWidth 64 b2) <<< 2)) ||| (BitVec.setWidth 64 (b3 >>> 30)))
  let neg_r : W := 0#32
  let (q, frac64, neg_r) :=
    cond ((frac64 >>> 63) != 0)
      (let q := ((q + 1#32) &&& 3#32)
      let frac64 := ((~~~frac64) + 1#64)
      let neg_r := 1#32
      (q, frac64, neg_r))
      ((q, frac64, neg_r))
  let (q, neg_r) :=
    cond (sign != 0)
      (let q := ((4#32 - q) &&& 3#32)
      let neg_r := (neg_r ^^^ 1#32)
      (q, neg_r))
      ((q, neg_r))
  let fhi_u : W := (BitVec.setWidth 32 (frac64 >>> 32))
  let flo_u : W := (BitVec.setWidth 32 frac64)
  let a0 : W := (fmul (ofUInt (fhi_u >>> 16)) 0x37800000#32)
  let a1 : W := (fmul (ofUInt (fhi_u &&& 0xffff#32)) 0x2f800000#32)
  let a2 : W := (fmul (ofUInt (flo_u >>> 16)) 0x27800000#32)
  let a3 : W := (fmul (ofUInt (flo_u &&& 0xffff#32)) 0x1f800000#32)
  let fdf : DF := (asif_df_add (asif_df_fast2sum a0 a1) (asif_df_fast2sum a2 a3))
  let fdf :=
    cond (neg_r != 0)
      (let fdf := { fdf with hi := (fneg fdf.hi) }
      let fdf := { fdf with lo := (fneg fdf.lo) }
      fdf)
      (fdf)
  let pio2 : DF := (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32)
  let r : DF := (asif_df_mul fdf pio2)
  let out_r := (asif_df_add_f r (fmul fdf.hi 0xa6f72ced#32))
  (q, out_r)

/-- The definition without its loops. -/
def flat (x : W) : W × DF :=
  let e : W := ((((x >>> 23) &&& 255#32) - 127#32) - 23#32)
  let b : W := (e + 30#32)
  let i : W := (b.sshiftRight 5)
  let s : W := (b &&& 31#32)
  let m : W := ((x &&& 0x7fffff#32) ||| 0x800000#32)
  let c3 : W64 := prod (piece s (word (i + 3#32)) (word (i + 4#32))) m (BitVec.signExtend 64 0#32)
  let c2 : W64 := prod (piece s (word (i + 2#32)) (word (i + 3#32))) m (c3 >>> 32)
  let c1 : W64 := prod (piece s (word (i + 1#32)) (word (i + 2#32))) m (c2 >>> 32)
  let c0 : W64 := prod (piece s (word (i + 0#32)) (word (i + 1#32))) m (c1 >>> 32)
  tail (x >>> 31) (BitVec.setWidth 32 c0) (BitVec.setWidth 32 c1) (BitVec.setWidth 32 c2)

theorem flat_eq (x : W) : asif_mc_payne_hanek x = flat x := by
  rfl

/-! ### The integer steps -/

theorem mask_toNat (a : W) : (a &&& 0x3fffffff#32).toNat = a.toNat % 2^30 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 30

theorem three_toNat (a : W) : (a &&& 3#32).toNat = a.toNat % 2^2 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2

theorem shr_toNat (a : W) (n : Nat) : (a >>> n).toNat = a.toNat / 2^n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shr_toNat' (a : W64) (n : Nat) : (a >>> n).toNat = a.toNat / 2^n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lo_toNat (a : W64) : (lo a).toNat = a.toNat % 2^32 := BitVec.toNat_setWidth ..

theorem part_eq {s a b : W} (h : s.toNat < 32) : piece s a b = part s a b := by
  unfold piece part
  cases z : s == 0#32 with
  | true => rfl
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    have z : s.toNat ≠ 0 := fun k =>
      (beq_eq_false_iff_ne.mp z) (BitVec.eq_of_toNat_eq (show s.toNat = (0#32).toNat from k))
    have l : (32#32 - s).toNat = 32 - s.toNat := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have r : (31#64 - up s).toNat % 64 = 31 - s.toNat := by
      rw [BitVec.toNat_sub, toNat_up, BitVec.toNat_ofNat]; omega
    refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
    rw [l, r, lo_toNat, shr_toNat', shr_toNat', toNat_up, shr_toNat, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 1 + (31 - s.toNat) = 32 - s.toNat by omega]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) b.isLt)).symm

/-- The amounts of the two shifts on AArch64. -/
theorem amount_low (e : W) : (e &&& 31#32).toNat = e.toNat % 2^5 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5

theorem amount_rest (e : W) : (~~~e &&& 31#32).toNat = 31 - e.toNat % 2^5 := by
  have := e.isLt
  rw [amount_low, BitVec.toNat_not]; omega

/-- `part` with the shifts of AArch64, by `e` and by its complement, both modulo 32. -/
theorem part_A (e a b : W) : part (e &&& 31#32) a b = cond (e &&& 31#32 == 0#32) a
    (a <<< (e &&& 31#32).toNat ||| b >>> 1 >>> (~~~e &&& 31#32).toNat) := by
  unfold part
  rw [up_shr, up_shr, lo_up, show (31#64 - up (e &&& 31#32)).toNat % 64 = (~~~e &&& 31#32).toNat by
    rw [amount_rest, BitVec.toNat_sub, toNat_up, amount_low, BitVec.toNat_ofNat]; omega]

/-- AArch64 shifts a constant word in a register of 64 bits. -/
theorem shr_lit {k : Nat} (h : k < 4294967296) (n : Nat) :
    BitVec.ofNat 64 k >>> n = up (BitVec.ofNat 32 k >>> n) := by
  rw [← up_ofNat h, up_shr]

theorem five_toNat (y : W) : (y &&& 31#32).toNat = y.toNat % 2^5 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5

theorem byte_toNat (y : W) : (y &&& 255#32).toNat = y.toNat % 2^8 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- The exponent is 120 less, and the amount of a shift has 5 bits. -/
theorem amount_120 (a : W) : ~~~(a - 120#32) &&& 31#32 = ~~~(a - 24#32) &&& 31#32 := by
  have := a.isLt
  apply BitVec.eq_of_toNat_eq
  rw [five_toNat, five_toNat, BitVec.toNat_not, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_sub, show (120#32).toNat = 120 from rfl, show (24#32).toNat = 24 from rfl]
  omega

theorem amount_byte (a : W) :
    ~~~((a &&& 255#32) - 24#32) &&& 31#32 = ~~~(a - 24#32) &&& 31#32 := by
  have := a.isLt
  apply BitVec.eq_of_toNat_eq
  rw [five_toNat, five_toNat, BitVec.toNat_not, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_sub, byte_toNat, show (24#32).toNat = 24 from rfl]
  omega

/-- No shift. -/
theorem part_zero (a b : W) : part 0#32 a b = a := rfl

theorem low_prod (p m : W) (c : W64) : BitVec.setWidth 32 (prod p m c) = lo c + p * m := by
  show lo (up p * up m + c) = _
  rw [lo_add, lo_mul, lo_up, lo_up, BitVec.add_comm]

theorem prod_eq (p m : W) (c : W64) : prod p m c = c + up p * up m := BitVec.add_comm ..

/-- The fraction of a quarter turn, as in the binary. -/
def fraction (a b c : W) : W64 := up (c >>> 30) + up b <<< 2 ||| up a <<< 34

theorem fraction_toNat (a b c : W) :
    (fraction a b c).toNat = a.toNat % 2^30 * 2^34 + (b.toNat * 4 + c.toNat / 2^30) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have g : (up (c >>> 30) + up b <<< 2).toNat = b.toNat * 4 + c.toNat / 2^30 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_up, toNat_up, shr_toNat, Nat.shiftLeft_eq]
    omega
  have t : (up a <<< 34).toNat = a.toNat % 2^30 * 2^34 := by
    rw [BitVec.toNat_shiftLeft, toNat_up, Nat.shiftLeft_eq]; omega
  unfold fraction
  rw [BitVec.toNat_or, g, t, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.toNat * 4 + c.toNat / 2^30 < 2^34)]

theorem fraction_eq (a b c : W) :
    ((BitVec.setWidth 64 (a &&& 0x3fffffff#32) <<< 34) ||| (BitVec.setWidth 64 b <<< 2)) |||
      BitVec.setWidth 64 (c >>> 30) = fraction a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  apply BitVec.eq_of_toNat_eq
  have t : (BitVec.setWidth 64 (a &&& 0x3fffffff#32) <<< 34).toNat = a.toNat % 2^30 * 2^34 := by
    show (up _ <<< 34).toNat = _
    rw [BitVec.toNat_shiftLeft, toNat_up, mask_toNat, Nat.shiftLeft_eq]; omega
  have u : (BitVec.setWidth 64 b <<< 2).toNat = b.toNat * 2^2 := by
    show (up _ <<< 2).toNat = _
    rw [BitVec.toNat_shiftLeft, toNat_up, Nat.shiftLeft_eq]; omega
  have v : (BitVec.setWidth 64 (c >>> 30)).toNat = c.toNat / 2^30 := by
    show (up _).toNat = _
    rw [toNat_up, shr_toNat]
  rw [fraction_toNat, BitVec.toNat_or, BitVec.toNat_or, t, u, v, Nat.or_assoc,
    ← Nat.shiftLeft_eq b.toNat,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : c.toNat / 2^30 < 2^2), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt (show b.toNat <<< 2 + c.toNat / 2^30 < 2^34 by
      rw [Nat.shiftLeft_eq]; omega)]

theorem low_ult (a : W) :
    BitVec.ult (a &&& 0x3fffffff#32) 0x20000000#32 = decide (a.toNat % 2^30 < 2^29) := by
  unfold BitVec.ult
  rw [mask_toNat]; rfl

theorem half_eq (a b c : W) : (fraction a b c >>> (63 : Nat) != 0) =
    !BitVec.ult (a &&& 0x3fffffff#32) 0x20000000#32 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have e : (fraction a b c >>> (63 : Nat)).toNat =
      (a.toNat % 2^30 * 2^34 + (b.toNat * 4 + c.toNat / 2^30)) / 2^63 := by
    rw [shr_toNat', fraction_toNat]
  rw [low_ult]
  by_cases k : a.toNat % 2^30 < 2^29
  · rw [decide_eq_true k, show fraction a b c >>> (63 : Nat) = 0#64 from
      BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat]; omega)]
    rfl
  · rw [decide_eq_false k, show fraction a b c >>> (63 : Nat) = 1#64 from
      BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat]; omega)]
    rfl

/-! Bit 29 of a word, as the code of AArch64 takes it out and as a mask. -/

theorem bit29_toNat (a : W) : (a >>> 29 &&& 1#32).toNat = a.toNat / 2^29 % 2^1 := by
  rw [BitVec.toNat_and, shr_toNat]; exact Nat.and_two_pow_sub_one_eq_mod _ 1

theorem mask29_toNat (a : W) : (a &&& 0x20000000#32).toNat = a.toNat / 2^29 % 2^1 * 2^29 := by
  have h : up (a &&& 0x20000000#32) = up (a >>> 29 &&& 1#32) <<< 29 :=
    Word32.place_and (m := 0x20000000) a 29 (by decide)
  have := congrArg BitVec.toNat h
  rw [toNat_up, BitVec.toNat_shiftLeft, toNat_up, bit29_toNat, Nat.shiftLeft_eq] at this
  omega

theorem half_bit (a : W) :
    a >>> 29 &&& 1#32 = bit (!BitVec.ult (a &&& 0x3fffffff#32) 0x20000000#32) := by
  rw [low_ult]
  by_cases k : a.toNat % 2^30 < 2^29
  · rw [decide_eq_true k]
    exact BitVec.eq_of_toNat_eq (by rw [bit29_toNat]; show _ = 0; omega)
  · rw [decide_eq_false k]
    exact BitVec.eq_of_toNat_eq (by rw [bit29_toNat]; show _ = 1; omega)

/-- `sbfx` and `ubfx` with one bit take it as the number of a test. -/
theorem half_one (a : W) : BitVec.setWidth 64 (BitVec.setWidth 1 (up (a >>> 29))) =
    bit64 (!BitVec.ult (a &&& 0x3fffffff#32) 0x20000000#32) := by
  have e : (BitVec.setWidth 64 (BitVec.setWidth 1 (up (a >>> 29)))).toNat =
      a.toNat / 2^29 % 2^1 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_up, shr_toNat]
    omega
  rw [low_ult]
  by_cases k : a.toNat % 2^30 < 2^29
  · rw [decide_eq_true k]
    exact BitVec.eq_of_toNat_eq (by rw [e]; show _ = 0; omega)
  · rw [decide_eq_false k]
    exact BitVec.eq_of_toNat_eq (by rw [e]; show _ = 1; omega)

theorem test29 (a : W) : (a >>> 29 &&& 1#32 == 0#32) = (a &&& 0x20000000#32 == 0#32) := by
  have x := bit29_toNat a
  have y := mask29_toNat a
  by_cases k : a.toNat / 2^29 % 2^1 = 0
  · rw [show a >>> 29 &&& 1#32 = 0#32 from BitVec.eq_of_toNat_eq (x.trans k),
      show a &&& 0x20000000#32 = 0#32 from BitVec.eq_of_toNat_eq (by rw [y, k]; rfl)]
  · rw [beq_eq_false_iff_ne.mpr fun h => k (x.symm.trans (congrArg BitVec.toNat h)),
      beq_eq_false_iff_ne.mpr fun h => k (by
        have := y.symm.trans (congrArg BitVec.toNat h)
        rw [show (0#32).toNat = 0 from rfl] at this; omega)]

theorem quarter_eq (a : W) : a >>> 30 &&& 3#32 = a >>> 30 := by
  have := a.isLt
  apply BitVec.eq_of_toNat_eq
  rw [three_toNat, shr_toNat]; omega

theorem other_eq (f : W64) : ~~~f + 1#64 = 0#64 - f := by
  rw [BitVec.zero_sub, BitVec.neg_eq_not_add]

theorem turn_eq (q : W) : (4#32 - q) &&& 3#32 = 0#32 - q &&& 3#32 := by
  have := q.isLt
  apply BitVec.eq_of_toNat_eq
  rw [three_toNat, three_toNat, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem sign_eq (x : W) : (x >>> 31 != 0) = BitVec.slt x 0#32 := by
  have := x.isLt
  have e : (x >>> 31).toNat = x.toNat / 2^31 := shr_toNat ..
  have u : BitVec.slt x 0#32 = decide (2^31 ≤ x.toNat) := by
    unfold BitVec.slt
    refine decide_eq_decide.mpr ?_
    simp only [BitVec.toInt, BitVec.toNat_ofNat]
    omega
  rw [u]
  by_cases k : 2^31 ≤ x.toNat
  · rw [decide_eq_true k, show x >>> 31 = 1#32 from
      BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat]; omega)]
    rfl
  · rw [decide_eq_false k, show x >>> 31 = 0#32 from
      BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_ofNat]; omega)]
    rfl

/-! ### The fraction as four floats -/

/-- A word below `2^31` is the same number with and without a sign. -/
theorem unsigned_small (a : W) (l : a.toNat < 2^31) : ofUInt a = ofInt a := by
  unfold ofUInt ofInt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]

theorem digit (a b : W) (e : a = b) (l : b.toNat < 2^16) : ofUInt a = ofInt b := by
  subst e
  exact unsigned_small a (by omega)

theorem sixteen_toNat (a : W) : (a &&& 0xffff#32).toNat = a.toNat % 2^16 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem half_toNat (g : W64) :
    (lo (BitVec.setWidth 64 (BitVec.setWidth 16 g))).toNat = g.toNat % 2^16 := by
  rw [lo_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

theorem digit0 (g : W64) :
    ofUInt (BitVec.setWidth 32 (g >>> 32) >>> 16) = ofInt (lo (g >>> 48)) := by
  have := g.isLt
  refine digit _ _ (BitVec.eq_of_toNat_eq ?_) ?_
  · show (lo (g >>> 32) >>> 16).toNat = _
    rw [shr_toNat, lo_toNat, lo_toNat, shr_toNat', shr_toNat']; omega
  · rw [lo_toNat, shr_toNat']; omega

theorem digit1 (g : W64) : ofUInt (BitVec.setWidth 32 (g >>> 32) &&& 0xffff#32) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 (g >>> 32)))) := by
  refine digit _ _ (BitVec.eq_of_toNat_eq ?_) ?_
  · show (lo (g >>> 32) &&& 0xffff#32).toNat = _
    rw [sixteen_toNat, half_toNat, lo_toNat]; omega
  · rw [half_toNat]; omega

theorem digit2 (g : W64) : ofUInt (BitVec.setWidth 32 g >>> 16) = ofInt (lo g >>> 16) := by
  refine digit _ _ rfl ?_
  rw [shr_toNat, lo_toNat]; omega

theorem digit3 (g : W64) : ofUInt (BitVec.setWidth 32 g &&& 0xffff#32) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 g))) := by
  refine digit _ _ (BitVec.eq_of_toNat_eq ?_) ?_
  · show (lo g &&& 0xffff#32).toNat = _
    rw [sixteen_toNat, half_toNat, lo_toNat]; omega
  · rw [half_toNat]; omega

/-- The same digits, as AArch64 converts them. -/
theorem digit_top (g : W64) : ofUInt (lo (g >>> 48)) = ofInt (lo (g >>> 48)) := by
  have := g.isLt
  exact digit _ _ rfl (by rw [lo_toNat, shr_toNat']; omega)

theorem digit_mid (a : W) : ofUInt (a >>> 16) = ofInt (a >>> 16) := by
  have := a.isLt
  exact digit _ _ rfl (by rw [shr_toNat]; omega)

theorem digit_16 (g : W64) : ofUInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 g))) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 g))) :=
  digit _ _ rfl (by rw [half_toNat]; omega)

theorem digit_low (g : W64) : ofUInt (lo g &&& 0xffff#32) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 g))) := digit3 g

theorem digit_neg (g : W64) : ofUInt (0#32 - lo g &&& 0xffff#32) =
    ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 (0#64 - g)))) := by
  rw [← digit_low, lo_sub]
  rfl

/-- The number of a word without the sign bit. -/
def Plus (e : Exact) : Prop := ∀ v z, e = .finite v z → 0 ≤ v ∧ z = false

theorem plus_word {a : W} (h : a.toNat < 2^31) : Plus (see32 a) := fun v z e => by
  have s : decide (F.sign ≤ a.toNat) = false :=
    decide_eq_false (Nat.not_le.mpr (show a.toNat < F.sign from h))
  unfold see32 Fused.read at e
  dsimp only at e
  rw [s] at e
  split at e
  · cases e
  · split at e
    · cases e
    · injection e with e1 e2
      rw [ite_eq_right (by decide)] at e1
      exact ⟨e1 ▸ Int.natCast_nonneg _, e2.symm⟩

theorem negative_plus {v : Int} (h : 0 ≤ v) : negative v false = false := by
  unfold negative
  rw [Bool.and_false, Bool.or_false]
  exact decide_eq_false (Int.not_lt.mpr h)

theorem negative_mul : ∀ {p q : Exact}, Plus p → Plus q → ∀ {v : Int} {z : Bool},
    p.mul q = .finite v z → negative v z = false
  | .finite a za, .finite b zb, hp, hq, v, z, e => by
    obtain ⟨a0, a1⟩ := hp a za rfl
    obtain ⟨b0, b1⟩ := hq b zb rfl
    subst a1 b1
    unfold Exact.mul at e
    rw [negative_plus a0, negative_plus b0] at e
    injection e with e1 e2
    rw [← e1, ← e2]
    exact negative_plus (Int.mul_nonneg a0 b0)
  | .finite a za, .infinity s, _, _, v, z, e => by
    unfold Exact.mul at e; split at e <;> cases e
  | .infinity s, .finite a za, _, _, v, z, e => by
    unfold Exact.mul at e; split at e <;> cases e
  | .infinity _, .infinity _, _, _, _, _, e => by cases e
  | .nan, .nan, _, _, _, _, e => by cases e
  | .nan, .finite _ _, _, _, _, _, e => by cases e
  | .nan, .infinity _, _, _, _, _, e => by cases e
  | .finite _ _, .nan, _, _, _, _, e => by cases e
  | .infinity _, .nan, _, _, _, _, e => by cases e

/-- A product of two words without a sign is not `-0`. -/
theorem not_minus_mul {a b : W} (ha : a.toNat < 2^31) (hb : b.toNat < 2^31) :
    fmul a b ≠ 0x80000000#32 := fun h => by
  rw [fmul_eq] at h
  obtain ⟨v, z, e, n⟩ := write_minus_zero h
  rw [negative_mul (plus_word ha) (plus_word hb) e] at n
  cases n

theorem store_lt {v : Int} (p : 0 ≤ v) : (store v false).toNat < 2^31 := by
  rw [stored, negative_plus p]
  exact Nat.lt_of_le_of_lt (round_correct F Nat.one_pos v.natAbs).1 F.room

theorem pow_plus : ∀ n : Nat, (0 : Int) ≤ 2^n
  | 0 => by decide
  | n+1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (pow_plus n) (by decide)

theorem ofUInt_lt (a : W) : (ofUInt a).toNat < 2^31 :=
  store_lt (Int.mul_nonneg (Int.natCast_nonneg a.toNat) (pow_plus 149))

theorem not_minus_hi (y : W) : fmul (ofUInt y) 0x2f800000#32 ≠ 0x80000000#32 :=
  not_minus_mul (ofUInt_lt y) (by decide)

theorem not_minus_lo (y : W) : fmul (ofUInt y) 0x1f800000#32 ≠ 0x80000000#32 :=
  not_minus_mul (ofUInt_lt y) (by decide)

theorem sum_eq {a b : W} (n : b ≠ 0x80000000#32) :
    asif_df_fast2sum a b = ⟨fadd a b, fadd b (fsub a (fadd a b))⟩ :=
  congrArg (DF.mk _) (fadd_fsub b a (fadd a b) n).symm

/-! ### The whole function -/

/-- The end, as in the binary: `half` says that the fraction `f` is below one half. -/
def ending (neg half : Bool) (q : W) (f : W64) : W × DF :=
  let g : W64 := cond half f (0#64 - f)
  let q : W := cond half q (q + 1#32 &&& 3#32)
  let h0 : W := fmul (ofInt (lo (g >>> 48))) 0x37800000#32
  let h1 : W := fmul (ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 (g >>> 32))))) 0x2f800000#32
  let h2 : W := fmul (ofInt (lo g >>> 16)) 0x27800000#32
  let h3 : W := fmul (ofInt (lo (BitVec.setWidth 64 (BitVec.setWidth 16 g)))) 0x1f800000#32
  let s : DF := asif_df_add ⟨fadd h0 h1, fadd h1 (fsub h0 (fadd h0 h1))⟩
    ⟨fadd h2 h3, fadd h3 (fsub h2 (fadd h2 h3))⟩
  let t : DF := cond ((!neg) == !half) ⟨fneg s.hi, fneg s.lo⟩ s
  (cond neg (0#32 - q &&& 3#32) q,
    asif_df_add_f (asif_df_mul t ⟨0x3fc90fdb#32, 0xb33bbd2e#32⟩) (fmul t.hi 0xa6f72ced#32))

/-! The fraction as the two machines put it together. x86-64 adds two parts with `lea`. -/

theorem swap_or (x y z : W64) : x ||| y ||| z = x ||| z ||| y := by
  rw [BitVec.or_assoc, BitVec.or_comm y, ← BitVec.or_assoc]

theorem fraction_or1 (a b c : W) :
    up b <<< 2 ||| up (c >>> 30) ||| up a <<< 34 = fraction a b c := by
  have hb := b.isLt
  have hc := c.isLt
  have s : (up (c >>> 30)).toNat < 2^2 := by rw [toNat_up, shr_toNat]; omega
  have t : (up b <<< 2).toNat = b.toNat <<< 2 := by
    rw [BitVec.toNat_shiftLeft, toNat_up]
    exact Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have e : up b <<< 2 ||| up (c >>> 30) = up (c >>> 30) + up b <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_add, t, ← Nat.shiftLeft_add_eq_or_of_lt s, Nat.add_comm]
    exact (Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)).symm
  rw [e]
  rfl

theorem fraction_or2 (a b c : W) :
    up (c >>> 30) ||| up b <<< 2 ||| up a <<< 34 = fraction a b c := by
  rw [BitVec.or_comm (up (c >>> 30)), fraction_or1]
theorem fraction_or3 (a b c : W) :
    up b <<< 2 ||| up a <<< 34 ||| up (c >>> 30) = fraction a b c := by
  rw [swap_or, fraction_or1]
theorem fraction_or4 (a b c : W) :
    up a <<< 34 ||| up b <<< 2 ||| up (c >>> 30) = fraction a b c := by
  rw [BitVec.or_comm (up a <<< 34), fraction_or3]
theorem fraction_or5 (a b c : W) :
    up (c >>> 30) ||| up a <<< 34 ||| up b <<< 2 = fraction a b c := by
  rw [swap_or, fraction_or2]
theorem fraction_or6 (a b c : W) :
    up a <<< 34 ||| up (c >>> 30) ||| up b <<< 2 = fraction a b c := by
  rw [BitVec.or_comm (up a <<< 34), fraction_or5]
theorem fraction_add1 (a b c : W) :
    up (c >>> 30) + up b <<< 2 ||| up a <<< 34 = fraction a b c := rfl
theorem fraction_add2 (a b c : W) :
    up b <<< 2 + up (c >>> 30) ||| up a <<< 34 = fraction a b c := by
  rw [BitVec.add_comm, fraction_add1]
theorem fraction_add3 (a b c : W) :
    up a <<< 34 ||| (up (c >>> 30) + up b <<< 2) = fraction a b c := by
  rw [BitVec.or_comm, fraction_add1]
theorem fraction_add4 (a b c : W) :
    up a <<< 34 ||| (up b <<< 2 + up (c >>> 30)) = fraction a b c := by
  rw [BitVec.or_comm, fraction_add2]

/-- `asif_mc_payne_hanek` from the bits `p0 .. p3` of `2/pi` and the significand `m`. -/
def form (neg : Bool) (m p0 p1 p2 p3 : W) : W × DF :=
  let c3 : W64 := (up p3 * up m) >>> 32 + up p2 * up m
  let c2 : W64 := c3 >>> 32 + up p1 * up m
  let a : W := lo (c2 >>> 32) + p0 * m
  ending neg (BitVec.ult (a &&& 0x3fffffff#32) 0x20000000#32) (a >>> 30)
    (fraction a (lo c2) (lo c3))

theorem tail_eq (x a1 a2 a3 : W) : tail (x >>> 31) a1 a2 a3 =
    ending (BitVec.slt x 0#32) (BitVec.ult (a1 &&& 0x3fffffff#32) 0x20000000#32) (a1 >>> 30)
      (fraction a1 a2 a3) := by
  unfold tail ending
  dsimp only
  rw [fraction_eq, half_eq, quarter_eq, sign_eq]
  generalize BitVec.slt x 0#32 = n
  generalize BitVec.ult (a1 &&& 0x3fffffff#32) 0x20000000#32 = h
  generalize fraction a1 a2 a3 = f
  cases n <;> cases h <;>
    simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false, other_eq, turn_eq,
      sum_eq (not_minus_hi _), sum_eq (not_minus_lo _)] <;>
    simp only [digit0, digit1] <;> simp only [digit2, digit3] <;> rfl

theorem form_eq (x : W) : asif_mc_payne_hanek x =
    form (BitVec.slt x 0#32) ((x &&& 0x7fffff#32) + 0x800000#32)
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 1#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 1#32))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 2#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 2#32))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 3#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32)
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 3#32))
        (word (((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 + 4#32))) := by
  have e : ((((x >>> 23) &&& 255#32) - 127#32) - 23#32) + 30#32 =
      (x >>> 23 &&& 255#32) - 120#32 := by
    generalize x >>> 23 &&& 255#32 = y
    have := y.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have m : (x &&& 0x7fffff#32) ||| 0x800000#32 = (x &&& 0x7fffff#32) + 0x800000#32 := by
    refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
    rw [BitVec.and_assoc, show 0x7fffff#32 &&& 0x800000#32 = 0#32 from rfl, BitVec.and_zero]
  have five (y : W) : (y &&& 31#32).toNat < 32 := by
    rw [BitVec.toNat_and, show (y.toNat &&& (31#32).toNat) = y.toNat % 2^5 from
      Nat.and_two_pow_sub_one_eq_mod _ 5]
    omega
  rw [flat_eq]
  unfold flat
  dsimp only
  rw [e, m, tail_eq]
  generalize (x >>> 23 &&& 255#32) - 120#32 = b
  rw [low_prod]
  simp only [part_eq (five b), BitVec.add_zero]
  simp only [prod_eq, show BitVec.signExtend 64 0#32 = 0#64 from rfl, BitVec.zero_add]
  rfl

/-- The same where the first word of `2/pi` is known. -/
theorem form_at {x k : W} (e : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = k) :
    asif_mc_payne_hanek x = form (BitVec.slt x 0#32) ((x &&& 0x7fffff#32) + 0x800000#32)
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word k) (word (k + 1#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word (k + 1#32)) (word (k + 2#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word (k + 2#32)) (word (k + 3#32)))
      (part ((x >>> 23 &&& 255#32) - 120#32 &&& 31#32) (word (k + 3#32)) (word (k + 4#32))) := by
  rw [form_eq, e]

/-- The five places of the first word, for the arguments that `asif_mc_trig_reduce` passes on. -/
theorem by_index {x : W}
    (h : Span.Is (lo (up x)) [(0x3c000000, 0x7fffffff), (0xbc000000, 0xffffffff)])
    {P : Prop}
    (f0 : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = 0#32 →
      ((x >>> 23 &&& 255#32) - 120#32) >>> 5 = 0#32 → P)
    (f1 : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = 1#32 →
      ((x >>> 23 &&& 255#32) - 120#32) >>> 5 = 1#32 → P)
    (f2 : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = 2#32 →
      ((x >>> 23 &&& 255#32) - 120#32) >>> 5 = 2#32 → P)
    (f3 : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = 3#32 →
      ((x >>> 23 &&& 255#32) - 120#32) >>> 5 = 3#32 → P)
    (f4 : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 = 4#32 →
      ((x >>> 23 &&& 255#32) - 120#32) >>> 5 = 4#32 → P) : P := by
  rw [lo_up] at h
  have l := x.isLt
  unfold Span.Is Span.mem at h
  simp only [Span.mem, Bool.or_false, Bool.or_eq_true, Span.within_iff] at h
  have a : (x >>> 23 &&& 255#32).toNat = x.toNat / 2^23 % 2^8 := by
    rw [BitVec.toNat_and, shr_toNat]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have b : ((x >>> 23 &&& 255#32) - 120#32).toNat = x.toNat / 2^23 % 2^8 - 120 := by
    rw [BitVec.toNat_sub, a, BitVec.toNat_ofNat]; omega
  have s : ((x >>> 23 &&& 255#32) - 120#32).sshiftRight 5 =
      ((x >>> 23 &&& 255#32) - 120#32) >>> 5 :=
    BitVec.sshiftRight_eq_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by
      rw [b]; omega))
  have c : (((x >>> 23 &&& 255#32) - 120#32) >>> 5).toNat =
      (x.toNat / 2^23 % 2^8 - 120) / 2^5 := by rw [shr_toNat, b]
  rw [s] at f0 f1 f2 f3 f4
  have five : (x.toNat / 2^23 % 2^8 - 120) / 2^5 < 5 := by omega
  generalize (x.toNat / 2^23 % 2^8 - 120) / 2^5 = k at c five
  have which : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases which with r | r | r | r | r
  · have w : _ = 0#32 := BitVec.eq_of_toNat_eq (c.trans r)
    exact f0 w w
  · have w : _ = 1#32 := BitVec.eq_of_toNat_eq (c.trans r)
    exact f1 w w
  · have w : _ = 2#32 := BitVec.eq_of_toNat_eq (c.trans r)
    exact f2 w w
  · have w : _ = 3#32 := BitVec.eq_of_toNat_eq (c.trans r)
    exact f3 w w
  · have w : _ = 4#32 := BitVec.eq_of_toNat_eq (c.trans r)
    exact f4 w w

end AsIf.Machine.TrigPayne
