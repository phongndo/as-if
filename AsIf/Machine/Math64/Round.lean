import AsIf.Machine.Arith
import AsIf.Machine.InRom
import AsIf.Machine.Places
import AsIf.Machine.Convert
import AsIf.Machine.Math64.Shared
import AsIf.Math64.DefinedRound

/-!
The arithmetic of `asif_m64_nearest`, `asif_m64_dd_code` and `asif_m64_dd_near` in machine code, for
x86-64 and AArch64.
-/

namespace AsIf.Machine.Math64.Round

open AsIf.Machine.Sym AsIf.Math64

theorem clzll_le (h : W64) : (clzll h).toNat ≤ 63 := by
  unfold clzll
  rw [BitVec.toNat_ofNat]
  omega

/-- The exponent of `asif_m64_nearest`, and the amount of its shift. -/
def nearestB (h : W64) (e : W) : W := e - lo (clz64 h) + 1149#32
def nearestS (h : W64) (e : W) : W :=
  74#32 - ((bif BitVec.slt (nearestB h e) 0#32 then nearestB h e else 0#32) + lo (clz64 h))

/-- The amount is not negative: `s - b` does not overflow. -/
theorem nearestS_pos {h : W64} {e : W} (n : h ≠ 0#64) (he : e.toInt + 1149 < 2^31) :
    0 ≤ (nearestS h e).toInt := by
  unfold nearestS nearestB
  rw [lo_clz64 n]
  have z := clzll_le h
  generalize clzll h = c at *
  have hc := BitVec.toInt_eq_toNat_cond c
  have := e.toInt_lt
  have := e.le_toInt
  have b : (e - c + 1149#32).toInt = e.toInt - c.toNat + 1149 := by
    rw [BitVec.toInt_add, BitVec.toInt_sub, show (1149#32).toInt = 1149 from rfl, hc]
    simp only [Int.bmod_def]
    omega
  generalize e - c + 1149#32 = d at *
  cases k : BitVec.slt d 0#32
  · rw [Bool.cond_false, BitVec.toInt_sub, BitVec.toInt_add, show (74#32).toInt = 74 from rfl,
      show (0#32).toInt = 0 from rfl, hc]
    simp only [Int.bmod_def]
    omega
  · have k : d.toInt < 0 := by simpa [BitVec.slt] using k
    rw [Bool.cond_true, BitVec.toInt_sub, BitVec.toInt_add, show (74#32).toInt = 74 from rfl, hc]
    simp only [Int.bmod_def]
    omega

theorem shl53 (b : W) : b.signExtend 64 <<< 53 = up b <<< 53 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold up
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases c : i < 53
  · simp [c]
  · simp [show i - 53 < 32 by omega, show i - 53 < 64 by omega]

/-- The shift with a test of its amount, which the code takes modulo 128. -/
theorem shift_code {h : W64} (l : W64) {s : W} (p : 0 ≤ s.toInt) :
    (bif BitVec.slt s 128#32 then shrLo h l (s.toNat % 128) else 0#64) =
      bif BitVec.slt 127#32 s then 0#64 else ((h ++ l) >>> s.toNat).setWidth 64 := by
  have c : BitVec.slt 127#32 s = !BitVec.slt s 128#32 := lit_slt32 s 127 (by decide) (by decide)
  rw [c, cond_not]
  cases k : BitVec.slt s 128#32
  · rfl
  · have k : s.toInt < 128 := by simpa [BitVec.slt] using k
    have e := BitVec.toInt_eq_toNat_cond s
    have : s.toNat % 128 = s.toNat := by
      apply Nat.mod_eq_of_lt
      split at e <;> omega
    rw [Bool.cond_true, Bool.cond_true, this]
    rfl

/-- The code of `asif_m64_nearest`. -/
theorem nearest_code {h : W64} (l : W64) {e : W} (n : h ≠ 0#64) (he : e.toInt + 1149 < 2^31) :
    ((bif BitVec.slt (nearestS h e) 128#32 then shrLo h l ((nearestS h e).toNat % 128) else 0#64) +
        up (bif BitVec.slt (nearestB h e) 0#32 then 0#32 else nearestB h e) <<< 53 + 1#64) >>> 1 =
      asif_m64_nearest (h ++ l) e := by
  have p := nearestS_pos n he
  have hb : (e + (128#32 - clzll h)) + 1021#32 = nearestB h e := by
    unfold nearestB; rw [lo_clz64 n]; generalize clzll h = c; bv_omega
  have hs : (bif BitVec.slt (nearestB h e) 0#32 then 128#32 - clzll h - 54#32 - nearestB h e
      else 128#32 - clzll h - 54#32) = nearestS h e := by
    unfold nearestS
    rw [lo_clz64 n]
    generalize clzll h = c
    generalize nearestB h e = b
    cases BitVec.slt b 0#32 <;> simp only [Bool.cond_true, Bool.cond_false] <;> bv_omega
  unfold asif_m64_nearest asif_m64_halves
  dsimp only
  rw [show ((h ++ l) >>> 64).setWidth 64 = h from wide_high h l, hb]
  have split : (bif BitVec.slt (nearestB h e) 0#32 then
      (128#32 - clzll h - 54#32 - nearestB h e, 0#32)
      else (128#32 - clzll h - 54#32, nearestB h e)) =
      (nearestS h e, bif BitVec.slt (nearestB h e) 0#32 then 0#32 else nearestB h e) := by
    rw [← hs]; cases BitVec.slt (nearestB h e) 0#32 <;> rfl
  rw [split]
  dsimp only
  rw [shl53, BitVec.add_comm (up _ <<< 53)]
  rw [shift_code l p]

/-! ### `asif_m64_to_fix`: a number of 128 bits from the sum of two doubles -/

/-- The significand of `hi`, and the low word of the pair as an integer. -/
def mant (u : W64) : W64 := (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64
def fixS (u l : W64) : W64 := dmul l ((0x86f#64 - u >>> 52) <<< 52)
def fixT (u l : W64) : W64 :=
  cond (dlt (dabs (fixS u l)) 0x43e0000000000000#64) (d2i64 (fixS u l)) 0#64

theorem mant_bit (u : W64) {i : Nat} (h : i < 64) :
    (mant u).getLsbD i = (decide (i < 52) && u.getLsbD i || decide (i = 52)) := by
  have m : ∀ i < 64, (0xfffffffffffff#64).getLsbD i = decide (i < 52) := by decide
  have o : ∀ i < 64, (0x10000000000000#64).getLsbD i = decide (i = 52) := by decide
  unfold mant
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, m i h, o i h, Bool.and_comm]

/-- The high word of the shifted significand. -/
theorem mant_shr (u : W64) :
    (u >>> 3 &&& 0x1ffffffffffff#64) + 0x2000000000000#64 = mant u >>> 3 := by
  unfold mant
  rw [or_lit_sum _ _ _ (by decide), mask_sum_shr _ _ _ _ (by decide) (by decide)]
  rfl

theorem mant_shl (u : W64) : mant u <<< 61 = u <<< 61 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, mant_bit u (by omega)]
  by_cases c : i < 61
  · simp [c]
  · rw [decide_eq_true (show i - 61 < 52 by omega), decide_eq_false (show ¬ i - 61 = 52 by omega),
      Bool.true_and, Bool.or_false]

/-- The sign and the exponent stay in their place. -/
theorem high_bits (u : W64) : u &&& 0xfff0000000000000#64 = u >>> 52 <<< 52 := by
  have m : ∀ i < 64, (0xfff0000000000000#64).getLsbD i = decide (52 ≤ i) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, m i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases c : i < 52
  · simp [c, show ¬ 52 ≤ i by omega]
  · simp [c, hi, show 52 ≤ i by omega, show 52 + (i - 52) = i by omega]

/-- The exponent for the factor of `lo`. -/
theorem scale_eq (u : W64) : (0x86f#64 - u >>> 52) <<< 52 =
    0x86f0000000000000#64 - (u &&& 0xfff0000000000000#64) := by
  rw [high_bits]
  generalize u >>> 52 = x
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (0x86f#64).toNat = 0x86f from rfl,
    show (0x86f0000000000000#64).toNat = 0x86f * 2^52 from rfl]
  omega

theorem wide_fix (m t : W64) :
    BitVec.setWidth 128 m <<< 61 + BitVec.signExtend 128 t =
    (t.sshiftRight 63 + m >>> 3 + bit64 (carryOut t (m <<< 61) false)) ++ (t + m <<< 61) := by
  rw [wide_zext, wide_sext, wide_shl_lit _ _ _ (by decide), wide_add, BitVec.add_comm _ t,
    carryOut_comm, BitVec.add_comm _ (t.sshiftRight 63)]
  rw [show (0#64 : W64) <<< 61 ||| m >>> (64 - 61) = m >>> 3 by simp]
  rfl

/-- The value in two words. -/
theorem fix_v (u l : W64) : (asif_m64_to_fix u l).v =
    ((fixT u l).sshiftRight 63 + mant u >>> 3 + bit64 (carryOut (fixT u l) (u <<< 61) false)) ++
      (fixT u l + u <<< 61) := by
  rw [← mant_shl u, ← wide_fix]
  unfold asif_m64_to_fix fixT fixS mant
  rfl

theorem fix_e (u l : W64) : (asif_m64_to_fix u l).e = lo (u >>> 52) - 0x470#32 := by
  unfold asif_m64_to_fix lo
  rfl

/-- `ja` after a comparison with `2^63`, also for a NaN. -/
theorem not_below (a : W64) :
    (!dle a 0x43e0000000000000#64 ||
      !(dlt 0x43e0000000000000#64 a || dlt a 0x43e0000000000000#64)) =
        !dlt a 0x43e0000000000000#64 := by
  have p : dle 0x43e0000000000000#64 0x43e0000000000000#64 = true := by decide +kernel
  unfold dle Ordered.ordLe at p
  unfold dle dlt Ordered.ordLe Ordered.ordLt
  rw [decide_eq_true_eq] at p
  revert p
  generalize Ordered.word _ (0x43e0000000000000#64).toNat = c
  generalize Ordered.word _ a.toNat = x
  intro p
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- The conversion on x86-64: `cvttsd2si`, and zero by a mask. -/
theorem fixT_x (u l : W64) :
    let s := dmul l (0x86f0000000000000#64 - (u &&& 0xfff0000000000000#64))
    (bif !dle (dabs s) 0x43e0000000000000#64 ||
        !(dlt 0x43e0000000000000#64 (dabs s) || dlt (dabs s) 0x43e0000000000000#64)
      then 0#64 else (Un.d2iX 64).eval s) = fixT u l := by
  dsimp only
  rw [not_below, ← scale_eq]
  refine Eq.trans ?_ (AsIf.Machine.to_fix_x (fixS u l))
  unfold fixS
  cases dlt _ _ <;> rfl

/-- The conversion on AArch64: `fcvtzs`. -/
theorem fixT_a (u l : W64) :
    let s := dmul l (0x86f0000000000000#64 - (u &&& 0xfff0000000000000#64))
    (bif dlt (dabs s) 0x43e0000000000000#64 then (Un.d2iA 64).eval s else 0#64) = fixT u l := by
  dsimp only
  rw [← scale_eq]
  exact AsIf.Machine.to_fix_a (fixS u l)

theorem lo_mod_128 (b : W64) : (lo b).toNat % 128 = b.toNat % 128 := by
  rw [show (lo b).toNat = b.toNat % 2^32 from BitVec.toNat_setWidth ..]; omega

/-! ### `asif_m64_dd_code` -/

/-- The sum of the exponents, and what the two calls of `asif_m64_nearest` need. -/
theorem dd_code_pre {u l : W64} {k b : W} (b0 : 0 < b.toNat) (k0 : -2^30 ≤ k.toInt)
    (k1 : k.toInt < 2^30) :
    let f := asif_m64_to_fix u l
    2^64 ≤ (f.v - f.v >>> b.toNat).toNat ∧ 2^64 ≤ (f.v + f.v >>> b.toNat).toNat ∧
      (f.e + k).toInt + 1149 < 2^31 := by
  dsimp only
  obtain ⟨v1, v2, e1, e2⟩ := Math64.Defined.to_fix_range u l
  obtain ⟨s1, s2⟩ := Math64.Defined.shifted_error u l (bits := b.toNat) b0
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_sub]; omega
  · rw [BitVec.toNat_add]; omega
  · rw [BitVec.toInt_add]; simp only [Int.bmod_def]; omega

theorem high_ne {h l : W64} (e : 2^64 ≤ (h ++ l).toNat) : h ≠ 0#64 := by
  rintro rfl
  have := l.isLt
  rw [show (0#64 ++ l).toNat = _ from wide_toNat 0#64 l, show (0#64).toNat = 0 from rfl] at e
  omega

/-- `asif_m64_dd_code` after the conversion. `x4` and `x3` are the words of the value, `x7` and `x8`
those of the error, and `w` is the exponent. -/
theorem dd_code_of {h l x3 x4 x7 x8 : W64} {k b w : W} (b0 : 0 < b.toNat) (b1 : b.toNat < 128)
    (k0 : -2^30 ≤ k.toInt) (k1 : k.toInt < 2^30)
    (e3 : x3 = fixT (dadd h l) (dsub l (dsub (dadd h l) h)) + dadd h l <<< 61)
    (e4 : x4 = (fixT (dadd h l) (dsub l (dsub (dadd h l) h))).sshiftRight 63 +
      (dadd h l >>> 3 &&& 0x1ffffffffffff#64) + bit64 (carryOut
        (fixT (dadd h l) (dsub l (dsub (dadd h l) h))) (dadd h l <<< 61) false) +
      0x2000000000000#64)
    (e7 : x7 = x4 >>> (b.toNat % 128)) (e8 : x8 = shrLo x4 x3 (b.toNat % 128))
    (ew : w = k + lo (dadd h l >>> 52) - 0x470#32) :
    (x4 - x7 - bit64 (BitVec.ult x3 x8) ≠ 0#64 ∧ w.toInt + 1149 < 2147483648) ∧
    (x7 + x4 + bit64 (carryOut x8 x3 false) ≠ 0#64 ∧ w.toInt + 1149 < 2147483648) ∧
    asif_m64_nearest ((x4 - x7 - bit64 (BitVec.ult x3 x8)) ++ (x3 - x8)) w =
      (asif_m64_dd_code ⟨h, l⟩ k b).c ∧
    bit (asif_m64_nearest ((x4 - x7 - bit64 (BitVec.ult x3 x8)) ++ (x3 - x8)) w ==
      asif_m64_nearest ((x7 + x4 + bit64 (carryOut x8 x3 false)) ++ (x8 + x3)) w) =
        (asif_m64_dd_code ⟨h, l⟩ k b).sure := by
  have pre := dd_code_pre (u := dadd h l) (l := dsub l (dsub (dadd h l) h)) b0 k0 k1
  have v := fix_v (dadd h l) (dsub l (dsub (dadd h l) h))
  have e := fix_e (dadd h l) (dsub l (dsub (dadd h l) h))
  rw [← mant_shr] at v
  rw [show ∀ a b c d : W64, a + (b + c) + d = a + b + d + c from fun _ _ _ _ => by ac_rfl, ← e4,
    ← e3] at v
  rw [Nat.mod_eq_of_lt b1] at e7 e8
  have ve : (asif_m64_to_fix (dadd h l) (dsub l (dsub (dadd h l) h))).v >>> b.toNat = x7 ++ x8 := by
    rw [v, e7, e8]; exact wide_shr x4 x3 _
  have vs : (x4 ++ x3) - (x7 ++ x8) = (x4 - x7 - bit64 (BitVec.ult x3 x8)) ++ (x3 - x8) :=
    wide_sub x4 x3 x7 x8
  have va : (x4 ++ x3) + (x7 ++ x8) = (x7 + x4 + bit64 (carryOut x8 x3 false)) ++ (x8 + x3) :=
    (BitVec.add_comm _ _).trans (wide_add x7 x8 x4 x3)
  have hw : (asif_m64_to_fix (dadd h l) (dsub l (dsub (dadd h l) h))).e + k = w := by
    rw [e, ew, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
  dsimp only at pre
  rw [ve, v, vs, va, hw] at pre
  have c : (asif_m64_dd_code ⟨h, l⟩ k b).c =
      asif_m64_nearest ((x4 - x7 - bit64 (BitVec.ult x3 x8)) ++ (x3 - x8)) w := by
    rw [← vs, ← hw, ← ve, ← v]; rfl
  have d : (asif_m64_dd_code ⟨h, l⟩ k b).sure = bit ((asif_m64_dd_code ⟨h, l⟩ k b).c ==
      asif_m64_nearest ((x7 + x4 + bit64 (carryOut x8 x3 false)) ++ (x8 + x3)) w) := by
    rw [← va, ← hw, ← ve, ← v]; rfl
  rw [d, c]
  exact ⟨⟨high_ne pre.1, pre.2.2⟩, ⟨high_ne pre.2.1, pre.2.2⟩, rfl, rfl⟩

/-! ### `asif_m64_dd_near` -/

/-- The two sums of `asif_m64_dd_near`. -/
def nearUp (h l : W64) (b : W) : W64 := dadd h (dadd l (dmul h (up (1023#32 - b) <<< 52)))
def nearDown (h l : W64) (b : W) : W64 := dadd h (dsub l (dmul h (up (1023#32 - b) <<< 52)))

theorem dd_near_same {h l : W64} {b : W} (e : deq (nearUp h l b) (nearDown h l b) = true) :
    asif_m64_dd_near ⟨h, l⟩ b = ⟨nearUp h l b, 1#32⟩ := by
  unfold asif_m64_dd_near
  exact (congrArg (cond · _ _) e).trans rfl

theorem dd_near_other {h l : W64} {b : W} (e : deq (nearUp h l b) (nearDown h l b) = false) :
    asif_m64_dd_near ⟨h, l⟩ b = asif_m64_dd_code ⟨h, l⟩ 0#32 b := by
  unfold asif_m64_dd_near
  exact (congrArg (cond · _ _) e).trans rfl

theorem near_num {h l : W64} {b : W} (fh : Float64.finite h) (fl : Float64.finite l)
    (b1 : b.toNat < 128) :
    isNaN64 (nearUp h l b) = false ∧ isNaN64 (nearDown h l b) = false :=
  Places.dd_near (p := ⟨h, l⟩) ⟨fh, fl⟩ (by omega)

/-- `vucomisd` with `jne` and `jp`. -/
theorem deq_flags {a b : W64} (h : (isNaN64 a || isNaN64 b) = false) :
    deq a b = !(dlt a b || dlt b a) := by
  obtain ⟨na, nb⟩ := Bool.or_eq_false_iff.mp h
  have l : deq a b = (dle a b && dle b a) := by
    unfold deq dle Ordered.ordEq Ordered.ordLe
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    omega
  rw [l, Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    ← Bool.not_eq_true, ← Bool.not_eq_true, Range.dlt_key, Range.dlt_key, Range.dle_key,
    Range.dle_key]
  simp only [na, nb, true_and]
  omega

end AsIf.Machine.Math64.Round
