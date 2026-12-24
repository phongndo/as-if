import AsIf.Machine.Math64.Exp

/-!
The rounding of a power in machine code: the midpoint `asif_m64_mid`, the sum `asif_m64_to_fix` in
two words, and the ways through `power_near`, `power_hard` and `power_round`.
-/

namespace AsIf.Machine.Math64.PowerRound

open AsIf.Machine.Sym AsIf.Math64 Range

/-! ### Comparisons -/

/-- The condition codes "below or equal, or no order" of x86 after `ucomisd`. -/
theorem not_above (a b : W64) : (!dle a b || !(dlt b a || dlt a b)) = !dlt a b := by
  cases l : dlt a b with
  | false =>
    cases g : dlt b a with
    | false => simp
    | true =>
      have := dlt_key.mp g
      have : dle a b = false := by
        cases e : dle a b with
        | false => rfl
        | true => have := dle_key.mp e; omega
      rw [this]; rfl
  | true =>
    obtain ⟨na, nb, k⟩ := dlt_key.mp l
    rw [dle_key.mpr ⟨na, nb, by omega⟩]
    simp

theorem deq_key {a b : W64} : deq a b = true ↔ isNaN64 a = false ∧ isNaN64 b = false ∧
    key a = key b := by
  unfold deq Ordered.ordEq
  rw [decide_eq_true_eq]
  change 0 < Ordered.word Float64.F a.toNat ∧
    Ordered.word Float64.F a.toNat = Ordered.word Float64.F b.toNat ↔ _
  constructor
  · intro ⟨p, l⟩
    have na := not_nan p
    have nb := not_nan (l ▸ p)
    have := order_key na
    have := order_key nb
    exact ⟨na, nb, by omega⟩
  · intro ⟨na, nb, l⟩
    have := order_key na
    have := order_key nb
    exact ⟨order_pos na, by omega⟩

/-- The condition "greater, or no order" of AArch64 after `fcmp`, negated: "greater". -/
theorem greater (a b : W64) :
    (!deq a b && dlt a b == (isNaN64 a || isNaN64 b)) = dlt b a := by
  rw [Bool.eq_iff_iff, dlt_key]
  cases na : isNaN64 a with
  | true =>
    have : dlt a b = false := Bool.eq_false_iff.mpr fun h => by
      rw [(dlt_key.mp h).1] at na; cases na
    simp [this]
  | false =>
    cases nb : isNaN64 b with
    | true =>
      have : dlt a b = false := Bool.eq_false_iff.mpr fun h => by
        rw [(dlt_key.mp h).2.1] at nb; cases nb
      simp [this]
    | false =>
      have l : dlt a b = decide (key a < key b) := by
        rw [Bool.eq_iff_iff, dlt_key, decide_eq_true_eq]; simp only [na, nb, true_and]
      have e : deq a b = decide (key a = key b) := by
        rw [Bool.eq_iff_iff, deq_key, decide_eq_true_eq]; simp only [na, nb, true_and]
      rw [l, e]
      simp only [Bool.or_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        beq_false, true_and]
      omega

/-- The condition "less or equal" of AArch64 after `fcmp`, negated. -/
theorem not_less (a b : W64) : (!dlt a b && !deq a b) = !dle a b := by
  rw [← Bool.not_or]
  congr 1
  rw [Bool.eq_iff_iff, Bool.or_eq_true, dlt_key, deq_key, dle_key]
  constructor
  · rintro (⟨x, y, z⟩ | ⟨x, y, z⟩) <;> exact ⟨x, y, by omega⟩
  · intro ⟨x, y, z⟩
    rcases Int.lt_or_eq_of_le z with z | z
    · exact .inl ⟨x, y, z⟩
    · exact .inr ⟨x, y, z⟩

/-- Equality is that no number is below the other, for two numbers. -/
theorem deq_flags {a b : W64} (na : isNaN64 a = false) (nb : isNaN64 b = false) :
    deq a b = !(dlt a b || dlt b a) := by
  have l {x y : W64} (nx : isNaN64 x = false) (ny : isNaN64 y = false) :
      dlt x y = decide (key x < key y) := by
    rw [Bool.eq_iff_iff, dlt_key, decide_eq_true_eq]
    simp only [nx, ny, true_and]
  have e : deq a b = decide (key a = key b) := by
    rw [Bool.eq_iff_iff, deq_key, decide_eq_true_eq]
    simp only [na, nb, true_and]
  rw [e, l na nb, l nb na, Bool.eq_iff_iff, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not]
  omega

/-! ### Words -/

theorem lo_beq_zero {a : W64} (h : a.toNat < 2^32) : (lo a == 0#32) = (a == 0#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj, lo_toNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A shift by 52 or more sees the low half only. -/
theorem shl_lo {a b : W64} (h : lo a = lo b) : a <<< 52 = b <<< 52 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases c : i < 52
  · simp [c]
  · have e := congrArg (·.getLsbD (i - 52)) h
    simp only [lo_bits, show i - 52 < 32 by omega, decide_true, Bool.true_and] at e
    rw [e]

theorem exponent_zero (c : W64) :
    (lo (c >>> 52) == 0#32) = BitVec.ult c 0x10000000000000#64 := by
  have := c.isLt
  rw [lo_beq_zero (by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega),
    Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, ult_toNat, decide_eq_true_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-! ### The midpoint -/

/-- Twice the mantissa, and one. -/
def midM (c : W64) : W64 := 2#64 * (cond (lo (c >>> 52) == 0#32) (c &&& 0xfffffffffffff#64)
  (c &&& 0xfffffffffffff#64 ||| 0x10000000000000#64)) + 1#64

theorem double_fraction (c : W64) :
    c + c &&& 0x1ffffffffffffe#64 = 2#64 * (c &&& 0xfffffffffffff#64) := by
  have e : c + c = c <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have f : 2#64 * (c &&& 0xfffffffffffff#64) = (c &&& 0xfffffffffffff#64) <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [e, f, BitVec.shiftLeft_and_distrib]
  rfl

theorem midM_eq (c : W64) : midM c = (bif BitVec.ult c 0x10000000000000#64 then
    c + c &&& 0x1ffffffffffffe#64
    else (c + c &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) + 1#64 := by
  unfold midM
  rw [exponent_zero, double_fraction,
    or_eq_add (x := c &&& 0xfffffffffffff#64) (y := 0x10000000000000#64)
      (by rw [BitVec.and_assoc]; exact BitVec.and_zero)]
  cases BitVec.ult c 0x10000000000000#64
  · rw [Bool.cond_false, Bool.cond_false, BitVec.mul_add]; rfl
  · rfl

/-- The same with a mask of 52 bits and the last bit set by `|||`. -/
theorem midM_or (c : W64) : (bif BitVec.ult c 0x10000000000000#64 then
    BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1
    else (c <<< 1 &&& 0x1ffffffffffffe#64) + 0x20000000000000#64) ||| 1#64 = midM c := by
  have d : c <<< 1 = c + c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have w : BitVec.setWidth 64 (BitVec.setWidth 52 c) <<< 1 = c + c &&& 0x1ffffffffffffe#64 := by
    have f : BitVec.setWidth 64 (BitVec.setWidth 52 c) = c &&& 0xfffffffffffff#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).trans
        (Nat.and_two_pow_sub_one_eq_mod c.toNat 52).symm
    rw [f, double_fraction]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have one {x : W64} (h : x.toNat % 2 = 0) : x ||| 1#64 = x + 1#64 := by
    refine or_eq_add (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 1).trans h
  rw [midM_eq, w, d]
  refine one ?_
  rw [double_fraction]
  cases BitVec.ult c 0x10000000000000#64
  · rw [Bool.cond_false, BitVec.toNat_add, BitVec.toNat_mul]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [Bool.cond_true, BitVec.toNat_mul]
    simp only [BitVec.toNat_ofNat]
    omega

theorem midM_ne (c : W64) : midM c ≠ 0#64 := by
  intro h
  have := congrArg (·.toNat % 2) h
  unfold midM at this
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at this
  omega

theorem mid_eq (c : W64) : asif_m64_mid c = ⟨midM c <<< (clzll (midM c)).toNat,
    (cond (lo (c >>> 52) == 0#32) 1#32 (lo (c >>> 52))) - 0x434#32 - clzll (midM c)⟩ := rfl

/-- The midpoint without its low 6 bits, and its exponent, as `power_near` passes them on. -/
theorem mid_code (c : W64) :
    (asif_m64_mid c).m >>> 6 = midM c <<< ((clz64 (midM c)).toNat % 64) >>> 6 ∧
    (asif_m64_mid c).e + 63#32 = (bif BitVec.ult c 0x10000000000000#64 then 0xfffffc0c#32
      else lo (c >>> 52) - 1013#32) - lo (clz64 (midM c)) := by
  rw [mid_eq, clz64_up (midM_ne c), up_mod_64, lo_up, Nat.mod_eq_of_lt (clzll_lt _), exponent_zero]
  refine ⟨rfl, ?_⟩
  dsimp only
  generalize clzll (midM c) = z
  generalize lo (c >>> 52) = b
  cases BitVec.ult c 0x10000000000000#64 <;> simp only [Bool.cond_true, Bool.cond_false] <;>
    bv_omega

/-- The exponent field, taken in 64 bits. -/
theorem exponent_field (y : W64) :
    (y >>> 52 &&& 0x7ff#64 == 0#64) = (lo (y >>> 52) &&& 0x7ff#32 == 0#32) ∧
      lo (y >>> 52 &&& 0x7ff#64) = lo (y >>> 52) &&& 0x7ff#32 := by
  have l : lo (y >>> 52 &&& 0x7ff#64) = lo (y >>> 52) &&& 0x7ff#32 := lo_and _ _
  refine ⟨?_, l⟩
  rw [← l, lo_beq_zero]
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem fraction_or (y : W64) : (y &&& 0xfffffffffffff#64) + 0x10000000000000#64 =
    y &&& 0xfffffffffffff#64 ||| 0x10000000000000#64 :=
  (or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero)).symm

/-! ### `power_near` -/

/-- The comparison that `power_near` asks for, and its answer. The code gives the arguments, and the
mantissa of the midpoint is in the range that `ln_side` accepts. -/
theorem power_near_way {c y mb m z : W64} {eb i s e : W}
    (hp : (mb = 0#64 ∨ Mantissa mb) ∧ Ends fun n => asif_m64_power_near n c y mb eb)
    (hi : i = lo (y >>> 63))
    (hm : m = cond (lo (y >>> 52) &&& 0x7ff#32 == 0#32) (y &&& 0xfffffffffffff#64)
      (y &&& 0xfffffffffffff#64 ||| 0x10000000000000#64))
    (hs : s = cond (lo (y >>> 52) &&& 0x7ff#32 == 0#32) 0x432#32
      (0x433#32 - (lo (y >>> 52) &&& 0x7ff#32)))
    (hz : z = (asif_m64_mid c).m >>> 6) (he : e = (asif_m64_mid c).e + 63#32) :
    ((mb = 0#64 ∨ Mantissa mb) ∧ Mantissa z ∧ Ends fun n => asif_m64_ln_side n i m s mb eb z e) ∧
      c + up (limit fun n => asif_m64_ln_side n i m s mb eb z e) =
        limit fun n => asif_m64_power_near n c y mb eb := by
  subst hi hm hs hz he
  obtain ⟨b, h⟩ := hp
  simp only [power_near_eq] at h ⊢
  refine ⟨⟨b, Defined.mid_mantissa c, h.of_bind⟩, ?_⟩
  rw [(limit_bind (ln_side_mono ..) (fun _ => Mono.some _) h).2]
  exact (limit_some fun _ => rfl).symm

/-! ### `power_hard` -/

theorem error_shift (u : W64) : (0x86f#64 - u >>> 52) <<< 52 =
    0x86f0000000000000#64 - (u &&& 0xfff0000000000000#64) := by
  have e : u &&& 0xfff0000000000000#64 = (u >>> 52) <<< 52 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have k : (0xfff0000000000000#64).getLsbD i = decide (52 ≤ i) := by
      have : ∀ i < 64, (0xfff0000000000000#64).getLsbD i = decide (52 ≤ i) := by decide +kernel
      exact this i hi
    rw [BitVec.getLsbD_and, k, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : i < 52
    · simp [c, show ¬ 52 ≤ i by omega]
    · simp [c, hi, show 52 ≤ i by omega, show 52 + (i - 52) = i by omega]
  rw [e, lit_sub_shl _ _ _ (by decide)]
  rfl

/-- The rest of the sum in units of the last place, as an integer. -/
def fixT (u l : W64) : W64 :=
  let s := dmul l (0x86f0000000000000#64 - (u &&& 0xfff0000000000000#64))
  cond (dlt (dabs s) 0x43e0000000000000#64) (d2i64 s) 0#64

/-- The high word of the sum. -/
def fixH (u l : W64) : W64 :=
  (fixT u l).sshiftRight 63 + (u >>> 3 &&& 0x1ffffffffffff#64) +
    bit64 (carryOut (fixT u l) (u <<< 61) false) + 0x2000000000000#64

/-- `asif_m64_to_fix` in two words. -/
theorem to_fix_wide (u l : W64) :
    asif_m64_to_fix u l = ⟨wide (fixH u l) (fixT u l + u <<< 61), lo (u >>> 52) - 0x470#32⟩ := by
  have hi : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 3 =
      (u >>> 3 &&& 0x1ffffffffffff#64) + 0x2000000000000#64 := by
    rw [BitVec.ushiftRight_or_distrib, BitVec.ushiftRight_and_distrib]
    exact or_eq_add (by rw [BitVec.and_assoc]; exact BitVec.and_zero)
  have low : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) <<< 61 = u <<< 61 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_and]
    by_cases c : i < 61
    · simp [c]
    · have key : ∀ j < 3, (0xfffffffffffff#64).getLsbD j = true ∧
          (0x10000000000000#64).getLsbD j = false := by decide
      rw [(key (i - 61) (by omega)).1, (key (i - 61) (by omega)).2, Bool.and_true, Bool.or_false]
  unfold asif_m64_to_fix
  dsimp only
  rw [error_shift]
  change Sfix.mk (_ + BitVec.signExtend 128 (fixT u l)) _ = _
  have z (x : W64) : 0#64 <<< 61 ||| x >>> (64 - 61) = x >>> 3 := by
    rw [show 0#64 <<< 61 = 0#64 from rfl, BitVec.zero_or]
  unfold fixH
  generalize fixT u l = t
  have c (x y k b : W64) : x + k + y + b = y + x + b + k := by ac_rfl
  rw [wide_sext, wide_zext, wide_shl_lit _ _ 61 (by decide), z, wide_add, low, hi,
    BitVec.add_comm (u <<< 61), carryOut_comm, c]
  rfl

theorem fix_pre {u l : W64} {k : W} (k0 : -2^30 ≤ k.toInt) (k1 : k.toInt < 2^30) :
    fixH u l - bit64 (BitVec.ult (fixT u l + u <<< 61) 0x480000000000#64) ≠ 0#64 ∧
    fixH u l + bit64 (carryOut (fixT u l + u <<< 61) 0x480000000000#64 false) ≠ 0#64 ∧
    (lo (u >>> 52) - 0x470#32 + k).toInt + 1149 < 2^31 := by
  obtain ⟨v0, v1, e0, e1⟩ := Defined.to_fix_range u l
  rw [to_fix_wide] at v0 v1 e0 e1
  dsimp only at v0 v1 e0 e1
  rw [wide_toNat] at v0 v1
  have := (fixT u l + u <<< 61).isLt
  generalize fixH u l = h at *
  have b (p : Bool) : (bit64 p).toNat ≤ 1 := by cases p <;> decide
  refine ⟨fun g => ?_, fun g => ?_, ?_⟩
  · have := congrArg BitVec.toNat g
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    have := b (BitVec.ult (fixT u l + u <<< 61) 0x480000000000#64)
    omega
  · have := congrArg BitVec.toNat g
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := b (carryOut (fixT u l + u <<< 61) 0x480000000000#64 false)
    omega
  · rw [BitVec.toInt_add]
    simp only [Int.bmod_def]
    omega

/-- `x - K` for `K = 0x480000000000`, made as an addition of `-K`, has no carry if it borrows. -/
theorem no_carry (x : W64) :
    (!carryOut 0xffffb80000000000#64 x false) = BitVec.ult x 0x480000000000#64 := by
  have := x.isLt
  unfold carryOut
  rw [ult_toNat, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [BitVec.toNat_ofNat, Bool.toNat_false]
  omega

/-- The carry of an addition of `K`, as a comparison. -/
theorem carry_above (x : W64) :
    (!BitVec.ult x 0xffffb80000000000#64) = carryOut x 0x480000000000#64 false := by
  have := x.isLt
  unfold carryOut
  rw [ult_toNat, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [BitVec.toNat_ofNat, Bool.toNat_false]
  omega

/-- The two roundings of `power_hard`. -/
def hardC (a b : W64) (k : W) (up : Bool) : W64 :=
  let u := dadd a b
  let l := dsub b (dsub u a)
  let low := fixT u l + u <<< 61
  let e := lo (u >>> 52) - 0x470#32 + k
  bif up then asif_m64_nearest ((fixH u l + bit64 (carryOut low 0x480000000000#64 false)) ++
    (low + 0x480000000000#64)) e
  else asif_m64_nearest ((fixH u l - bit64 (BitVec.ult low 0x480000000000#64)) ++
    (low - 0x480000000000#64)) e

theorem power_hard_eq (n : Nat) (a b : W64) (k : W) (y mb : W64) (eb : W) :
    asif_m64_power_hard n ⟨a, b⟩ k y mb eb = cond (hardC a b k false == hardC a b k true)
      (some (hardC a b k false)) (asif_m64_power_near n (hardC a b k false) y mb eb) := by
  unfold asif_m64_power_hard asif_m64_fast_two_sum
  dsimp only
  rw [to_fix_wide]
  dsimp only
  rw [show 0x480000000000#128 = wide 0#64 0x480000000000#64 from by decide +kernel, wide_sub,
    wide_add, BitVec.sub_zero, BitVec.add_zero]
  rfl

theorem power_hard_way {a b y mb : W64} {k eb : W}
    (h : Ends fun n => asif_m64_power_hard n ⟨a, b⟩ k y mb eb) :
    ((hardC a b k false == hardC a b k true) = true →
      hardC a b k false = limit fun n => asif_m64_power_hard n ⟨a, b⟩ k y mb eb) ∧
    ((hardC a b k false == hardC a b k true) = false →
      (Ends fun n => asif_m64_power_near n (hardC a b k false) y mb eb) ∧
      (limit fun n => asif_m64_power_near n (hardC a b k false) y mb eb) =
        limit fun n => asif_m64_power_hard n ⟨a, b⟩ k y mb eb) := by
  simp only [power_hard_eq] at h ⊢
  refine ⟨fun e => ?_, fun e => ?_⟩
  · simp only [e, Bool.cond_true]
    exact (limit_some fun _ => rfl).symm
  · simp only [e, Bool.cond_false] at h ⊢
    exact ⟨h, trivial⟩

/-! ### `power_round` -/

/-- The exponents of normal results, as one comparison. -/
theorem normal_range (k : W) : BitVec.ult (k + 1021#32) 2044#32 =
    (BitVec.sle (-1021#32) k && BitVec.sle k 1022#32) := by
  have := k.isLt
  have e := BitVec.toInt_eq_toNat_cond k
  rw [Bool.eq_iff_iff, Bool.and_eq_true, ult_toNat, decide_eq_true_eq, BitVec.sle_eq_decide,
    BitVec.sle_eq_decide, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_add,
    show (-1021#32).toInt = -1021 from by decide, show (1022#32).toInt = 1022 from by decide]
  simp only [BitVec.toNat_ofNat]
  split at e <;> omega

/-- The other exponents, as `cmp` and `b.hi` test them. -/
theorem above_range (k : W) : (!BitVec.ult (k + 1021#32) 0x7fb#32 && !k == 1022#32) =
    !BitVec.ult (k + 1021#32) 2044#32 := by
  have := k.isLt
  have e : (k == 1022#32) = decide (k.toNat = 1022) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    rfl
  rw [e, ult_toNat, ult_toNat, BitVec.toNat_add, ← Bool.not_or]
  refine congrArg not ?_
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The two sums of `power_round`. -/
def roundU (a b : W64) : W64 := dadd a (dadd b 0x3ba5000000000000#64)
def roundD (a b : W64) : W64 := dadd a (dadd b 0xbba5000000000000#64)

theorem power_round_way {a b y mb : W64} {k eb : W}
    (h : Ends fun n => asif_m64_power_round n ⟨a, b⟩ k y mb eb) :
    ((deq (roundU a b) (roundD a b) && BitVec.ult (k + 1021#32) 2044#32) = true →
      ∀ x : W64, lo x = k → roundU a b + x <<< 52 =
        limit fun n => asif_m64_power_round n ⟨a, b⟩ k y mb eb) ∧
    ((deq (roundU a b) (roundD a b) && BitVec.ult (k + 1021#32) 2044#32) = false →
      (Ends fun n => asif_m64_power_hard n ⟨a, b⟩ k y mb eb) ∧
      (limit fun n => asif_m64_power_hard n ⟨a, b⟩ k y mb eb) =
        limit fun n => asif_m64_power_round n ⟨a, b⟩ k y mb eb) := by
  have e (n : Nat) : asif_m64_power_round n ⟨a, b⟩ k y mb eb =
      cond (deq (roundU a b) (roundD a b) && BitVec.ult (k + 1021#32) 2044#32)
        (some (roundU a b + (k.signExtend 64) <<< 52))
        (asif_m64_power_hard n ⟨a, b⟩ k y mb eb) := by
    rw [normal_range, ← Bool.and_assoc]
    rfl
  simp only [e] at h ⊢
  refine ⟨fun g x hx => ?_, fun g => ?_⟩
  · simp only [g, Bool.cond_true]
    rw [limit_some fun _ => rfl, shl_lo (hx.trans (lo_signExtend k).symm)]
  · simp only [g, Bool.cond_false] at h ⊢
    exact ⟨h, trivial⟩

end AsIf.Machine.Math64.PowerRound
