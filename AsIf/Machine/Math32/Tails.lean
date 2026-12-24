import AsIf.Machine.Math32.E1Tail

/-!
The values of `asif_mc_trigamma_tail` and `asif_mc_dawson_tail` as the two machines compute them,
for the arguments with which `as_if_trigammaf_cr` and `as_if_dawsnf_cr` call them. The lemmas about
the parts are those of E1Tail.lean, but the gap is the one above the quotient.
-/

namespace AsIf.Machine.Tails

open AsIf.MathCore AsIf.Machine.E1Tail

variable {ux q : W}

theorem nat_of {a b : Nat} (h : Span.Is ux [(a, b)]) : a ≤ ux.toNat ∧ ux.toNat ≤ b := by
  unfold Span.Is Span.mem Span.mem at h
  rw [Bool.or_false, Span.within_iff] at h
  exact h

theorem exponent (le : 127 ≤ ux.toNat / 8388608) :
    (ux >>> 23 - 127#32).toNat = ux.toNat / 8388608 - 127 := by
  have := ux.isLt
  rw [BitVec.toNat_sub, field, show (127#32).toNat = 127 from rfl]; omega

theorem sle_exponent (le : 127 ≤ ux.toNat / 8388608) {k : Nat} (hk : k < 1000) :
    BitVec.sle (BitVec.ofNat 32 k) (ux >>> 23 - 127#32) =
    decide (k + 127 ≤ ux.toNat / 8388608) := by
  have := ux.isLt
  have e : (BitVec.ofNat 32 k).toNat = k := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond, exponent le, e]
  split <;> split <;> omega

theorem sig_least (u : W) : (asif_mc_sig u == 0x800000#32) = (u &&& 0x7fffff#32 == 0#32) := by
  rw [sig_add, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  generalize u &&& 0x7fffff#32 = f
  constructor <;> intro t
  · have t := congrArg BitVec.toNat t
    have := f.isLt
    rw [BitVec.toNat_add, show (0x800000#32).toNat = 8388608 from rfl] at t
    apply BitVec.eq_of_toNat_eq
    change f.toNat = 0
    omega
  · rw [t]; rfl

theorem gap_up_of {a : W} (ha : a = (q &&& 0x7fffff#32) <<< 1) :
    (bif ux &&& 0x7fffff#32 == 0#32 then 0x2000001#32 else a + 0x1000001#32) *
      ((ux &&& 0x7fffff#32) + 0x800000#32) = asif_mc_recip_gap (asif_mc_sig ux) q 1#32 := by
  unfold asif_mc_recip_gap
  dsimp only
  rw [sig_least, show ((1#32 : W) != 0) = true from rfl, Bool.cond_true, BitVec.mul_comm
    (asif_mc_sig ux),
    sig_add ux]
  refine congrArg (· * _) ?_
  cases ux &&& 0x7fffff#32 == 0#32 with
  | true => rw [Bool.cond_true, Bool.cond_true]; decide
  | false =>
    rw [Bool.cond_false, Bool.cond_false, sig_add q, ha]
    generalize q &&& 0x7fffff#32 = f
    have : f <<< 1 = 2#32 * f := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, Nat.mul_comm]; rfl
    rw [this, BitVec.mul_add, show 2#32 * 0x800000#32 = 0x1000000#32 by decide, BitVec.add_assoc,
      show 0x1000000#32 + 1#32 = 0x1000001#32 by decide]

/-! ### The mantissa of the quotient times 2, and the shifts -/

theorem twice_sum (q : W) :
    (q &&& 0x7fffff#32) + (q &&& 0x7fffff#32) = (q &&& 0x7fffff#32) <<< 1 := by
  generalize q &&& 0x7fffff#32 = f
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega

theorem twice_shift (q : W) : q <<< 1 &&& 0xfffffe#32 = (q &&& 0x7fffff#32) <<< 1 := by
  have d : q + q = q <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega
  rw [← d, twice_x]

/-- x86-64 subtracts in the low byte of a register with other bits above it. -/
theorem amount (w d : W) {c : Nat} (hc : c < 256) (hd : d.toNat < 256) :
    BitVec.toNat (up ((w &&& 0xffffff00#32) + BitVec.ofNat 32 c &&& 0xffffff00#32) |||
      up ((w &&& 0xffffff00#32) + BitVec.ofNat 32 c &&& 255#32) - up d &&& 255#64) % 64 =
        (c + 256 - d.toNat) % 64 := by
  have high : ∀ x : W, (x &&& 0xffffff00#32).toNat % 256 = 0 := fun x => by
    rw [BitVec.toNat_and, show 256 = 2^8 from rfl, Nat.and_mod_two_pow,
      show (0xffffff00#32).toNat % 2^8 = 0 from rfl, Nat.and_zero]
  have byte : ((w &&& 0xffffff00#32) + BitVec.ofNat 32 c &&& 255#32).toNat = c := by
    have := high w
    rw [BitVec.toNat_and, show (255#32).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have low : (up ((w &&& 0xffffff00#32) + BitVec.ofNat 32 c &&& 255#32) - up d &&& 255#64).toNat =
      (c + 256 - d.toNat) % 256 := by
    rw [BitVec.toNat_and, show (255#64).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_sub, toNat_up, toNat_up, byte]
    omega
  have := high ((w &&& 0xffffff00#32) + BitVec.ofNat 32 c)
  have s : ∀ a b : W64, (a ||| b).toNat % 64 = a.toNat % 64 ||| b.toNat % 64 := fun a b => by
    rw [BitVec.toNat_or]; exact Nat.or_mod_two_pow (n := 6)
  rw [s, low, toNat_up,
    show ((w &&& 0xffffff00#32) + BitVec.ofNat 32 c &&& 0xffffff00#32).toNat % 64 = 0 by omega,
    Nat.zero_or]
  omega

/-- A field of the exponent, times 2. -/
theorem double {m n : W} (u : W) (z : m.getLsbD 0 = false)
    (h : ∀ i < 31, m.getLsbD (i + 1) = n.getLsbD i) :
    u >>> 22 &&& m = (u >>> 23 &&& n) <<< 1 := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ushiftRight]
  cases i with
  | zero => rw [z, Bool.and_false]; rfl
  | succ i =>
    rw [h i (by omega), Nat.add_sub_cancel, show 22 + (i + 1) = 23 + i by omega]
    simp only [hi, decide_true, Bool.true_and, show ¬ i + 1 < 1 by omega, decide_false,
      Bool.not_false]

theorem double_nat (u : W) (k : Nat) (hk : k ≤ 9) :
    ((u >>> 23 &&& BitVec.ofNat 32 (2^k - 1)) <<< 1).toNat = 2 * (u.toNat / 8388608 % 2^k) := by
  have p : 2^k ≤ 2^9 := Nat.pow_le_pow_right (by decide) hk
  have q := Nat.mod_lt (u.toNat / 8388608) (Nat.two_pow_pos k)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := 2^k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, field,
    Nat.shiftLeft_eq]
  omega

theorem add_not_bit (q : W) (b : Bool) : q - bit b + 1#32 = q + bit !b := by
  cases b with
  | true =>
    rw [show bit true = 1#32 from rfl, BitVec.sub_add_cancel]; exact (BitVec.add_zero q).symm
  | false => rw [show bit false = 0#32 from rfl, BitVec.sub_zero]; rfl

/-! ### trigamma: `ux` is a number from `2^33` -/

abbrev TrigammaArg (ux : W) : Prop := Span.Is ux [(0x50000000, 0x7f7fffff)]

theorem trigamma_large (le : 175 ≤ ux.toNat / 8388608) :
    asif_mc_trigamma_tail ux q = q := by
  unfold asif_mc_trigamma_tail
  dsimp only
  rw [sle_exponent (k := 48) (by omega) (by omega), decide_eq_true (by omega)]
  rfl

theorem trigamma_of {g m : W} {j : Nat} (h : TrigammaArg ux) (lt : ux.toNat / 8388608 < 175)
    (hm : m = asif_mc_sig ux) (hg : g = asif_mc_recip_gap (asif_mc_sig ux) q 1#32)
    (hj : j = 197 - ux.toNat / 8388608) :
    q + bit (BitVec.ule (up g * up m) (1#64 <<< j)) = asif_mc_trigamma_tail ux q := by
  have n := nat_of h
  have d : (70#32 - (ux >>> 23 - 127#32)).toNat = j := by
    rw [BitVec.toNat_sub, exponent (by omega), hj, show (70#32).toNat = 70 from rfl]; omega
  unfold asif_mc_trigamma_tail
  dsimp only
  rw [sle_exponent (k := 48) (by omega) (by omega), decide_eq_false (by omega), ← hg, ← hm, d]
  rfl

theorem trigamma_less (c : BitVec.ult ux 0x57800000#32 = true) :
    ux.toNat / 8388608 < 175 := by
  have c : ux.toNat < 1468006400 := BitVec.ult_iff_toNat_lt.1 c
  omega

theorem trigamma_x (h : TrigammaArg ux) (c : BitVec.ult ux 0x57800000#32 = true) :
    let w1 := (ux &&& 0x7fffff#32) + 0x800000#32
    let w2 := (q &&& 0x7fffff#32) + (q &&& 0x7fffff#32) + 0x1000001#32
    let w3 := (w2 &&& 0xffffff00#32) + 197#32
    q - bit ((1#64 <<< (BitVec.toNat (up (w3 &&& 0xffffff00#32) |||
        up (w3 &&& 255#32) - up (ux >>> 23 &&& 255#32) &&& 255#64) % 64)).ult
      (up w1 * up ((bif ux &&& 0x7fffff#32 == 0#32 then 0x2000001#32 else w2) * w1))) + 1#32 =
        asif_mc_trigamma_tail ux q := by
  have lt := trigamma_less c
  have n := nat_of h
  have e : (ux >>> 23 &&& 255#32).toNat = ux.toNat / 8388608 := by
    rw [BitVec.toNat_and, show (255#32).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      field]
    omega
  dsimp only
  rw [add_not_bit, ← BitVec.ule_eq_not_ult, BitVec.mul_comm (up _) (up _)]
  refine trigamma_of h lt (sig_add ux).symm (gap_up_of (twice_sum q)) ?_
  rw [show 197#32 = BitVec.ofNat 32 197 from rfl, amount _ _ (by decide) (by omega), e]
  omega

theorem trigamma_a (h : TrigammaArg ux) (c : (ux >>> 23).ult 175#32 = true) :
    let w1 := (ux &&& 0x7fffff#32) + 0x800000#32
    let x2 := up ((bif ux &&& 0x7fffff#32 == 0#32 then 0x2000001#32
      else (q <<< 1 &&& 0xfffffe#32) + 0x1000001#32) * w1) * up w1
    let x3 := 1#64 <<< (BitVec.toNat (197#32 - ux >>> 23) % 64)
    q + bit (!BitVec.ult x3 x2) = asif_mc_trigamma_tail ux q := by
  have lt : ux.toNat / 8388608 < 175 := by
    have c := BitVec.ult_iff_toNat_lt.1 c
    rwa [field] at c
  have n := nat_of h
  dsimp only
  rw [← BitVec.ule_eq_not_ult]
  refine trigamma_of h lt (sig_add ux).symm (gap_up_of (twice_shift q)) ?_
  rw [BitVec.toNat_sub, field, show (197#32).toNat = 197 from rfl]
  omega

theorem trigamma_done_x (c : BitVec.ult ux 0x57800000#32 = false) :
    q = asif_mc_trigamma_tail ux q := by
  refine (trigamma_large (Nat.le_of_not_lt fun l => ?_)).symm
  have t : BitVec.ult ux 0x57800000#32 = true :=
    BitVec.ult_iff_toNat_lt.2 (show ux.toNat < 1468006400 by omega)
  exact Bool.noConfusion (t.symm.trans c)

theorem trigamma_done_a (c : (ux >>> 23).ult 175#32 = false) :
    q = asif_mc_trigamma_tail ux q := by
  refine (trigamma_large (Nat.le_of_not_lt fun l => ?_)).symm
  have t : (ux >>> 23).ult 175#32 = true := BitVec.ult_iff_toNat_lt.2 (by rw [field]; exact l)
  exact Bool.noConfusion (t.symm.trans c)

/-! ### Dawson's integral: `ux` is a number from `2^14` to `2^125` -/

abbrev DawsonArg (ux : W) : Prop := Span.Is ux [(0x46800000, 0x7dffffff)]

/-- A square is 0 or 1 modulo 4, so its bit 1 is zero. The compilers use the mask 13. -/
theorem square_low (m : W64) : m * m &&& 15#64 = m * m &&& 13#64 := by
  have z : (m * m).getLsbD 1 = false := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, BitVec.toNat_mul]
    have r : m.toNat * m.toNat % 4 = 0 ∨ m.toNat * m.toNat % 4 = 1 := by
      rw [Nat.mul_mod]
      have : m.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize m.toNat % 4 = k at this
      match k, this with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
    omega
  have t : ∀ i < 64, i ≠ 1 → (15#64).getLsbD i = (13#64).getLsbD i := by decide
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases e : i = 1
  · rw [e, z, Bool.false_and, Bool.false_and]
  · rw [t i hi e]

theorem dawson_large (le : 151 ≤ ux.toNat / 8388608) :
    asif_mc_dawson_tail ux q = q := by
  unfold asif_mc_dawson_tail
  dsimp only
  rw [sle_exponent (k := 24) (by omega) (by omega), decide_eq_true (by omega)]
  rfl

theorem dawson_gap {g : W} (h : DawsonArg ux) (lt : ux.toNat / 8388608 < 151)
    (hg : g = asif_mc_recip_gap (asif_mc_sig ux) q 1#32) (c : BitVec.ule 0x80000#32 g = true) :
    asif_mc_dawson_tail ux q = q := by
  have n := nat_of h
  unfold asif_mc_dawson_tail
  dsimp only
  rw [sle_exponent (k := 24) (by omega) (by omega), decide_eq_false (by omega), ← hg,
    show 1#32 <<< 19 = 0x80000#32 by decide, c]
  rfl

theorem dawson_of {g m : W} {s p : W64} {j : Nat} (h : DawsonArg ux)
    (lt : ux.toNat / 8388608 < 151) (hm : m = asif_mc_sig ux)
    (hg : g = asif_mc_recip_gap (asif_mc_sig ux) q 1#32) (c : BitVec.ule 0x80000#32 g = false)
    (hs : s = up m * up m) (hj : j = 343 - 2 * (ux.toNat / 8388608))
    (hp : p = up g * (s >>> 4) + (up g * (s &&& 13#64)) >>> 4) :
    q + bit (p >>> j == 0#64) = asif_mc_dawson_tail ux q := by
  have n := nat_of h
  have d : (89#32 - 2#32 * (ux >>> 23 - 127#32)).toNat = j := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, exponent (by omega), hj, show
      (89#32).toNat = 89 from rfl,
      show (2#32).toNat = 2 from rfl]
    omega
  unfold asif_mc_dawson_tail
  dsimp only
  rw [sle_exponent (k := 24) (by omega) (by omega), decide_eq_false (by omega), ← hg, ← hm, d,
    show 1#32 <<< 19 = 0x80000#32 by decide, c, less_power _ (by omega), hp, hs, ← square_low]
  rfl

/-- The low bits of a product of 64 bits are those of the product of 32 bits. -/
theorem low_square (m : W) : up (m * m &&& 13#32) = up m * up m &&& 13#64 := by
  have b := m.isLt
  have l : m.toNat * m.toNat < 2^64 := Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' b b) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_up, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_mul, BitVec.toNat_mul, toNat_up,
    Nat.mod_eq_of_lt l, show (13#32).toNat = 13 % 2^32 from rfl, ← Nat.and_mod_two_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

theorem not_ule {a b : W} (c : BitVec.ult a b = true) : BitVec.ule b a = false := by
  rw [BitVec.ule_eq_not_ult, c]; rfl

theorem ule_of {a b : W} (c : BitVec.ult a b = false) : BitVec.ule b a = true := by
  rw [BitVec.ule_eq_not_ult, c]; rfl

theorem dawson_less (c : BitVec.ult ux 0x4b800000#32 = true) : ux.toNat / 8388608 < 151 := by
  have c : ux.toNat < 1266679808 := BitVec.ult_iff_toNat_lt.1 c
  omega

theorem dawson_x (h : DawsonArg ux) (c : BitVec.ult ux 0x4b800000#32 = true) :
    let w1 := (ux &&& 0x7fffff#32) + 0x800000#32
    let w2 := (bif ux &&& 0x7fffff#32 == 0#32 then 0x2000001#32
      else (q &&& 0x7fffff#32) + (q &&& 0x7fffff#32) + 0x1000001#32) * w1
    let w3 := (w2 &&& 0xffffff00#32) + 87#32
    BitVec.ult w2 0x80000#32 = true →
    q + bit (((up (w1 * w1 &&& 13#32) * up w2) >>> 4 + (up w1 * up w1) >>> 4 * up w2) >>>
      (BitVec.toNat (up (w3 &&& 0xffffff00#32) |||
        up (w3 &&& 255#32) - up (ux >>> 22 &&& 254#32) &&& 255#64) % 64) == 0#64) =
      asif_mc_dawson_tail ux q := by
  have lt := dawson_less c
  have n := nat_of h
  intro w1 w2 w3 d
  have g := gap_up_of (ux := ux) (twice_sum q)
  have e : (ux >>> 22 &&& 254#32).toNat = 2 * (ux.toNat / 8388608 % 2^7) := by
    rw [double (n := 127#32) ux (by decide) (by decide)]
    exact double_nat ux 7 (by decide)
  refine dawson_of h lt (sig_add ux).symm g (not_ule d) rfl ?_ ?_
  · rw [show w3 = (w2 &&& 0xffffff00#32) + BitVec.ofNat 32 87 from rfl,
      amount _ _ (by decide) (by omega), e]
    omega
  · rw [low_square, BitVec.add_comm, BitVec.mul_comm ((up w1 * up w1) >>> 4) (up w2),
      BitVec.mul_comm (up w1 * up w1 &&& 13#64) (up w2)]

theorem dawson_a (h : DawsonArg ux) (c : (ux >>> 23).ult 151#32 = true) :
    let w1 := (ux &&& 0x7fffff#32) + 0x800000#32
    let w2 := (bif ux &&& 0x7fffff#32 == 0#32 then 0x2000001#32
      else (q <<< 1 &&& 0xfffffe#32) + 0x1000001#32) * w1
    BitVec.ult w2 0x80000#32 = true →
    q + bit (((up w1 * up w1) >>> 4 * up w2 + ((up w1 * up w1 &&& 13#64) * up w2) >>> 4) >>>
      (BitVec.toNat (343#32 - (ux >>> 22 &&& 510#32)) % 64) == 0#64) =
      asif_mc_dawson_tail ux q := by
  have lt : ux.toNat / 8388608 < 151 := by
    have c := BitVec.ult_iff_toNat_lt.1 c
    rwa [field] at c
  have n := nat_of h
  intro w1 w2 d
  have g := gap_up_of (ux := ux) (twice_shift q)
  have e : (ux >>> 22 &&& 510#32).toNat = 2 * (ux.toNat / 8388608 % 2^8) := by
    rw [double (n := 255#32) ux (by decide) (by decide)]
    exact double_nat ux 8 (by decide)
  refine dawson_of h lt (sig_add ux).symm g (not_ule d) rfl ?_ ?_
  · rw [BitVec.toNat_sub, e, show (343#32).toNat = 343 from rfl]
    omega
  · rw [BitVec.mul_comm ((up w1 * up w1) >>> 4) (up w2),
      BitVec.mul_comm (up w1 * up w1 &&& 13#64) (up w2)]

theorem dawson_gap_x (h : DawsonArg ux) (c : BitVec.ult ux 0x4b800000#32 = true)
    (d : BitVec.ult ((bif ux &&& 0x7fffff#32 == 0#32 then 0x2000001#32
      else (q &&& 0x7fffff#32) + (q &&& 0x7fffff#32) + 0x1000001#32) *
        ((ux &&& 0x7fffff#32) + 0x800000#32)) 0x80000#32 = false) :
    q = asif_mc_dawson_tail ux q :=
  (dawson_gap h (dawson_less c) (gap_up_of (twice_sum q)) (ule_of d)).symm

theorem dawson_gap_a (h : DawsonArg ux) (c : (ux >>> 23).ult 151#32 = true)
    (d : BitVec.ult ((bif ux &&& 0x7fffff#32 == 0#32 then 0x2000001#32
      else (q <<< 1 &&& 0xfffffe#32) + 0x1000001#32) *
        ((ux &&& 0x7fffff#32) + 0x800000#32)) 0x80000#32 = false) :
    q = asif_mc_dawson_tail ux q := by
  have lt : ux.toNat / 8388608 < 151 := by
    have c := BitVec.ult_iff_toNat_lt.1 c
    rwa [field] at c
  exact (dawson_gap h lt (gap_up_of (twice_shift q)) (ule_of d)).symm

theorem dawson_done_x (c : BitVec.ult ux 0x4b800000#32 = false) :
    q = asif_mc_dawson_tail ux q := by
  refine (dawson_large (Nat.le_of_not_lt fun l => ?_)).symm
  have t : BitVec.ult ux 0x4b800000#32 = true :=
    BitVec.ult_iff_toNat_lt.2 (show ux.toNat < 1266679808 by omega)
  exact Bool.noConfusion (t.symm.trans c)

theorem dawson_done_a (c : (ux >>> 23).ult 151#32 = false) :
    q = asif_mc_dawson_tail ux q := by
  refine (dawson_large (Nat.le_of_not_lt fun l => ?_)).symm
  have t : (ux >>> 23).ult 151#32 = true := BitVec.ult_iff_toNat_lt.2 (by rw [field]; exact l)
  exact Bool.noConfusion (t.symm.trans c)

end AsIf.Machine.Tails
