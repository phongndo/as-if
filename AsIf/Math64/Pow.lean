import AsIf.Float64.Codes
import AsIf.Math64.Source.Pow

/-!
The words in `pow`, `kernels/math64/pow.h`: the parity of `y`, the branches for special values, and
what is left for all other pairs.
-/

namespace AsIf.Math64.Pow
open AsIf.Grid

theorem and_low (x : W64) : (x &&& 0x7fffffffffffffff#64).toNat = x.toNat % 2^63 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 63

set_option exponentiation.threshold 2200 in
theorem value_one {T : Nat} (hT : T = 2^1074) : value (2^52) (1023 * 2^52) = T := by
  rw [hT]; decide +kernel

set_option exponentiation.threshold 2200 in
theorem unit_pos {T : Nat} (hT : T = 2^1074) : 0 < T := hT ▸ Nat.two_pow_pos 1074

/-- The code of `|y|` has the parity of `y`: 0 if `y` is not an integer, 1 if it is odd, 2 if it is
even. `value` counts units of `1/T`, for `T = 2^1074`. -/
theorem parity_spec {u : W64} {T : Nat} (hT : T = 2^1074) (h0 : 0 < u.toNat)
    (h : u.toNat < 0x7ff0000000000000) :
    (asif_m64_parity64 u = 0#32 ∧ value (2^52) u.toNat % T ≠ 0) ∨
    (asif_m64_parity64 u = 1#32 ∧ value (2^52) u.toNat % T = 0 ∧
      value (2^52) u.toNat / T % 2 = 1) ∨
    (asif_m64_parity64 u = 2#32 ∧ value (2^52) u.toNat % T = 0 ∧
      value (2^52) u.toNat / T % 2 = 0) := by
  have T0 := unit_pos hT
  have hb : (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat / 2^52 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  unfold asif_m64_parity64
  dsimp only
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, hb, show (1023#32).toNat = 1023 by rfl,
    show (0x433#32).toNat = 1075 by rfl]
  by_cases c1 : u.toNat / 2^52 < 1023
  · rw [decide_eq_true c1, Bool.cond_true]
    have a := increasing (n := 2^52) (by decide) h0
    have b := increasing (n := 2^52) (by decide) (show u.toNat < 1023 * 2^52 by omega)
    rw [value_one hT] at b
    rw [Nat.mod_eq_of_lt b]
    exact .inl ⟨rfl, by omega⟩
  rw [decide_eq_false c1, Bool.cond_false]
  have v : value (2^52) u.toNat = (2^52 + u.toNat % 2^52) * 2^(u.toNat/2^52 - 1) := by
    rw [value, spacing, ite_eq_right (by omega)]
  have mf := Nat.mod_lt u.toNat (show 0 < 2^52 by decide)
  by_cases c2 : 1075 < u.toNat / 2^52
  · rw [decide_eq_true c2, Bool.cond_true]
    have e : value (2^52) u.toNat =
        T * (2 * ((2^52 + u.toNat % 2^52) * 2^(u.toNat/2^52 - 1076))) := by
      rw [v, show u.toNat/2^52 - 1 = 1074 + (1 + (u.toNat/2^52 - 1076)) by omega,
        Nat.pow_add 2 1074, Nat.pow_add 2 1, ← hT]
      simp only [Nat.mul_left_comm]
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ T0, Nat.mul_mod_right]
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  rw [decide_eq_false c2, Bool.cond_false]
  have hs : (0x433#32 - BitVec.setWidth 32 (u >>> 52)).toNat = 1075 - u.toNat / 2^52 := by
    rw [BitVec.toNat_sub, hb, show (0x433#32).toNat = 1075 by rfl]; omega
  have hm : ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      2^52 + u.toNat % 2^52 := by
    have := Nat.two_pow_add_eq_or_of_lt mf 1
    rw [Nat.mul_one] at this
    rw [BitVec.toNat_or, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.or_comm, show (0x10000000000000#64).toNat = 2^52 by rfl,
      ← this]
  rw [hs]
  have split : T = 2^(1075 - u.toNat/2^52) * 2^(u.toNat/2^52 - 1) := by
    rw [hT, ← Nat.pow_add, show 1075 - u.toNat/2^52 + (u.toNat/2^52 - 1) = 1074 by omega]
  have s53 : 1075 - u.toNat/2^52 < 53 := by omega
  rw [← hm] at v
  have p0 := Nat.two_pow_pos (u.toNat/2^52 - 1)
  rw [v, split, Nat.mul_mod_mul_right, Nat.mul_div_mul_right _ _ p0]
  generalize (u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64 = m at *
  generalize 1075 - u.toNat/2^52 = s at *
  have p1 := Nat.two_pow_pos s
  have p2 : 2^s ≤ 2^52 := Nat.pow_le_pow_right (by decide) (by omega)
  have low : (m &&& ((1#64 <<< s) - 1#64)).toNat = m.toNat % 2^s := by
    have : ((1#64 <<< s) - 1#64).toNat = 2^s - 1 := by
      rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 by rfl]
      omega
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  by_cases c3 : m.toNat % 2^s = 0
  case neg =>
    have : m &&& ((1#64 <<< s) - 1#64) ≠ 0#64 := fun e => c3 (by rw [← low, e]; rfl)
    rw [bne_iff_ne.mpr this, Bool.cond_true]
    exact .inl ⟨rfl, fun e => c3 ((Nat.mul_eq_zero.mp e).resolve_right (by omega))⟩
  have z : m &&& ((1#64 <<< s) - 1#64) = 0#64 := BitVec.eq_of_toNat_eq (by rw [low, c3]; rfl)
  have bit : ((m >>> s) &&& 1#64).toNat = m.toNat / 2^s % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [z, bne_self_eq_false, Bool.cond_false, c3, Nat.zero_mul]
  rcases Nat.mod_two_eq_zero_or_one (m.toNat / 2^s) with o | o <;> rw [o] at bit ⊢
  · rw [BitVec.eq_of_toNat_eq (y := 0#64) bit]
    exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · rw [BitVec.eq_of_toNat_eq (y := 1#64) bit]
    exact .inr (.inl ⟨rfl, rfl, rfl⟩)

/-! The branches. -/

/-- The parity that the program computes. -/
def parity (y : W64) : W := asif_m64_parity64 (y &&& 0x7fffffffffffffff#64)

/-- From `2^53` on, also for infinity, the program takes `y` as even. -/
theorem parity_large {y : W64} (h : 0x4340000000000000 ≤ y.toNat % 2^63) : parity y = 2#32 := by
  have hb : (BitVec.setWidth 32 ((y &&& 0x7fffffffffffffff#64) >>> 52)).toNat =
      y.toNat % 2^63 / 2^52 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, and_low]; omega
  unfold parity asif_m64_parity64
  dsimp only
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide, hb, show (1023#32).toNat = 1023 by rfl,
    show (0x433#32).toNat = 1075 by rfl, decide_eq_false (by omega), decide_eq_true (by omega)]
  rfl

/-- The sign of the result, as a word. -/
def signWord (x y : W64) : W64 := cond (parity y == 1#32) (x &&& 0x8000000000000000#64) 0#64

/-- What the program does for a finite `x ≠ 0` with `|x| ≠ 1` and `2^-64 ≤ |y| < 2^64`. `a` is
`|x|`. -/
def core (fuel : Nat) (sign a y : W64) : Option W64 :=
  let t : Sdd := asif_m64_dd_mul_d (asif_m64_pow_ln (asif_m64_normalize a)) y
  cond (dlt 0x40862e6666666666#64 t.hi) (some (sign ||| 0x7ff0000000000000#64)) <|
  cond (dlt t.hi (dneg 0x408749999999999a#64)) (some sign) <|
  let g : Sguess := asif_m64_pow_exp t
  cond (g.sure != 0#32) (some (sign ||| g.c)) <|
  match asif_m64_pow_near fuel g.c a y with
  | none => none
  | some w => some (sign ||| w)

variable {n : Nat} {x y : W64}

theorem low_eq {x : W64} {k : Nat} (hk : k < 2^63) :
    (x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 k ↔ x.toNat % 2^63 = k := by
  rw [← and_low]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat]; omega
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat]; omega

theorem low_ult {x : W64} {k : Nat} (hk : k < 2^63) :
    BitVec.ult (BitVec.ofNat 64 k) (x &&& 0x7fffffffffffffff#64) = decide (k < x.toNat % 2^63) := by
  rw [BitVec.ult_eq_decide, and_low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `x^0 = 1`, also for a NaN. -/
theorem zero_right (h : y.toNat % 2^63 = 0) : as_if_pow_cr n x y = some 0x3ff0000000000000#64 := by
  unfold as_if_pow_cr
  dsimp only
  rw [(low_eq (k := 0) (by decide)).mpr h, beq_self_eq_true, Bool.true_or, Bool.cond_true]

/-- `1^y = 1`, also for a NaN. -/
theorem one_left : as_if_pow_cr n 0x3ff0000000000000#64 y = some 0x3ff0000000000000#64 := by
  unfold as_if_pow_cr
  dsimp only
  rw [beq_self_eq_true, Bool.or_true, Bool.cond_true]

/-- The program without its first line. -/
theorem past_one (y0 : y.toNat % 2^63 ≠ 0) (x1 : x ≠ 0x3ff0000000000000#64) :
    as_if_pow_cr n x y =
      (cond (decide (0x7ff0000000000000 < x.toNat % 2^63) ||
          decide (0x7ff0000000000000 < y.toNat % 2^63))
        (some (dadd x y)) <|
      cond ((x &&& 0x7fffffffffffffff#64) == 0x3ff0000000000000#64 && parity y != 0#32)
        (some (signWord x y ||| 0x3ff0000000000000#64)) <|
      cond ((x &&& 0x7fffffffffffffff#64) == 0#64 ||
          (x &&& 0x7fffffffffffffff#64) == 0x7ff0000000000000#64 ||
          decide (0x43f0000000000000 ≤ y.toNat % 2^63))
        (some (signWord x y ||| cond ((BitVec.signExtend 64
          (cond (decide (0x3ff0000000000000 < x.toNat % 2^63)) 1#32 0#32) ^^^ (y >>> 63)) != 0#64)
            0x7ff0000000000000#64 0#64)) <|
      cond (x != (x &&& 0x7fffffffffffffff#64) && parity y == 0#32)
        (some (ddiv (dsub x x) (dsub x x))) <|
      cond (decide (y.toNat % 2^63 < 0x3bf0000000000000)) (some 0x3ff0000000000000#64) <|
      core n (signWord x y) (x &&& 0x7fffffffffffffff#64) y) := by
  have a : ((y &&& 0x7fffffffffffffff#64) == 0#64) = false :=
    beq_false_of_ne (mt (low_eq (k := 0) (by decide)).mp y0)
  have b : BitVec.ule 0x43f0000000000000#64 (y &&& 0x7fffffffffffffff#64) =
      decide (0x43f0000000000000 ≤ y.toNat % 2^63) := by
    rw [BitVec.ule_eq_decide, and_low]; rfl
  have c : BitVec.ult (y &&& 0x7fffffffffffffff#64) 0x3bf0000000000000#64 =
      decide (y.toNat % 2^63 < 0x3bf0000000000000) := by
    rw [BitVec.ult_eq_decide, and_low]; rfl
  rw [← low_ult (k := 0x7ff0000000000000) (by decide),
    ← low_ult (k := 0x7ff0000000000000) (by decide),
    ← low_ult (k := 0x3ff0000000000000) (by decide), ← b, ← c]
  unfold as_if_pow_cr
  dsimp only
  rw [a, beq_false_of_ne x1, Bool.or_false, Bool.cond_false]
  rfl

/-- A NaN. -/
theorem nan (y0 : y.toNat % 2^63 ≠ 0) (x1 : x ≠ 0x3ff0000000000000#64)
    (h : 0x7ff0000000000000 < x.toNat % 2^63 ∨ 0x7ff0000000000000 < y.toNat % 2^63) :
    as_if_pow_cr n x y = some (dadd x y) := by
  rw [past_one y0 x1, show (decide (0x7ff0000000000000 < x.toNat % 2^63) ||
    decide (0x7ff0000000000000 < y.toNat % 2^63)) = true by simpa using h, Bool.cond_true]

/-- `(-1)^y` for an integer or an infinity `y`. -/
theorem minus_one (y0 : y.toNat % 2^63 ≠ 0) (y1 : y.toNat % 2^63 ≤ 0x7ff0000000000000)
    (x1 : x ≠ 0x3ff0000000000000#64) (hx : x.toNat % 2^63 = 0x3ff0000000000000)
    (hp : parity y ≠ 0#32) :
    as_if_pow_cr n x y = some (signWord x y ||| 0x3ff0000000000000#64) := by
  rw [past_one y0 x1, (low_eq (k := 0x3ff0000000000000) (by decide)).mpr hx, hx,
    decide_eq_false (Nat.not_lt.mpr y1), beq_self_eq_true, bne_iff_ne.mpr hp]
  rfl

/-- The top bit. -/
theorem top_bit (y : W64) : y >>> 63 = cond (decide (2^63 ≤ y.toNat)) 1#64 0#64 := by
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases c : 2^63 ≤ y.toNat
  · rw [decide_eq_true c, Bool.cond_true, show (1#64).toNat = 1 by rfl]; omega
  · rw [decide_eq_false c, Bool.cond_false, show (0#64).toNat = 0 by rfl]; omega

/-- The sign bit of a word. -/
theorem and_high (x : W64) : x &&& 0x8000000000000000#64 =
    cond (decide (2^63 ≤ x.toNat)) 0x8000000000000000#64 0#64 := by
  have lx := x.isLt
  have high : (x &&& 0x8000000000000000#64).toNat = 2^63 * (x.toNat / 2^63) := by
    rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2^63 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
    by_cases e : 63 = i
    · subst e; simp
    · by_cases l : 63 ≤ i
      · have : x.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lx (Nat.pow_le_pow_right (by decide)
            (show 64 ≤ i by omega)))
        simp [e, this, show i - 63 + 63 = i by omega]
      · simp [e, l]
  apply BitVec.eq_of_toNat_eq
  rw [high]
  by_cases c : 2^63 ≤ x.toNat
  · rw [decide_eq_true c, Bool.cond_true, show (0x8000000000000000#64).toNat = 2^63 from rfl]
    omega
  · rw [decide_eq_false c, Bool.cond_false, show (0#64).toNat = 0 from rfl]
    omega

/-- The sign bit in front of a magnitude. -/
theorem or_high {r : W64} (h : r.toNat < 2^63) :
    (0x8000000000000000#64 ||| r).toNat = 2^63 + r.toNat := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this
  rw [BitVec.toNat_or, show (0x8000000000000000#64).toNat = 2^63 by rfl, ← this]

/-- A zero or an infinity as `x`, or `|y| ≥ 2^64`. -/
theorem zero_or_inf (y0 : y.toNat % 2^63 ≠ 0) (x1 : x ≠ 0x3ff0000000000000#64)
    (hx : x.toNat % 2^63 ≤ 0x7ff0000000000000) (hy : y.toNat % 2^63 ≤ 0x7ff0000000000000)
    (no : x.toNat % 2^63 ≠ 0x3ff0000000000000)
    (h : x.toNat % 2^63 = 0 ∨ x.toNat % 2^63 = 0x7ff0000000000000 ∨
      0x43f0000000000000 ≤ y.toNat % 2^63) :
    as_if_pow_cr n x y = some (signWord x y |||
      if 0x3ff0000000000000 < x.toNat % 2^63 ↔ y.toNat < 2^63 then 0x7ff0000000000000#64
      else 0#64) := by
  have a : ((x &&& 0x7fffffffffffffff#64) == 0x3ff0000000000000#64 && parity y != 0#32) =
      false := by
    rw [beq_false_of_ne (mt (low_eq (k := 0x3ff0000000000000) (by decide)).mp no), Bool.false_and]
  have b : ((x &&& 0x7fffffffffffffff#64) == 0#64 ||
      (x &&& 0x7fffffffffffffff#64) == 0x7ff0000000000000#64 ||
      decide (0x43f0000000000000 ≤ y.toNat % 2^63)) = true := by
    rcases h with h | h | h
    · rw [(low_eq (k := 0) (by decide)).mpr h]; rfl
    · rw [(low_eq (k := 0x7ff0000000000000) (by decide)).mpr h]; simp
    · rw [decide_eq_true h, Bool.or_true]
  rw [past_one y0 x1, decide_eq_false (Nat.not_lt.mpr hx), decide_eq_false (Nat.not_lt.mpr hy), a,
    b, top_bit]
  by_cases c : 0x3ff0000000000000 < x.toNat % 2^63 <;> by_cases d : y.toNat < 2^63
  · rw [ite_eq_left (iff_of_true c d), decide_eq_true c, decide_eq_false (Nat.not_le.mpr d)]; rfl
  · rw [ite_eq_right (fun e => d (e.mp c)), decide_eq_true c, decide_eq_true (Nat.not_lt.mp d)]; rfl
  · rw [ite_eq_right (fun e => c (e.mpr d)), decide_eq_false c, decide_eq_false (Nat.not_le.mpr d)]
    rfl
  · rw [ite_eq_left (iff_of_false c d), decide_eq_false c, decide_eq_true (Nat.not_lt.mp d)]; rfl

/-- The third test fails for the remaining pairs. -/
theorem usual (x0 : x.toNat % 2^63 ≠ 0) (hx : x.toNat % 2^63 < 0x7ff0000000000000)
    (hy : y.toNat % 2^63 < 0x43f0000000000000) :
    ((x &&& 0x7fffffffffffffff#64) == 0#64 ||
      (x &&& 0x7fffffffffffffff#64) == 0x7ff0000000000000#64 ||
      decide (0x43f0000000000000 ≤ y.toNat % 2^63)) = false := by
  rw [beq_false_of_ne (mt (low_eq (k := 0) (by decide)).mp x0),
    beq_false_of_ne (mt (low_eq (k := 0x7ff0000000000000) (by decide)).mp (by omega)),
    decide_eq_false (by omega)]
  rfl

/-- A finite `x < 0`, and `y` not an integer. -/
theorem no_power (y0 : y.toNat % 2^63 ≠ 0) (x0 : x.toNat % 2^63 ≠ 0)
    (hx : x.toNat % 2^63 < 0x7ff0000000000000) (s : 2^63 ≤ x.toNat) (hp : parity y = 0#32) :
    as_if_pow_cr n x y = some (ddiv (dsub x x) (dsub x x)) := by
  have x1 : x ≠ 0x3ff0000000000000#64 := by
    intro e; rw [e] at s; exact absurd s (by decide)
  have hy : y.toNat % 2^63 < 0x4340000000000000 := by
    apply Nat.lt_of_not_le
    intro c
    rw [parity_large c] at hp
    exact absurd hp (by decide)
  have ne : x ≠ x &&& 0x7fffffffffffffff#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [and_low] at this
    omega
  rw [past_one y0 x1, decide_eq_false (by omega), decide_eq_false (by omega), hp,
    usual x0 hx (by omega), bne_self_eq_false, Bool.and_false, bne_iff_ne.mpr ne]
  rfl

/-- All other pairs. -/
theorem main_path (y0 : y.toNat % 2^63 ≠ 0) (x0 : x.toNat % 2^63 ≠ 0)
    (hx : x.toNat % 2^63 < 0x7ff0000000000000) (hy : y.toNat % 2^63 < 0x43f0000000000000)
    (ne : x.toNat % 2^63 ≠ 0x3ff0000000000000) (h : x.toNat < 2^63 ∨ parity y ≠ 0#32) :
    as_if_pow_cr n x y = if y.toNat % 2^63 < 0x3bf0000000000000 then some 0x3ff0000000000000#64
      else core n (signWord x y) (x &&& 0x7fffffffffffffff#64) y := by
  have x1 : x ≠ 0x3ff0000000000000#64 := by
    intro e; rw [e] at ne; exact ne (by decide)
  have c : (x != (x &&& 0x7fffffffffffffff#64) && parity y == 0#32) = false := by
    rcases h with h | h
    · have : x &&& 0x7fffffffffffffff#64 = x := by
        apply BitVec.eq_of_toNat_eq; rw [and_low]; omega
      rw [this, bne_self_eq_false, Bool.false_and]
    · rw [beq_false_of_ne h, Bool.and_false]
  rw [past_one y0 x1, decide_eq_false (by omega), decide_eq_false (by omega), usual x0 hx hy, c,
    beq_false_of_ne (mt (low_eq (k := 0x3ff0000000000000) (by decide)).mp ne)]
  -- `simp` leaves these steps to the kernel, which then unfolds `core`.
  rw [Bool.or_self, Bool.cond_false, Bool.false_and, Bool.cond_false, Bool.cond_false,
    Bool.cond_false]
  by_cases d : y.toNat % 2^63 < 0x3bf0000000000000
  · rw [ite_eq_left d, decide_eq_true d, Bool.cond_true]
  · rw [ite_eq_right d, decide_eq_false d, Bool.cond_false]

end AsIf.Math64.Pow
